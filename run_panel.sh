#!/data/data/com.termux/files/usr/bin/bash
# NEIRO panel launcher: updates the code, keeps the panel alive, logs all terminal output.
# Everything is inside main(): bash reads the whole function first, so "git pull" may safely replace this file.
set -u

main() {
  local root="${NEIRO_ROOT:-/storage/emulated/0/JuicyVault/Neiro}"
  local photos="${NEIRO_PHOTOS:-/storage/emulated/0/JuicyVault}"
  local log_dir="$HOME/.curator/logs"
  mkdir -p "$log_dir" || exit 1
  local log_file="$log_dir/neiro-$(date '+%Y%m%d-%H%M%S').log"
  cd "$root" || { echo "[FATAL] Project folder not found: $root"; exit 1; }

  if [ "${NEIRO_UPDATE:-1}" = 1 ]; then
    echo "Проверяю обновления…"
    timeout 60 git pull --ff-only -q >>"$log_file" 2>&1 </dev/null \
      || echo "Обновить не получилось (нет сети или правки в файлах). Запускаю ту версию, что есть."
  fi
  {
    echo "NEIRO SESSION START: $(date -Iseconds)"
    echo "Python: $(python --version 2>&1)"
    echo "Commit: $(git rev-parse --short HEAD 2>&1)"
    echo "Log: $log_file"
  } | tee -a "$log_file"

  local status quick=0 began
  while true; do
    began=$(date +%s)
    python -u "curator_ai_pro_v4 (1).py" panel \
      --db "$HOME/.curator/curator.db" \
      --source "$photos" \
      --home "$photos" \
      --vision-model "$photos/models/vision_model.onnx" \
      --workers 2 2>&1 | tee -a "$log_file"
    status=${PIPESTATUS[0]}
    case "$status" in 0|130|143) break ;; esac          # stopped by the user
    if [ $(( $(date +%s) - began )) -lt 60 ]; then quick=$((quick + 1)); else quick=0; fi
    if [ "$quick" -ge 3 ]; then
      echo "Панель трижды подряд не запустилась. Пришлите последние строки выше." | tee -a "$log_file"
      break
    fi
    echo "Панель упала (код $status). Перезапускаю через 5 секунд, работа продолжится с того же места." | tee -a "$log_file"
    sleep "${NEIRO_RESTART_DELAY:-5}"
  done
  echo "NEIRO SESSION END: $(date -Iseconds), exit code $status" | tee -a "$log_file"
  echo "Лог сохранён: $log_file"
  exit "$status"
}

main "$@"
