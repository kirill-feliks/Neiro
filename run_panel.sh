#!/data/data/com.termux/files/usr/bin/bash
# NEIRO panel launcher: saves all terminal output (stdout + stderr) to a timestamped log.
set -u
ROOT="/storage/emulated/0/JuicyVault/Neiro"
LOG_DIR="$HOME/.curator/logs"
mkdir -p "$LOG_DIR" || exit 1
STAMP="$(date '+%Y%m%d-%H%M%S')"
LOG_FILE="$LOG_DIR/neiro-$STAMP.log"

cd "$ROOT" || {
  echo "[FATAL] Project folder not found: $ROOT"
  exit 1
}

{
  echo "============================================================"
  echo "NEIRO SESSION START: $(date -Iseconds)"
  echo "Project: $ROOT"
  echo "Python: $(python --version 2>&1)"
  echo "Branch: $(git branch --show-current 2>&1)"
  echo "Commit: $(git rev-parse --short HEAD 2>&1)"
  echo "Log: $LOG_FILE"
  echo "============================================================"
} | tee -a "$LOG_FILE"

echo "[INFO] Starting panel. Stop with Ctrl+C. Full output is being logged." | tee -a "$LOG_FILE"

set +e
python -u "curator_ai_pro_v4 (1).py" panel \
  --db "$HOME/.curator/curator.db" \
  --source /storage/emulated/0/JuicyVault \
  --home /storage/emulated/0/JuicyVault \
  --vision-model /storage/emulated/0/JuicyVault/models/vision_model.onnx \
  --workers 2 2>&1 | tee -a "$LOG_FILE"
APP_STATUS=${PIPESTATUS[0]}
set -e

{
  echo
  echo "============================================================"
  echo "NEIRO SESSION END: $(date -Iseconds)"
  echo "Exit code: $APP_STATUS"
  if [ "$APP_STATUS" -eq 130 ] || [ "$APP_STATUS" -eq 143 ]; then
    echo "Result: interrupted by user (Ctrl+C / termination)."
  elif [ "$APP_STATUS" -eq 0 ]; then
    echo "Result: normal exit."
  else
    echo "Result: abnormal exit; inspect errors above."
  fi
  echo "Full log: $LOG_FILE"
  echo "============================================================"
} | tee -a "$LOG_FILE"

echo "Лог сохранён: $LOG_FILE"
exit "$APP_STATUS"
