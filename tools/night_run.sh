#!/data/data/com.termux/files/usr/bin/bash
# Ночной прогон NEIRO: по очереди (не параллельно), панель при этом должна быть закрыта.
#   1) полное обучение на ваших оценках (с деревьями)  2) сбор фото парсером (если дали ссылку)
#   3) скан новых фото + теги                           4) прогнозы для всей галереи («Лучшие» готовы с утра)
# Оригиналы не удаляются и не меняются; перед обучением база копируется (backup).
#
# Запуск:   bash tools/night_run.sh                               (только обучение, скан, прогнозы)
#           bash tools/night_run.sh "https://сайт/tag/"           (плюс парсер по всем тегам)
# Настройки через переменные: NIGHT_MAX=1500 (сколько фото собрать), NIGHT_DELAY=1.0 (пауза, сек)
set -u
ROOT="${NEIRO_ROOT:-/storage/emulated/0/JuicyVault/Neiro}"
PHOTOS="${NEIRO_PHOTOS:-/storage/emulated/0/JuicyVault}"
DB="${NEIRO_DB:-$HOME/.curator/curator.db}"
LOG_DIR="${NEIRO_LOGS:-$HOME/.curator/logs}"
MAX="${NIGHT_MAX:-1500}"
DELAY="${NIGHT_DELAY:-1.0}"
APP="curator_ai_pro_v4 (1).py"
mkdir -p "$LOG_DIR" || exit 1
LOG="$LOG_DIR/night-$(date '+%Y%m%d-%H%M%S').log"
cd "$ROOT" || { echo "Нет папки $ROOT"; exit 1; }

say() { echo "[$(date '+%H:%M:%S')] $*" | tee -a "$LOG" 2>/dev/null || echo "[$(date '+%H:%M:%S')] $*" >>"$LOG"; }

if pgrep -f "python.*curator_ai_pro_v4.*[[:space:]]panel[[:space:]]" >/dev/null 2>&1; then
  say "Сначала закройте панель (Ctrl+C в её окне Termux): ночной прогон и панель вместе не работают."
  exit 1
fi
command -v termux-wake-lock >/dev/null 2>&1 && termux-wake-lock
say "Ночной прогон начат. Телефон лучше поставить на зарядку. Журнал: $LOG"

run_step() {  # run_step "название" команда...
  local name="$1"; shift
  say "▶ $name"
  "$@" >>"$LOG" 2>&1          # прямо в файл (без трубки): обрыв вывода не остановит работу
  local code=$?
  say "■ $name: код $code"
  return 0
}

run_step "1/4 полное обучение (с деревьями)" python -u "$APP" train --db "$DB" --source "$PHOTOS" --home "$PHOTOS" --workers 2

if [ "$#" -gt 0 ]; then
  FREE_MB=$(df -m "$PHOTOS" 2>/dev/null | awk 'NR==2{print $4}')
  if [ -n "${FREE_MB:-}" ] && [ "$FREE_MB" -lt 3000 ]; then
    say "Парсер пропущен: на телефоне меньше 3 ГБ свободного места ($FREE_MB МБ)."
  else
    run_step "2/4 сбор фото с тегами (до $MAX фото)" python -u neiro_harvest.py "$@" --tags --max "$MAX" --pages 2000 --delay "$DELAY" --root "$PHOTOS"
  fi
else
  say "2/4 парсер пропущен (ссылку не дали)"
fi

run_step "3/4 скан новых фото и теги" python -u "$APP" scan --db "$DB" --source "$PHOTOS" --home "$PHOTOS" --workers 2
run_step "4/4 прогнозы для всей галереи" python -u "$APP" job --act scores --db "$DB" --source "$PHOTOS" --home "$PHOTOS" --workers 2

say "Готово. Откройте панель: bash run_panel.sh. Обучение с утра уже сделано; теперь оценивайте фото (папка Harvest/…)."
command -v termux-wake-unlock >/dev/null 2>&1 && termux-wake-unlock
exit 0
