#!/data/data/com.termux/files/usr/bin/bash
set -Eeuo pipefail

# Curator AI Pro: safe MobileCLIP-S2 vision-weight installer for Termux.
# This downloads ONLY the model file; it never scans the photo gallery.

MODEL_DIR="$HOME/curator_models/mobileclip_s2"
MODEL_FILE="$MODEL_DIR/vision_model_int8.onnx"
TMP_FILE="$MODEL_FILE.part"
URL="https://huggingface.co/Xenova/mobileclip_s2/resolve/586c31144675cd9a734b58f95aa733866004db89/onnx/vision_model_int8.onnx"
EXPECTED_SHA256="584a862f9d0f7a68d7b76e0948b349fe284c1c79352583cc303995e61e5c9528"
EXPECTED_BYTES="36735802"

say() { printf '\n[Curator] %s\n' "$*"; }
fail() { say "ОШИБКА: $*"; exit 1; }

command -v curl >/dev/null 2>&1 || fail "Не найден curl. Выполни: pkg install curl"
command -v sha256sum >/dev/null 2>&1 || fail "Не найден sha256sum. Выполни: pkg install coreutils"

mkdir -p "$MODEL_DIR"

# Check only predictable model locations; never recursively search personal storage.
CANDIDATES=(
  "$MODEL_FILE"
  "$HOME/models/vision_model_int8.onnx"
  "$HOME/Neiro/models/vision_model_int8.onnx"
  "$HOME/Neiro/vision_model_int8.onnx"
  "$HOME/curator_models/vision_model_int8.onnx"
  "$HOME/storage/shared/Download/vision_model_int8.onnx"
  "$HOME/storage/shared/Download/CuratorModels/vision_model_int8.onnx"
)

FOUND=""
for candidate in "${CANDIDATES[@]}"; do
  if [ -f "$candidate" ] && [ ! -L "$candidate" ]; then
    FOUND="$candidate"
    break
  fi
done

if [ -n "$FOUND" ]; then
  say "Найден файл: $FOUND"
  ACTUAL_SHA="$(sha256sum "$FOUND" | awk '{print $1}')"
  if [ "$ACTUAL_SHA" = "$EXPECTED_SHA256" ]; then
    if [ "$FOUND" != "$MODEL_FILE" ]; then
      cp "$FOUND" "$MODEL_FILE"
    fi
    say "Файл уже есть и контрольная сумма совпадает."
  else
    say "Найденный файл не совпадает с проверенной версией MobileCLIP-S2. Скачаю правильный файл отдельно."
    FOUND=""
  fi
fi

if [ -z "$FOUND" ]; then
  say "Модель не найдена. Скачиваю MobileCLIP-S2 INT8 (~36.7 MB)..."
  rm -f "$TMP_FILE"
  curl --fail --location --retry 3 --retry-delay 2 --connect-timeout 20 \
       --output "$TMP_FILE" "$URL" || { rm -f "$TMP_FILE"; fail "Загрузка не удалась. Проверь интернет и повтори запуск."; }
  ACTUAL_BYTES="$(wc -c < "$TMP_FILE" | tr -d ' ')"
  [ "$ACTUAL_BYTES" = "$EXPECTED_BYTES" ] || { rm -f "$TMP_FILE"; fail "Размер файла не совпал: получено $ACTUAL_BYTES байт."; }
  ACTUAL_SHA="$(sha256sum "$TMP_FILE" | awk '{print $1}')"
  [ "$ACTUAL_SHA" = "$EXPECTED_SHA256" ] || { rm -f "$TMP_FILE"; fail "SHA-256 не совпал. Файл удалён, модель не будет подключена."; }
  mv "$TMP_FILE" "$MODEL_FILE"
  say "Загрузка и проверка SHA-256 успешны."
fi

cat > "$MODEL_DIR/model_info.txt" <<EOF
Model: MobileCLIP-S2 vision encoder
Source: Xenova/mobileclip_s2
Revision: 586c31144675cd9a734b58f95aa733866004db89
File: vision_model_int8.onnx
Bytes: $EXPECTED_BYTES
SHA256: $EXPECTED_SHA256
Role: visual feature encoder only; personal preference head must be trained separately.
EOF

say "Модель подготовлена: $MODEL_FILE"
say "Важно: наличие файла ещё не означает, что ONNX Runtime работает в Termux."
if python -c 'import onnxruntime' >/dev/null 2>&1; then
  say "ONNX Runtime найден. Следующий шаг — проверить входы/выходы и preprocessing."
else
  say "ONNX Runtime не найден. Вес уже скачан и проверен; совместимость среды проверим отдельно."
fi
say "Фото не открывались и не сканировались."
