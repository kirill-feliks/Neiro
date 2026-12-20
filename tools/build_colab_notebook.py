#!/usr/bin/env python3
"""Собирает tools/NEIRO_vectors.ipynb из tools/embed_photos.py (запускать после правок скрипта)."""
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent


def build() -> dict:
    script = (HERE / "embed_photos.py").read_text(encoding="utf-8")
    md = ("# NEIRO: векторы фото\n"
          "1. Меню «Среда выполнения» → «Сменить среду выполнения» → **T4 GPU**.\n"
          "2. В Google Диске («Мой диск») должен лежать `neiro_thumbs.zip` с телефона.\n"
          "3. Меню «Среда выполнения» → **«Выполнить все»**. Разрешите доступ к Диску.\n"
          "4. В конце будет «Готово: N векторов». На Диске появится/обновится `neiro_embeddings_L14.npz`: "
          "скачайте его на телефон и нажмите в панели «🧠 Подключить векторы фото».\n\n"
          "Уже посчитанные фото пропускаются, поэтому для новой пачки просто запустите всё снова.")
    run = ("from google.colab import drive\n"
           "drive.mount('/content/drive')\n"
           "!pip -q install open_clip_torch\n"
           "!rm -rf /content/thumbs\n"
           "!unzip -q -o /content/drive/MyDrive/neiro_thumbs.zip -d /content/thumbs\n"
           "!python /content/embed_photos.py /content/thumbs --hash-names --model ViT-L-14 "
           "--pretrained laion2b_s32b_b82k -o /content/drive/MyDrive/neiro_embeddings_L14.npz\n")

    def cell(kind, text):
        body = {"cell_type": kind, "metadata": {}, "source": text.splitlines(keepends=True)}
        if kind == "code":
            body.update(execution_count=None, outputs=[])
        return body
    return {"nbformat": 4, "nbformat_minor": 5,
            "metadata": {"accelerator": "GPU", "colab": {"name": "NEIRO_vectors.ipynb"},
                         "kernelspec": {"name": "python3", "display_name": "Python 3"}},
            "cells": [cell("markdown", md), cell("code", "%%writefile /content/embed_photos.py\n" + script),
                      cell("code", run)]}


if __name__ == "__main__":
    (HERE / "NEIRO_vectors.ipynb").write_text(json.dumps(build(), ensure_ascii=False, indent=1), encoding="utf-8")
    print("tools/NEIRO_vectors.ipynb готов")
