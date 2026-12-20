#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Вернуть в галерею фото, которые старый режим парсера увёл в Harvest/…/_below_top.

Раньше парсер качал втрое больше и прятал «худшие по техкачеству» в подпапку _below_top
(NEIRO её не видит). Теперь отбирает ваша модель, поэтому их можно вернуть.
Файлы только перемещаются на уровень выше; если файл с таким именем уже есть, он не трогается.

Запуск:  python tools/restore_below_top.py              (показать, сколько вернётся)
         python tools/restore_below_top.py --apply      (вернуть)
"""
import argparse
import shutil
import sys
from pathlib import Path


def main(argv=None) -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", default="/storage/emulated/0/JuicyVault/Harvest")
    ap.add_argument("--apply", action="store_true")
    args = ap.parse_args(argv)
    root = Path(args.root).expanduser()
    if not root.is_dir():
        print(f"Папка не найдена: {root}")
        return 2
    moved = skipped = 0
    for hidden in sorted(root.rglob("_below_top")):
        if not hidden.is_dir():
            continue
        for item in sorted(hidden.iterdir()):
            if not item.is_file():
                continue
            target = hidden.parent / item.name
            if target.exists():
                skipped += 1
                continue
            if args.apply:
                shutil.move(str(item), str(target))
            moved += 1
    verb = "Возвращено" if args.apply else "Можно вернуть"
    print(f"{verb}: {moved} фото. Пропущено (имя уже занято): {skipped}.")
    if not args.apply and moved:
        print("Чтобы вернуть: python tools/restore_below_top.py --apply, потом в панели «🔄 Найти новые фото».")
    return 0


if __name__ == "__main__":
    sys.exit(main())
