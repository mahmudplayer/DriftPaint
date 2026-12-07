#!/usr/bin/env bash
# Fedora: sudo dnf install python3-pyside6 qt6-qtimageformats
cd "$(dirname "$0")" && exec python3 paint.py "$@"
