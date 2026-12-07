#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
APP_PY="$SCRIPT_DIR/paint.py"
ICON_PATH="$SCRIPT_DIR/logo.png"
DESKTOP_DIR="$HOME/.local/share/applications"
DESKTOP_FILE="$DESKTOP_DIR/driftpaint.desktop"
PYENV_ROOT="${PYENV_ROOT:-$HOME/.pyenv}"

if [ ! -f "$APP_PY" ]; then
    echo "Hata: $APP_PY bulunamadı." >&2
    exit 1
fi

chmod +x "$APP_PY"

ensure_python312() {
    if command -v python3.12 >/dev/null 2>&1; then
        PYTHON_BIN="$(command -v python3.12)"
        return 0
    fi

    if [ -x "$PYENV_ROOT/versions/3.12"* /bin/python3.12 ] 2>/dev/null; then
        PYTHON_BIN="$(compgen -G "$PYENV_ROOT/versions/3.12*/bin/python3.12" | head -n1)"
        return 0
    fi

    echo "Python 3.12 bulunamadı, kuruluyor..."
    if command -v dnf >/dev/null 2>&1; then
        sudo dnf install -y python3.12 python3.12-pip || true
    elif command -v apt-get >/dev/null 2>&1; then
        sudo apt-get update
        sudo apt-get install -y python3.12 python3.12-venv python3.12-dev || true
    elif command -v pacman >/dev/null 2>&1; then
        sudo pacman -Sy --needed --noconfirm python312 || true
    elif command -v zypper >/dev/null 2>&1; then
        sudo zypper install -y python312 python312-pip || true
    fi

    if command -v python3.12 >/dev/null 2>&1; then
        PYTHON_BIN="$(command -v python3.12)"
        return 0
    fi

    echo "Paket yöneticisinde Python 3.12 yok; pyenv ile kuruluyor..."
    if [ ! -d "$PYENV_ROOT" ]; then
        git clone --depth=1 https://github.com/pyenv/pyenv.git "$PYENV_ROOT"
    fi
    export PYENV_ROOT
    export PATH="$PYENV_ROOT/bin:$PATH"
    PY312_LATEST="$("$PYENV_ROOT/bin/pyenv" install --list | tr -d ' ' | grep -E '^3\.12\.[0-9]+$' | tail -n1)"
    "$PYENV_ROOT/bin/pyenv" install -s "$PY312_LATEST"
    PYTHON_BIN="$PYENV_ROOT/versions/$PY312_LATEST/bin/python3.12"
}

install_system_qt_libs() {
    if command -v dnf >/dev/null 2>&1; then
        sudo dnf install -y qt6-qtwayland mesa-libGL || true
    elif command -v apt-get >/dev/null 2>&1; then
        sudo apt-get install -y libgl1 libegl1 qt6-wayland || true
    elif command -v pacman >/dev/null 2>&1; then
        sudo pacman -Sy --needed --noconfirm qt6-wayland mesa || true
    elif command -v zypper >/dev/null 2>&1; then
        sudo zypper install -y qt6-wayland Mesa-libGL1 || true
    fi
}

ensure_python312
install_system_qt_libs

"$PYTHON_BIN" -m ensurepip --upgrade >/dev/null 2>&1 || true
"$PYTHON_BIN" -m pip install --upgrade pip --break-system-packages 2>/dev/null || "$PYTHON_BIN" -m pip install --upgrade pip
"$PYTHON_BIN" -m pip install PySide6 numpy onnxruntime --break-system-packages 2>/dev/null || "$PYTHON_BIN" -m pip install PySide6 numpy onnxruntime

# paint.py ilk satırındaki shebang'i de python3.12'ye sabitle
if head -n1 "$APP_PY" | grep -q '^#!'; then
    sed -i "1s|.*|#!/usr/bin/env python3.12|" "$APP_PY"
fi

mkdir -p "$DESKTOP_DIR"

ICON_LINE=""
if [ -f "$ICON_PATH" ]; then
    ICON_LINE="Icon=$ICON_PATH"
fi

cat > "$DESKTOP_FILE" <<EOF
[Desktop Entry]
Type=Application
Name=DriftPaint
Comment=Its just a painting app, thats enough
Exec=env QT_QPA_PLATFORM=wayland "$PYTHON_BIN" "$APP_PY" %f
${ICON_LINE}
Categories=Graphics;RasterGraphics;Qt;
MimeType=image/webp;image/tiff;image/png;image/jpeg;image/bmp;
Terminal=false
StartupNotify=true
EOF

if command -v update-desktop-database >/dev/null 2>&1; then
    update-desktop-database "$DESKTOP_DIR" >/dev/null 2>&1 || true
fi

echo "Python 3.12 kurulumu tamamlandı ($PYTHON_BIN)."
echo "Masaüstü kısayolu oluşturuldu: $DESKTOP_FILE"
