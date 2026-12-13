#!/bin/sh
# Container start, called by the bootstrap in docker-compose.yml from the code folder
# (/data/app): install the Python dependencies once into /data/venv (again only when
# requirements.txt or the Python version change), then run the scheduler.
set -e
APP="$(cd "$(dirname "$0")" && pwd)"
VENV=/data/venv
KEY="$(python --version) $(sha256sum "$APP/requirements.txt" | cut -d' ' -f1)"
if [ ! -x "$VENV/bin/python" ] || [ "$(cat "$VENV/.key" 2>/dev/null)" != "$KEY" ]; then
    echo "installing Python dependencies into $VENV ..."
    rm -rf "$VENV"
    python -m venv "$VENV"
    "$VENV/bin/pip" install --no-cache-dir --disable-pip-version-check -q -r "$APP/requirements.txt"
    echo "$KEY" > "$VENV/.key"
fi
# Fresh reference copy of the example config next to the real one.
cp "$APP/config.example.toml" /data/config.example.toml
exec "$VENV/bin/python" "$APP/frame_scheduler.py" --config /data/config.toml "$@"
