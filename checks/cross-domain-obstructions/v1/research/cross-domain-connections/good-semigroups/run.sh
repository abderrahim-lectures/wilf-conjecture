#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
echo "=== verify_example.py ==="
python3 verify_example.py
echo
echo "=== verify_enum.py ==="
python3 verify_enum.py
echo
echo "=== verify_fiber.py ==="
python3 verify_fiber.py
