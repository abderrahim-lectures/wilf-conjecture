#!/bin/sh
set -eu
exec python3 "$(dirname "$0")/verify_completion_extension.py"
