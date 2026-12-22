#!/bin/sh
# Single-command exact reproduction of the q=10 base-relaxation package.
set -e
cd "$(dirname "$0")"
python3 validate_actual_q10.py
python3 check_models_agree.py
python3 verify_independent_q10.py --procs 4
python3 top_layer_q10.py
