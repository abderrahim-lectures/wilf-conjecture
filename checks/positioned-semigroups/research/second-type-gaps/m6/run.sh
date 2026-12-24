#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 verify_second_type_gaps.py --max-genus 20 --out certificate_m6.json | tee run_output.txt
{
  sha256sum verify_second_type_gaps.py run.sh certificate_m6.json run_output.txt
    (cd ../../.. && sha256sum sources/almost-positioned-2026.txt)
} > SHA256SUMS
cat SHA256SUMS
