#!/usr/bin/env bash
# Decompress the large exact certificate files into the paths the verifiers read.
set -euo pipefail
cd "$(dirname "$0")"
for gz in \
  research/corrected-depth-7/depth28_closure/certs/q28_residual_v3.jsonl.gz \
  research/corrected-depth-6/depth28/certs/q28_residual_v2.jsonl.gz \
  research/corrected-depth-6/depth28/certs/q28_residual.jsonl.gz \
  research/corrected-depth-6/depth28/certs/q28_residual_m2_free.jsonl.gz \
  research/corrected-depth-6/depth28/certs/q28_residual_m2_cells.jsonl.gz ; do
  raw="${gz%.gz}"
  if [ ! -f "$raw" ]; then gunzip -k "$gz"; fi
done
echo "certificate files decompressed"
