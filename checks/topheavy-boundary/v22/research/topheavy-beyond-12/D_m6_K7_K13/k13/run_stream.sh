#!/usr/bin/env bash
set -uo pipefail
cd "$(dirname "$0")"
rm -f logs/k13_stream.sha256
date -u +%FT%TZ > logs/stream_start.txt
set +e
./bin/enum_abstract_stream 13 1 | tee >(sha256sum > logs/k13_stream.sha256) | ./bin/analyze_k 13 data --all > logs/analyze_k13.stdout 2> logs/analyze_k13.stderr
rc=$?
set -e
date -u +%FT%TZ > logs/stream_end.txt
echo "rc=$rc"
cat logs/k13_stream.sha256 2>/dev/null || echo NO_SHA
cat logs/analyze_k13.stdout 2>/dev/null || true
tail -5 logs/analyze_k13.stderr 2>/dev/null || true
ls -la data/k13_* 2>/dev/null | head -20 || true
