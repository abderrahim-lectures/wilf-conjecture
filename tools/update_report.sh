#!/usr/bin/env bash
# Rebuild the programme report, compile its PDF and publish a new alphaXiv
# version when the programme content changed.
# Usage: bash tools/update_report.sh [--publish] [--push]
#   --publish  upload a new version to alphaXiv (new_version_of the previous URL)
#   --push     commit report/, pdf/ and docs/pdf/ and push to origin main
set -euo pipefail
REPO="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$REPO"
KEY="wilf-conjecture"
LOCK="/tmp/update-report-$KEY.lock"
exec 9>"$LOCK"
if ! flock -n 9; then
  echo "update_report: another run is active, skip"
  exit 0
fi

PUBLISH=0
PUSH=0
for a in "$@"; do
  case "$a" in
    --publish) PUBLISH=1 ;;
    --push) PUSH=1 ;;
    *) echo "usage: bash tools/update_report.sh [--publish] [--push]" >&2; exit 2 ;;
  esac
done

ARGS=(--update)
if [ "$PUBLISH" = 1 ]; then
  ARGS+=(--publish)
fi
out="$(python3 -I tools/make_report.py "${ARGS[@]}")"
echo "$out"

if [ "$PUSH" = 1 ]; then
  mkdir -p report pdf docs/pdf
  if [ -n "$(git status --porcelain -- report pdf docs/pdf)" ]; then
    git add report pdf docs/pdf
    ver="$(python3 -I -c 'import json,sys; print(json.load(open(sys.argv[1]))["version"])' report/state.json)"
    git -c user.name='Abderrahim Adrabi' \
        -c user.email='184391033+abderrahim-lectures@users.noreply.github.com' \
        commit -m "report: programme report v$ver"
    if ! git push origin main; then
      git fetch origin
      git merge --no-edit origin/main
      git push origin main
    fi
    echo "pushed $(git rev-parse --short HEAD)"
  else
    echo "update_report: no report change to push"
  fi
fi
