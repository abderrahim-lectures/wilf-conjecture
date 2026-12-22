#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
# Elaborate the general-profile band-table formalization against the project Lean build.
( cd ../../../lean && lake env lean ../.ultramath/smxxp7k8a/m7/GeneralBandTable.lean ) 2>&1 | tee verify.log
