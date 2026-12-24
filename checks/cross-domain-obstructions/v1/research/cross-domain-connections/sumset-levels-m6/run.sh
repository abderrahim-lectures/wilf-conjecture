#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 verify_carry_sumset.py > carry_sumset.out
python3 verify_extremal_saturation.py > extremal_saturation.out
python3 verify_generation_lemma.py > generation_lemma.out
grep -q 'CARRY_SUMSET_ALL_PASS' carry_sumset.out
grep -q 'EXTREMAL_SATURATION_ALL_PASS' extremal_saturation.out
grep -q 'GENERATION_LEMMA_ALL_PASS' generation_lemma.out
cat carry_sumset.out
cat extremal_saturation.out
cat generation_lemma.out
sha256sum semigroup_exact.py explore_small.py verify_carry_sumset.py verify_extremal_saturation.py verify_generation_lemma.py carry_sumset_certificate.json extremal_saturation_certificate.json generation_lemma_certificate.json > SHA256SUMS
echo ALL_CROSS_DOMAIN_SUMSET_CHECKS_PASSED
