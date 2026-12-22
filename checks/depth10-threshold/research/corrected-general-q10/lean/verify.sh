#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH=".:../../../lean/.lake/build/lib/lean:${LEAN_PATH:-}"
echo "== DualCertificate =="
lean -o DualCertificate.olean DualCertificate.lean
echo "== DualCertificateString =="
lean -o DualCertificateString.olean DualCertificateString.lean
echo "== B10Arithmetic =="
lean -o B10Arithmetic.olean B10Arithmetic.lean
echo "== BandEnvelopeGeneral =="
lean -o BandEnvelopeGeneral.olean BandEnvelopeGeneral.lean
echo "== CertQ10Batch =="
lean -o CertQ10Batch.olean CertQ10Batch.lean
echo "== CertQ10Small =="
lean -o CertQ10Small.olean CertQ10Small.lean
echo "== CheckAxiomsFormal =="
lean CheckAxiomsFormal.lean
echo "== verify_margins =="
python3 verify_margins.py > verify_margins.out
cat verify_margins.out
echo "FORMAL VERIFICATION PASSED"
