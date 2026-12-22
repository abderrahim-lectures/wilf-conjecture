#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
g++ -O3 -std=c++17 verify.cpp -o verify_bin
./verify_bin certificate.json
python3 - <<'PY'
import json,sys
d=json.load(open('certificate.json'))
assert d['all_checks_passed'] is True, 'verifier certificate reports a failure'
assert d['total_kunz_rows'] == 86291966
for b in d['boxes']:
    assert b['target_violations'] == 0
    assert b['equality_not_e2_pq0'] == 0
    assert b['L_eq_q_violations'] == 0
    assert b['L_eq_q1_W0_pq_pos_rows'] == 0
assert d['param_L_eq_q_family']['violations'] == 0
assert d['two_generated_m_ge_3']['violations'] == 0
assert d['two_generated_m_eq_2']['violations'] == 0
assert d['known_negative_W0_witnesses']['all_have_slack_ge_3'] is True
assert d['delgado_family_p_4_to_20_violations'] == 0
assert d['bacher_huge_invariants_violations'] == 0
print('VERIFIER OK: all exact checks passed; certificate.json validated.')
PY
