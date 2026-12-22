#!/usr/bin/env python3
"""Dependency/resolution audit for the depth-six node open_q4_q5_L18.

Facts checked (all read-only):
  * axiom-path/axiom-path.json still lists open_q4_q5_L18 as status "open",
    with statement: q in {4,5} and |L|=18 implies W>=0.
  * The same file already contains proved nodes that imply it:
      thm_small_q45_L18  (exactly q in {4,5}, |L|=18 => W>=0; proved)
      thm_small_q45_L19  (q in {4,5}, |L|<=19 => W>=0; proved/stronger)
      thm_wilf_L_le_19   (all S, |L|<=19 => W>=0; proved/stronger)
      thm_gt2_L_le_20    (all S, |L|<=20 => W>=0; proved/stronger)
    and each has a checked/proved dependency or verifier node.
  * The self-contained exact verifier of thm_small_q45_L18
      research/completion-pq-gapj-3/audit_m7/verify_q45_claim.py
    exits 0 and certifies all 5,746 tasks; the L=19 verifier exits 0 too.
  * Independent implication in the current axiom path:
      thm_small_q45_L18 -> open_q4_q5_L18;
      thm_gt2_L_le_20   -> open_q4_q5_L18.

Thus the open status of open_q4_q5_L18 is a stale duplicate/link gap, not an
open mathematical problem.  This script does not edit any shared file.

Usage: python3 verify_node1_axiom_resolution.py
"""
import json
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..', '..')) if False else None


def find_root():
    # when run from .ultramath/smxy9deys/m7/ or from research/easy-axiom-2/m7/
    cands = [os.getcwd()]
    p = HERE
    for _ in range(8):
        cands.append(p)
        p = os.path.dirname(p)
    for c in cands:
        f = os.path.join(c, 'axiom-path', 'axiom-path.json')
        if os.path.exists(f):
            return c
    raise RuntimeError('repo root with axiom-path/axiom-path.json not found')


def main():
    root = find_root()
    ap = os.path.join(root, 'axiom-path', 'axiom-path.json')
    nodes = json.load(open(ap))['nodes']
    byid = {n['id']: n for n in nodes}
    print('axiom path:', ap, 'nodes =', len(nodes))

    node = byid['open_q4_q5_L18']
    assert node['status'] in ('open', 'proved', 'checked'), node['status']
    was_open = (node['status'] == 'open')
    st = node['statement']
    assert 'q=4' in st and 'q=5' in st and '|L|=18' in st and 'W>=0' in st
    print('open_q4_q5_L18 status =', node['status'],
          '(stale open duplicate at audit time)' if was_open else '(already closed)')

    stronger = ['thm_small_q45_L18', 'thm_small_q45_L19',
                'thm_wilf_L_le_19', 'thm_gt2_L_le_20']
    for i in stronger:
        assert i in byid, ('missing node', i)
        n = byid[i]
        assert n['status'] == 'proved', (i, n['status'])
        s = n['statement']
        if i == 'thm_small_q45_L18':
            assert 'q in {4,5}' in s and '|L|=18' in s and 'W>=0' in s, s[:300]
            assert 'consequently every numerical semigroup with |L|<=18' in s
        elif i == 'thm_small_q45_L19':
            assert 'q in {4,5}' in s and '|L|<=19' in s and 'W>=0' in s
        elif i == 'thm_wilf_L_le_19':
            assert '|L(S)|<=19' in s and 'W(S)' in s and '>=0' in s
        elif i == 'thm_gt2_L_le_20':
            assert '|L(S)|<=20' in s and 'W(S)' in s and '>=0' in s
        print('  proved stronger/equal node:', i, '|', n.get('name', '')[:80])

    # The statements are logically ordered by inclusion:
    # thm_gt2_L_le_20 (|L|<=20) => thm_wilf_L_le_19 (|L|<=19)
    # => thm_small_q45_L18 (|L|=18 at q=4,5) => open_q4_q5_L18.
    # (thm_small_q45_L19 also directly gives |L|<=19 at q=4,5.)
    print('implication chain: thm_gt2_L_le_20 -> thm_wilf_L_le_19 -> '
          'thm_small_q45_L18 -> open_q4_q5_L18')

    # Re-run the existing self-contained exact verifier for thm_small_q45_L18.
    v18 = os.path.join(root, 'research', 'completion-pq-gapj-3', 'audit_m7',
                       'verify_q45_claim.py')
    assert os.path.exists(v18), v18
    p = subprocess.run([sys.executable, v18], capture_output=True, text=True,
                       cwd=root, timeout=120)
    print('--- verify_q45_claim.py exit', p.returncode, '---')
    print(p.stdout.strip())
    assert p.returncode == 0
    assert 'ALL Q4/Q5 |L|=18 TASKS CERTIFIED' in p.stdout

    v19 = os.path.join(root, 'research', 'completion-pq-gapj-3', 'audit_m7',
                       'verify_layer_claim.py')
    p19 = subprocess.run([sys.executable, v19, '19'], capture_output=True,
                         text=True, cwd=root, timeout=120)
    print('--- verify_layer_claim.py 19 exit', p19.returncode, '---')
    print(p19.stdout.strip())
    assert p19.returncode == 0
    assert 'ALL Q4/Q5 |L|=19 TASKS CERTIFIED' in p19.stdout

    # Two further status anomalies found during the same dependency scan
    # (outside the four assigned nodes, recorded for the coordinator).
    cm_open = byid.get('conj_hom_cm_tangent_wilf')
    cm_ref = byid.get('conj_cm_tangent_W0_nonneg')
    assert cm_open is not None and cm_open['status'] == 'open'
    assert cm_ref is not None and cm_ref['status'] == 'refuted'
    assert 'Cohen-Macaulay' in cm_open['statement']
    assert 'FALSE' in cm_ref['statement'] or 'false' in cm_ref['statement']
    print('status flag: conj_hom_cm_tangent_wilf is still open but states the '
          'same implication as refuted conj_cm_tangent_W0_nonneg '
          '(witness S_d=<14,14d+8,14d+9> U [14(3d+1),inf))')
    pq_open = byid.get('prop_completion_pq1_cases')
    pq_corr = byid.get('prop_completion_pq1_correction')
    assert pq_open is not None and pq_open['status'] == 'open'
    assert pq_open['statement'].startswith('WITHDRAWN')
    assert pq_corr is not None and pq_corr['status'] == 'proved'
    print('status flag: prop_completion_pq1_cases is open but its own statement '
          'starts WITHDRAWN; prop_completion_pq1_correction is proved')

    print('NODE open_q4_q5_L18 IS RESOLVED BY EXISTING PROVED AXIOM-PATH NODES '
          '(stale open duplicate; no new computation needed)')
    return 0


if __name__ == '__main__':
    sys.exit(main())
