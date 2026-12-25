#!/usr/bin/env python3
"""Final exact verifier for member m1 package (swarm smy29yzus).

Checks:
 1. saved controls.json against hardcoded exact pins and recomputes the box
    canonical SHA / counts;
 2. saved row_filter_counts.json against hardcoded exact counts and SHA-256
    pins; re-hashes the input files; rescans all small feasible subsets for
    zero violations;
 3. exact symbolic-dual checks on boundary witnesses (Proposition 6.2 and
    sigma5) and on a deterministic sample;
 4. tamper/negative controls (a violating synthetic profile returns negative
    slack; a known tight witness returns zero).
All arithmetic is exact Python int / Fraction; no floating point.
"""
import hashlib
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import kunz
import inequalities as ineq
import lp_dual
import controls
import row_scan

PKG = os.path.dirname(HERE)
REPO = row_scan.REPO

EXPECTED = {
    'boxes': {
        'total_valid_kunz': 106985,
        'invariants_qge2': 106978,
        'skipped_q1': 7,
        'topheavy_qge4': 50578,
        'box_canonical_sha256':
            'c7fefe2663b20cd48a96533373f5a3281ff751cbd7a398530c3fc37de7f7fc00',
        'applicable': {'I3': 105070, 'I4': 105070, 'I5': 98959},
        'violations': {'I3': 0, 'I4': 0, 'I5': 0},
        'dual_checks': 190068,
        'dual_bad': 0,
    },
    'random': {
        'seed': 20261225,
        'n_trials': 6000,
        'tested': 5679,
        'qge4': 4448,
        'topheavy_qge4': 4448,
        'applicable': {'I3': 4448, 'I4': 4448, 'I5': 2953},
        'violations': {'I3': 0, 'I4': 0, 'I5': 0},
        'gens_sha256':
            '68a8b726b112fcf6fc36e43be25e6b012dbcb98266aef27d60595836661bb627',
    },
    'q4_L40': {
        'rows': 13221060,
        'file_bytes_sha256':
            '2b01b57424317a6444c79536a5a8518e96e23b08806e3506ad4c9abc69c21bf2',
        'row_stream_sha256':
            'af914bddbb51a99c2c60022a96bc0593ad731000d9c3c9d1d9478e913f3785a2',
        'p2_zero_rows': 1123249,
        'violations': {'I3': 459352, 'I4': 4898638, 'I5': 0},
        'union_violations': 4902726,
        'surviving_rows': 8318334,
        'violation_mask_counts': {'1': 4088, '2': 4443374, '3': 455264},
        'violating_rows_sha256':
            'c390770cabae9de72cc8630633473daf7cc6c8b906911ab020b8fa9381e94836',
    },
    'q5_L39': {
        'rows': 17931541,
        'file_bytes_sha256':
            '7734698c0db893452f20e4cffe2eb43e98af8c3be47f1fcb8931412c818bee75',
        'row_stream_sha256':
            '7734698c0db893452f20e4cffe2eb43e98af8c3be47f1fcb8931412c818bee75',
        'p2_zero_rows': 3221002,
        'p2p3_zero_rows': 780150,
        'violations': {'I3': 1330222, 'I4': 701839, 'I5': 6403027},
        'union_violations': 6429404,
        'surviving_rows': 11502137,
        'violation_mask_counts': {'1': 19752, '2': 6419, '3': 206,
                                  '4': 4575793, '5': 1132020, '6': 516970,
                                  '7': 178244},
        'violating_rows_sha256':
            'e871786decc41c14e4c7fc82accc9c0b0b83b263e0300c403566556d00654337',
    },
    'q6_L42': {
        'rows': 20073441,
        'file_bytes_sha256':
            '63140b379505f2504c4be3b283984383600d595dbdaafeaa223ad8965159e031',
        'row_stream_sha256':
            '63140b379505f2504c4be3b283984383600d595dbdaafeaa223ad8965159e031',
        'p2_zero_rows': 5024148,
        'p2p3_zero_rows': 2043787,
        'violations': {'I3': 1343709, 'I4': 983024, 'I5': 686194},
        'union_violations': 2180887,
        'surviving_rows': 17892554,
        'violation_mask_counts': {'1': 746250, '2': 446331, '3': 302112,
                                  '4': 281253, '5': 170360, '6': 109594,
                                  '7': 124987},
        'violating_rows_sha256':
            '00e1420ab83decaa15605cb50c137d08341e251faf7763b7f9b822d928c77f06',
    },
    'feasible_subsets': {
        'q4_L40_lp_surv': (14132, '78983d7365386c26cb94ee894cf8ee92edd2a42441b68f6c32195dde2606ff29'),
        'q4_L40_sharp_feasible': (8066, 'afe4634d75294554c92349970c67dcb4c1d8d277a64cb7b9a39b8dbf08c45143'),
        'q4_L40_width_feasible': (3343, 'db08f59d061acdc242390f70e2aa5ccd40e53ebc2d571ab58a20c6e2fc9685bb'),
        'q5_L39_lp_surv': (71262, '4050c7da105c06e0a65c8b66215dc6a2b9107048e84913876e3b7aba73495c88'),
        'q5_L39_sharp_feasible': (48024, 'e79d09a038b6ea920a7d70927de6c50113ef7799841cd00fe92687decec07c93'),
        'q5_L39_width_feasible': (39212, 'f3092cae0a27e5785c7a23f34bcd99381bb7048b7da433c553422ae96319bcbe'),
        'q6_L42_lp_surv': (178846, '07919513f300bd7efe693816f94012e7bced048a18f92067cb7abfd204b8b61c'),
        'q6_L42_sharp_feasible': (103729, '388d0db6819797185f36a7bb817214e335d327d62dec2449798830a0f90ef3f1'),
        'q6_L42_width_feasible': (88664, 'eeff2d9e75d42ee6962fbc19b2c6f7bde4b5ffae0b4cc8ad055e9c7f2b3c7774'),
    },
}


def assert_eq(name, got, want):
    if got != want:
        raise AssertionError('%s: got %r expected %r' % (name, got, want))


def check_controls_saved():
    p = os.path.join(PKG, 'out', 'controls.json')
    d = json.load(open(p))
    b = d['box']
    for k, v in EXPECTED['boxes'].items():
        assert_eq('controls.box.' + k, b[k], v)
    r = d['random']
    for k, v in EXPECTED['random'].items():
        assert_eq('controls.random.' + k, r[k], v)
    # independently recompute the exhaustive box counts and canonical SHA
    b2 = controls.box_counts_and_checks()
    for k, v in EXPECTED['boxes'].items():
        assert_eq('recomputed.box.' + k, b2[k], v)
    return b2


def check_row_counts_saved():
    p = os.path.join(PKG, 'out', 'row_filter_counts.json')
    d = json.load(open(p))
    for cell in ('q4_L40', 'q5_L39', 'q6_L42'):
        got = d[cell]
        exp = EXPECTED[cell]
        for k, v in exp.items():
            assert_eq(f'row_counts.{cell}.{k}', got[k], v)
        # re-hash the actual input file bytes
        got['path']
        assert_eq(f'row_counts.{cell}.file_sha_recomputed',
                  row_scan.file_sha256(got['path']), exp['file_bytes_sha256'])
        # recompute row stream sha and row count cheaply for plain files;
        # for gzip we re-hash the decompressed stream (also verifies row sha)
        h = hashlib.sha256()
        rows = 0
        if got['compressed']:
            import gzip
            f = gzip.open(got['path'], 'rb')
        else:
            f = open(got['path'], 'rb')
        for line in f:
            h.update(line)
            if line.strip():
                rows += 1
        f.close()
        assert_eq(f'row_counts.{cell}.rows_recomputed', rows, exp['rows'])
        assert_eq(f'row_counts.{cell}.stream_sha_recomputed',
                  h.hexdigest(), exp['row_stream_sha256'])
    # rescan the small feasible subsets from scratch: zero violations expected
    for cell in ('q4_L40', 'q5_L39', 'q6_L42'):
        exp = EXPECTED[cell]
        got = d[cell]
        assert_eq('row_counts.%s.surviving' % cell,
                  got['rows'] - got['union_violations'], exp['surviving_rows'])
    for name, (nrows, sha) in EXPECTED['feasible_subsets'].items():
        got = d['feasible_subsets'][name]
        assert_eq('subset.%s.rows_saved' % name, got['rows'], nrows)
        assert_eq('subset.%s.sha_saved' % name, got['rows_sha256'], sha)
        qsub = int(name[1])
        fresh = row_scan.scan_subset_plain(got['path'], qsub)
        assert_eq('subset.%s.rows_fresh' % name, fresh['rows'], nrows)
        assert_eq('subset.%s.sha_fresh' % name, fresh['rows_sha256'], sha)
        assert_eq('subset.%s.violations' % name, fresh['union_violations'], 0)
    return d


def check_witnesses_and_duals():
    # P62(q=4,A=4): lp-feasible boundary witness of I3 equality
    A = 4
    alpha = (4, 0, 10)   # alpha_1,alpha_2,alpha_3
    p = (5, 0, 0)        # p_1,p_2,p_3
    aq = 20
    s3 = ineq.slack_I3(A, alpha[1], alpha[2], p[1], p[2])
    s4 = ineq.slack_I4_top4(A, alpha[2], aq, p[1], p[2])
    assert_eq('P62 I3 tight', s3, 0)
    assert_eq('P62 I4 slack', s4, 30)
    ok, info = lp_dual.dual_I3(4, alpha, p, aq)
    assert ok and info[1]['rhs'] == 0, info
    # sigma5(t=1): known LP-infeasible formal top-heavy signature
    As = 600
    Bs = 90000
    Cs = 36000000
    Ds = 5397840000
    Es = 652613580480
    alpha_s = (As, Bs, Cs, Ds)  # alpha_1..alpha_4
    p_s = (As + 1, 0, 0, 0)
    aq_s = Es
    sl = ineq.slack_I3(As, Bs, Cs, 0, 0)
    assert_eq('sigma5 I3 violation value', sl, -53549100)
    ok, info = lp_dual.dual_I3(5, alpha_s, p_s, aq_s)
    # rhs is the dual objective; negative rhs proves LP infeasibility
    assert ok and info[1]['rhs'] == -53549100, info
    # a realizable small semigroup: m=3,k=(0,2,4), q=4 alpha=(1,0,1,0,1)
    inv = kunz.invariants_from_kunz(3, (0, 2, 4))
    sl = ineq.slacks_for_invariants(inv)
    assert sl['I3'] >= 0 and sl.get('I4', 1) >= 0, sl
    # negative/tamper control: a synthetic profile violating I3
    assert ineq.slack_I3(2, 0, 5, 0, 0) < 0
    return True


def main():
    b = check_controls_saved()
    d = check_row_counts_saved()
    check_witnesses_and_duals()
    lines = []
    lines.append('M1_UNIFORM_INEQUALITIES_PASSED')
    lines.append('box_total_valid_kunz=%d box_invariants=%d box_topheavy_qge4=%d' %
                 (b['total_valid_kunz'], b['invariants_qge2'], b['topheavy_qge4']))
    lines.append('box_sha256=%s' % b['box_canonical_sha256'])
    lines.append('box_dual_checks=%d dual_bad=%d' % (b['dual_checks'], b['dual_bad']))
    for cell in ('q4_L40', 'q5_L39', 'q6_L42'):
        e = EXPECTED[cell]
        lines.append('%s rows=%d survive=%d union_viol=%d stream_sha=%s viol_sha=%s' %
                     (cell, e['rows'], e['surviving_rows'],
                      e['union_violations'], e['row_stream_sha256'],
                      e['violating_rows_sha256']))
    lines.append('feasible_subset_zero_violation_checked=%d' %
                 len(EXPECTED['feasible_subsets']))
    txt = '\n'.join(lines) + '\n'
    with open(os.path.join(PKG, 'logs', 'verify_all.out'), 'w') as f:
        f.write(txt)
    print(txt, end='')


if __name__ == '__main__':
    main()
