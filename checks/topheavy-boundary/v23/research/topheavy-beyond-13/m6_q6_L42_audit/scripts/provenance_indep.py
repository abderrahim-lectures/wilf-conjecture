#!/usr/bin/env python3
"""Independent provenance audit: compare m7 scripts byte-for-byte with the
accepted D6 scripts (research/topheavy-beyond-9/D6/scripts), check documented
L41->L42 substitutions, verify compiled binary SHA-256 pins and that m7 build
binaries match ours. Exact SHA-256 / byte comparison only."""
import hashlib, os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
MY = os.path.dirname(HERE)
REPO = os.path.abspath(os.path.join(MY, '..', '..', '..'))
M7 = os.path.join(REPO, '.ultramath', 'smy1s4cae', 'm7')
D6 = os.path.join(REPO, 'research', 'topheavy-beyond-9', 'D6')
M7S = os.path.join(M7, 'scripts')
D6S = os.path.join(D6, 'scripts')
BIN_PIN = {
    'enum_signatures_fast': '3d75990fd56673bf2e3fbe24522583d16d4d44d4cb081808318ccbc11cebdd5c',
    'verify_rows_q6': 'db68184b41fc0dfa71cb2ab21651759b4c83f0f25e1d6a5101a6afc22c15e71e',
    'search_v7': '80c9a043a77748d957444689ef24b54c67dd1ddc2f4c0a0b7c51b5d2d9f260a7',
    'unpruned_search': '87d5829f1cf6cb50559e2a9d9064379c9f98f0649c93e8af007b994714ce035a',
}
INHERITED = [
 'audit_q6_L40.py','audit_q6_L41.py','audit_sources.py','check_positive_strict.py',
 'check_search_output.py','core_m3/analytic_core.py','core_m3/sharp_lp.py',
 'core_m3/verify_sharp.py','enum_signatures_fast.cpp','filter_shard_exclude_cert.py',
 'gen_farkas.py','indep_search.cpp','make_width_chunk00.py','merge_farkas_q6_L41.py',
 'merge_sharp_q6_L41.py','merge_width_q6_L41.py','run_lp_shards.py',
 'run_sharp_shards.py','run_width_shards.py','search_v7.cpp','shard_by_key.py',
 'sharp_filter_ours.py','verify_farkas.py','verify_rows_q6.cpp',
 'verify_sharp_ours.py','width_lp_ours.py',
]
def sha256(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''):
            h.update(b)
    return h.hexdigest()

def main():
    # inherited sources byte-identical to accepted D6
    for rel in INHERITED:
        a = open(os.path.join(D6S, rel), 'rb').read()
        b = open(os.path.join(M7S, rel), 'rb').read()
        assert a == b, rel
    print(f'INHERITED_SOURCES_BYTE_IDENTICAL count={len(INHERITED)}')
    # documented substitutions
    subs = [('run_lp_shards.py', 'run_lp_shards_L42.py'),
            ('merge_farkas_q6_L41.py', 'merge_farkas_q6_L42.py'),
            ('merge_sharp_q6_L41.py', 'merge_sharp_q6_L42.py')]
    for src, dst in subs:
        a = open(os.path.join(D6S, src)).read().replace('q6_L41', 'q6_L42')
        b = open(os.path.join(M7S, dst)).read()
        assert a == b, (src, dst)
        print(f'SUBSTITUTED_DRIVER_OK {src} -> {dst} sha256={sha256(os.path.join(M7S, dst))}')
    # new / adapted drivers: record hashes only
    for rel in ['audit_q6_L42.py','audit_sources_L42.py','check_search_split_control.py',
                'merge_search_parts.py','merge_width_q6_L42.py','run_width_shards_L42.py']:
        print(f'L42_SPECIFIC {rel} sha256={sha256(os.path.join(M7S, rel))}')
    # compiled binaries
    myb = os.path.join(MY, 'build')
    for name, exp in sorted(BIN_PIN.items()):
        got = sha256(os.path.join(myb, name))
        assert got == exp, (name, got, exp)
        p7 = os.path.join(M7, 'build', name)
        if os.path.exists(p7):
            assert sha256(p7) == exp, ('m7 build', name)
            extra = ' m7_build_identical=1'
        else:
            extra = ' m7_build_absent=1'
        print(f'BINARY_OK {name} sha256={got}{extra}')
    print('PROVENANCE_INDEP_PASSED')
    return 0

if __name__ == '__main__':
    sys.exit(main())
