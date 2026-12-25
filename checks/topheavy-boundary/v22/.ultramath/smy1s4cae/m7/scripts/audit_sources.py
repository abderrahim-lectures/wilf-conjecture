#!/usr/bin/env python3
"""Source audit for D6 (cell q=6, |L|=41).

Establishes that every inherited generator/verifier/search source in this
package is byte-identical to the accepted D2_q6_L40 (research/topheavy-beyond-7)
source or differs only by the documented q6_L40 -> q6_L41 cell-path
substitution, and that the intermediate drivers copied from
research/topheavy-beyond-8/D3_q6_L41 are byte-identical.  Exact SHA-256 only.
"""
import hashlib, os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..'))

# Accepted D2_q6_L40 (research/topheavy-beyond-7/D2_q6_L40/SHA256SUMS) sources.
D2_IDENTICAL = {
    'audit_q6_L40.py': 'e2f778dbf8f80d203af9304c22943a6571da7fa0a770ec576b4de435b2e7721a',
    'check_positive_strict.py': 'e10bfad87cee8fe8767133f26ccb58ea14c766f8109599cd0be432f62f1b1442',
    'check_search_output.py': '1b7142566109440b24825b512559acc6149a77dade2007369747482f667f15d7',
    'enum_signatures_fast.cpp': 'a42c995d57627f196e359d6f3b7c1038fd9b758c85a3f7d3e136ac993636eb60',
    'filter_shard_exclude_cert.py': '87ad1b7a15bbcc0929ee0939a3274b36868bc85575389aa7157f6d702bf7e273',
    'gen_farkas.py': '39811fd9387b65149080f318d46c79e00f34fc5751d50fe6b0a2bd3b14d093ea',
    'indep_search.cpp': 'fc2ec80b3267a50e2b59cafee96dc2ee77461fbbb15a3e90cf2e141b6cb93cb5',
    'search_v7.cpp': '6face1e528084f1cf3a7689f0187c4bf077db344d4bf138a70cb16831892269c',
    'shard_by_key.py': '35cb4ce0e902b589ae247a1ebb0ec78e6dff20ff4324c98651d64341f4f0df30',
    'sharp_filter_ours.py': '64fe31b1fef26f92d84ebd5e2c3c388579406fdc4c8512cd73202298d4c47891',
    'verify_farkas.py': '77a546c95ac1dfb92a633c8713966893fd3c1d59d657082ec8574a4771a07346',
    'verify_rows_q6.cpp': '668cf3b89f7edb4d6fa5c4ce850e1017b70bf651d0e67d810277523af0c20224',
    'verify_sharp_ours.py': 'e6b2350754cfcf1c5ce02ae1164d65d4bc9fe65dbd0c7aedd7f30727d0e8d92b',
    'core_m3/analytic_core.py': '4eece7741f7f962f3b1ecd46809c7c71ac3594aa8a48c6fceb1233f34524cbec',
    'core_m3/sharp_lp.py': '733432b8a8512bbe75fa5a3423016668f12fba219b71b180c3ac34c8f0b27a36',
    'core_m3/verify_sharp.py': '37a830c82988b2bb0b9e7a143391ae87b9fdd856a6a2d40f4d8a70d9b9e7874e',
}
# D2 sources with only the documented path substitution(s).
D2_SUBST = {
    'run_lp_shards.py': ('c196f8369eea2726a64b476b4c5b5a859f10a2dc52410dc9760e3c5629bfdbb0',
                         '064e2dd407ccb392b18f2f01570240d8934486b6badecc67149aed4fa4ceadd3',
                         [('q6_L40', 'q6_L41')]),
    'width_lp_ours.py': ('e83ef3f227a8ec4f77ff239d6423cbea43fba33a99a361453ffbdd7914dbab28',
                         '5ec823f1d19a4daed3934a7ac02e03c1190cdfc1fcd8e6b56610db5bc5ad3b15',
                         [('q6_L40', 'q6_L41'), ('CELLS = [(6, 40)]', 'CELLS = [(6, 41)]')]),
}
# Intermediate D3_q6_L41 (beyond-8) drivers, byte-identical.
D3_IDENTICAL = {
    'merge_farkas_q6_L41.py': '5b2e738f9a6ea95d492c0f43ebbac6f73cf8a41b91b58b4c94673eb15c8c4ed8',
    'merge_sharp_q6_L41.py': '7fce3fa9a44274bcc73c2ecfa138072d2294f800ef6f9d3fdc30a30c5b912915',
    'run_sharp_shards.py': 'd4d8ed7091be1030e2feddd1459594514a7f856ebdd387893e9e8aec3b0b8cc7',
    'run_lp_shards.py': '064e2dd407ccb392b18f2f01570240d8934486b6badecc67149aed4fa4ceadd3',
    'width_lp_ours.py': '5ec823f1d19a4daed3934a7ac02e03c1190cdfc1fcd8e6b56610db5bc5ad3b15',
}
NEW_D6 = ['make_width_chunk00.py', 'run_width_shards.py', 'merge_width_q6_L41.py',
          'audit_q6_L41.py', 'audit_sources.py']
BIN_SHA = {
    'enum_signatures_fast': '3d75990fd56673bf2e3fbe24522583d16d4d44d4cb081808318ccbc11cebdd5c',
    'verify_rows_q6': 'db68184b41fc0dfa71cb2ab21651759b4c83f0f25e1d6a5101a6afc22c15e71e',
    'search_v7': '80c9a043a77748d957444689ef24b54c67dd1ddc2f4c0a0b7c51b5d2d9f260a7',
    'unpruned_search': '87d5829f1cf6cb50559e2a9d9064379c9f98f0649c93e8af007b994714ce035a',
}
D2_DIR = os.path.abspath(os.path.join(ROOT, '..', '..', 'topheavy-beyond-7', 'D2_q6_L40', 'scripts'))
D3_DIR = os.path.abspath(os.path.join(ROOT, '..', '..', 'topheavy-beyond-8', 'D3_q6_L41', 'scripts'))


def sha256(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''):
            h.update(b)
    return h.hexdigest()


def main():
    scr = os.path.join(ROOT, 'scripts')
    print('== inherited D2 sources (byte-identical) ==')
    for rel, exp in sorted(D2_IDENTICAL.items()):
        got = sha256(os.path.join(scr, rel))
        assert got == exp, (rel, got, exp)
        if os.path.exists(D2_DIR):
            ext = sha256(os.path.join(D2_DIR, rel))
            assert ext == exp, (rel, ext)
        print(f'OK identical {rel} {got}')
    print('== inherited D2 sources (path substitution only) ==')
    for rel, (exp_orig, exp_new, subs) in sorted(D2_SUBST.items()):
        got = sha256(os.path.join(scr, rel))
        assert got == exp_new, (rel, got, exp_new)
        if os.path.exists(D2_DIR):
            src = open(os.path.join(D2_DIR, rel)).read()
            assert hashlib.sha256(src.encode()).hexdigest() == exp_orig
            out = src
            for a, b in subs:
                out = out.replace(a, b)
            assert out == open(os.path.join(scr, rel)).read(), rel
        print(f'OK substituted {rel} {exp_orig} -> {got} via {subs}')
    print('== D3_q6_L41 intermediate drivers (byte-identical) ==')
    for rel, exp in sorted(D3_IDENTICAL.items()):
        got = sha256(os.path.join(scr, rel))
        assert got == exp, (rel, got, exp)
        if os.path.exists(D3_DIR):
            ext = sha256(os.path.join(D3_DIR, rel))
            assert ext == exp, (rel, ext)
        print(f'OK D3-identical {rel} {got}')
    print('== new D6 drivers ==')
    for rel in NEW_D6:
        got = sha256(os.path.join(scr, rel))
        print(f'NEW {rel} {got}')
    print('== compiled binaries (if built) ==')
    for name, exp in sorted(BIN_SHA.items()):
        p = os.path.join(ROOT, 'build', name)
        if os.path.exists(p):
            got = sha256(p)
            assert got == exp, (name, got, exp)
            print(f'OK binary {name} {got}')
    print('SOURCE_AUDIT_PASSED')
    return 0


if __name__ == '__main__':
    sys.exit(main())
