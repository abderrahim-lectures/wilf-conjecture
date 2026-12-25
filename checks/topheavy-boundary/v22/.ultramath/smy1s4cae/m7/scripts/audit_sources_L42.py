#!/usr/bin/env python3
"""Source/binary provenance audit for the (q,L)=(6,42) cell package.

Verifies that every inherited generator/verifier/search source is
byte-identical to the accepted research/topheavy-beyond-9/D6 scripts,
that the L41->L42 drivers are exact documented path substitutions, and that
the four compiled binaries match the accepted D6 binary SHA-256 values.
Exact SHA-256 only."""
import hashlib, os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..'))

INHERITED = {
    'audit_q6_L40.py': 'e2f778dbf8f80d203af9304c22943a6571da7fa0a770ec576b4de435b2e7721a',
    'audit_q6_L41.py': '2800906c3ff8ab4d71784a7ae2429f1b78ca2b996d257e217b0a86122b62b7a2',
    'audit_sources.py': '4b63d1b681242a783dbc0005e2d43fb787e115d481097b56c9adf2c8dcf38194',
    'check_positive_strict.py': 'e10bfad87cee8fe8767133f26ccb58ea14c766f8109599cd0be432f62f1b1442',
    'check_search_output.py': '1b7142566109440b24825b512559acc6149a77dade2007369747482f667f15d7',
    'core_m3/analytic_core.py': '4eece7741f7f962f3b1ecd46809c7c71ac3594aa8a48c6fceb1233f34524cbec',
    'core_m3/sharp_lp.py': '733432b8a8512bbe75fa5a3423016668f12fba219b71b180c3ac34c8f0b27a36',
    'core_m3/verify_sharp.py': '37a830c82988b2bb0b9e7a143391ae87b9fdd856a6a2d40f4d8a70d9b9e7874e',
    'enum_signatures_fast.cpp': 'a42c995d57627f196e359d6f3b7c1038fd9b758c85a3f7d3e136ac993636eb60',
    'filter_shard_exclude_cert.py': '87ad1b7a15bbcc0929ee0939a3274b36868bc85575389aa7157f6d702bf7e273',
    'gen_farkas.py': '39811fd9387b65149080f318d46c79e00f34fc5751d50fe6b0a2bd3b14d093ea',
    'indep_search.cpp': 'fc2ec80b3267a50e2b59cafee96dc2ee77461fbbb15a3e90cf2e141b6cb93cb5',
    'make_width_chunk00.py': '6de0c48d9e3a03a65f6fb1fb3fa65e3c2e569d634038278d5a3439fc50501ce6',
    'merge_farkas_q6_L41.py': '5b2e738f9a6ea95d492c0f43ebbac6f73cf8a41b91b58b4c94673eb15c8c4ed8',
    'merge_sharp_q6_L41.py': '7fce3fa9a44274bcc73c2ecfa138072d2294f800ef6f9d3fdc30a30c5b912915',
    'merge_width_q6_L41.py': 'e13ccac2a76293187d009a0ca6b485e31e28feac1cfc5d5cfb71c511c5fae570',
    'run_lp_shards.py': '064e2dd407ccb392b18f2f01570240d8934486b6badecc67149aed4fa4ceadd3',
    'run_sharp_shards.py': 'd4d8ed7091be1030e2feddd1459594514a7f856ebdd387893e9e8aec3b0b8cc7',
    'run_width_shards.py': '2fc767993dee256d7be7effb99bba5477072563807a6f028e1a5f8509b6cdc3c',
    'search_v7.cpp': '6face1e528084f1cf3a7689f0187c4bf077db344d4bf138a70cb16831892269c',
    'shard_by_key.py': '35cb4ce0e902b589ae247a1ebb0ec78e6dff20ff4324c98651d64341f4f0df30',
    'sharp_filter_ours.py': '64fe31b1fef26f92d84ebd5e2c3c388579406fdc4c8512cd73202298d4c47891',
    'verify_farkas.py': '77a546c95ac1dfb92a633c8713966893fd3c1d59d657082ec8574a4771a07346',
    'verify_rows_q6.cpp': '668cf3b89f7edb4d6fa5c4ce850e1017b70bf651d0e67d810277523af0c20224',
    'verify_sharp_ours.py': 'e6b2350754cfcf1c5ce02ae1164d65d4bc9fe65dbd0c7aedd7f30727d0e8d92b',
    'width_lp_ours.py': '5ec823f1d19a4daed3934a7ac02e03c1190cdfc1fcd8e6b56610db5bc5ad3b15',
}
BIN_SHA = {
    'enum_signatures_fast': '3d75990fd56673bf2e3fbe24522583d16d4d44d4cb081808318ccbc11cebdd5c',
    'verify_rows_q6': 'db68184b41fc0dfa71cb2ab21651759b4c83f0f25e1d6a5101a6afc22c15e71e',
    'search_v7': '80c9a043a77748d957444689ef24b54c67dd1ddc2f4c0a0b7c51b5d2d9f260a7',
    'unpruned_search': '87d5829f1cf6cb50559e2a9d9064379c9f98f0649c93e8af007b994714ce035a',
}
NEW = ["run_width_shards_L42.py", "merge_width_q6_L42.py", "merge_search_parts.py",
       "audit_q6_L42.py", "check_search_split_control.py"]


def sha256(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''):
            h.update(b)
    return h.hexdigest()


def main():
    scr = os.path.join(ROOT, 'scripts')
    print('== inherited D6 sources (byte-identical) ==')
    for rel, exp in sorted(INHERITED.items()):
        got = sha256(os.path.join(scr, rel))
        assert got == exp, (rel, got, exp)
        print(f'OK inherited {rel} {got}')
    print('== L41->L42 path-substituted drivers ==')
    subs = [('run_lp_shards.py', 'run_lp_shards_L42.py'),
            ('merge_farkas_q6_L41.py', 'merge_farkas_q6_L42.py'),
            ('merge_sharp_q6_L41.py', 'merge_sharp_q6_L42.py')]
    for src, dst in subs:
        s = open(os.path.join(scr, src)).read().replace("q6_L41", "q6_L42")
        d = open(os.path.join(scr, dst)).read()
        assert s == d, (src, dst)
        print(f'OK substituted {src} -> {dst} {sha256(os.path.join(scr, dst))}')
    print('== new drivers ==')
    for rel in NEW:
        print(f"NEW {rel} {sha256(os.path.join(scr, rel))}")
    print('== compiled binaries ==')
    for name, exp in sorted(BIN_SHA.items()):
        p = os.path.join(ROOT, 'build', name)
        assert os.path.exists(p), p
        got = sha256(p)
        assert got == exp, (name, got, exp)
        print(f'OK binary {name} {got}')
    print('SOURCE_AUDIT_PASSED')
    return 0


if __name__ == '__main__':
    sys.exit(main())
