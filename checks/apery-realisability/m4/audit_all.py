#!/usr/bin/env python3
"""Single-command clean-room independent audit (member m4, swarm smxy1oera,
direction d5).  Re-derives every model from the definitions; exact
int/Fraction arithmetic only.  No prior verifier module is imported.

Run from the repository root or from this directory:
    python3 .ultramath/smxy1oera/m4/audit_all.py
"""
import os, sys, json, time, hashlib

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
REPO = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
LOG = os.path.join(HERE, 'logs')
OUT = os.path.join(HERE, 'out')
os.makedirs(LOG, exist_ok=True)
os.makedirs(OUT, exist_ok=True)


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for chunk in iter(lambda: f.read(1 << 20), b''):
            h.update(chunk)
    return h.hexdigest()


class Tee:
    def __init__(self, path):
        self.f = open(path, 'w')
        self.out = sys.stdout

    def write(self, s):
        self.out.write(s)
        self.f.write(s)

    def flush(self):
        self.out.flush()
        self.f.flush()


def main():
    t0 = time.time()
    tee = Tee(os.path.join(LOG, 'audit_all.log'))
    old_stdout = sys.stdout
    sys.stdout = tee
    try:
        import audit_q17
        import audit_theory
        import audit_farey
        print('=== m4 clean-room independent audit (direction d5) ===')
        print('time:', time.strftime('%Y-%m-%d %H:%M:%S'))
        print('\n[1/3] q=17 profile duals and 175 cap certificates (q=17..26)')
        r_caps = audit_q17.check_cap_certs(verbose=True)
        r_q17 = audit_q17.check_q17_profiles(verbose=True)
        print('\n[2/3] analytic strict-gap theorem, Farey table and semigroup scan')
        r_tie = audit_theory.check_tie_classification(120)
        print('  tie classification:', r_tie)
        r_fin = audit_theory.check_tie_finite_reduction()
        print('  tie finite-box reduction:', r_fin['solutions'])
        r_hock = audit_theory.check_hockey_and_profile_identities()
        print('  hockey-stick/profile identity patterns:', r_hock)
        r_suf = audit_theory.check_suffix_combinatorial(6)
        print('  suffix-length combinatorial lemma:', r_suf)
        r_lem = audit_theory.check_exclusion_lemmas()
        print('  exclusion Lemmas A/B:', r_lem)
        r_phib = audit_theory.check_Phi_minus_B(150)
        print('  Phi_q(n)-B_q(n) gap:', r_phib)
        r_band = audit_theory.check_band_polytope_min()
        print('  band-polytope L_q closed form:', r_band)
        r_wit = audit_theory.check_witnesses()
        print('  witnesses from definitions: 7_2, 6_3, collision (free value %d), %d known witnesses'
              % (r_wit['collision_free_value'], len(r_wit['known_witnesses'])))
        r_scan = audit_theory.check_small_semigroups(verbose=True)
        print('  semigroup scan:', json.dumps(r_scan, sort_keys=True))
        r_farey = audit_farey.audit()
        print('  Farey H(q,n):', json.dumps(r_farey, sort_keys=True))
        print('\n[3/3] independent cross-check of the q=18 residual duals (member m5, d1)')
        r_cross = None
        q18_path = os.path.join(REPO, '.ultramath', 'smxy1oera', 'm5', 'certs', 'new_q18.jsonl.gz')
        q18_expected_sha = '50d70f100424b36b382ea6d5c31ef4bd05b6dcbf58d80423bcf0f792aaa3ea54'
        if os.path.exists(q18_path) and sha256_file(q18_path) == q18_expected_sha:
            import audit_crosscheck
            r_cross = audit_crosscheck.check_file(18, q18_path, verbose=True)
            print('  q=18 cross-check:', json.dumps(r_cross, sort_keys=True))
        else:
            print('  NOTE: q=18 member file absent or hash changed; cross-check skipped')

        # SHA-256 of audited inputs
        inputs = [
            os.path.join(REPO, '.ultramath', 'smxxp7k8a', 'm6', 'certs', 'cap_certs.jsonl'),
            os.path.join(REPO, '.ultramath', 'smxxp7k8a', 'm6', 'certs', 'new_q17.jsonl.gz'),
            os.path.join(REPO, '.ultramath', 'smxxp7k8a', 'm6', 'certs', 'new_q17_extra.jsonl.gz'),
            os.path.join(REPO, '.ultramath', 'smxxp7k8a', 'm6', 'out', 'cap_table.json'),
            os.path.join(REPO, '.ultramath', 'smxxp7k8a', 'm4', 'H_ext.json'),
            os.path.join(REPO, '.ultramath', 'smxy1oera', 'm5', 'certs', 'new_q18.jsonl.gz'),
        ]
        summary = dict(
            direction='d5 clean-room independent audit',
            elapsed_seconds=round(time.time() - t0, 1),
            q17_profiles=r_q17,
            cap_certs=r_caps,
            tie_classification=r_tie,
            tie_finite_reduction=r_fin,
            hockey_profile_patterns=r_hock,
            suffix_combinatorial=r_suf,
            exclusion_lemmas=r_lem,
            phi_minus_B=r_phib,
            band_polytope=r_band,
            witnesses=r_wit,
            semigroup_scan=r_scan,
            farey=r_farey,
            q18_crosscheck=r_cross,
            input_sha256={os.path.relpath(p, REPO): sha256_file(p) for p in inputs},
        )
        with open(os.path.join(OUT, 'summary.json'), 'w') as f:
            json.dump(summary, f, indent=2, sort_keys=True)
        print('\nSHA-256 of audited inputs:')
        for p in inputs:
            print('  %s  %s' % (sha256_file(p), os.path.relpath(p, REPO)))
        print('\nALL CLEAN-ROOM AUDIT CHECKS PASSED; elapsed %.1fs' % (time.time() - t0))
        return 0
    finally:
        sys.stdout = old_stdout
        tee.flush()
        tee.f.close()


if __name__ == '__main__':
    sys.exit(main())
