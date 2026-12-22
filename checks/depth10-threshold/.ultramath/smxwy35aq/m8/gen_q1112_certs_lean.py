#!/usr/bin/env python3
"""Extract the exact minimum-margin q=11/12 base certificates and emit a
Lean 4 file whose kernel-checked `native_decide` verifies all eight records
through DualCertificateString.checkString.

Requires the copied DualCertificate.olean and DualCertificateString.olean in
the current directory and LEAN_PATH=".:$LEAN_PATH".
"""
import gzip, json, os, sys
from fractions import Fraction as F
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import model_indep as M

ROOT = '../../../research/corrected-general-q10/m6_ext/out'
# minimum-margin record in each of the eight base files (found by scan_min_records.py)
TARGETS = [
    ('base_q11_n3.jsonl.gz', [1,2,0,0,0,0,0,0,0,0], '1/3', '3/8', 1),
    ('base_q11_n4.jsonl.gz', [3,1,0,0,0,0,0,0,0,0], '0', '1/10', 1),
    ('base_q11_n5.jsonl.gz', [4,1,0,0,0,0,0,0,0,0], '0', '1/10', 1),
    ('base_q11_n6.jsonl.gz', [5,1,0,0,0,0,0,0,0,0], '0', '1/10', 1),
    ('base_q12_n3.jsonl.gz', [1,2,0,0,0,0,0,0,0,0,0], '3/7', '4/9', 1),
    ('base_q12_n4.jsonl.gz', [3,1,0,0,0,0,0,0,0,0,0], '0', '1/11', 1),
    ('base_q12_n5.jsonl.gz', [4,1,0,0,0,0,0,0,0,0,0], '0', '1/11', 1),
    ('base_q12_n6.jsonl.gz', [5,1,0,0,0,0,0,0,0,0,0], '0', '1/11', 1),
]

def find_record(fn, p, lam, mu, op):
    with gzip.open(os.path.join(ROOT, fn), 'rt') as f:
        for line in f:
            if not line.strip(): continue
            r = json.loads(line)
            if r['p'] == p and r['lam'] == lam and r['mu'] == mu and r['op'] == op:
                return r
    raise KeyError((fn, p, lam, mu, op))

def main():
    entries = []
    summary = []
    for idx, (fn, p, lam, mu, op) in enumerate(TARGETS):
        q = 11 if 'q11' in fn else 12
        n = sum(p)
        rec = find_record(fn, p, lam, mu, op)
        model = M.build_model(rec['p'], F(rec['lam']), F(rec['mu']), bool(rec['op']), q)
        lb = M.verify_dual(model, rec['y'])
        stored = F(rec['lb'][0], rec['lb'][1])
        assert lb == stored, (fn, lb, stored)
        lbB = lb + M.Phi(q, n) - M.Bfun(q, n)
        assert lbB > F(-1)
        target = F(-1) - (M.Phi(q, n) - M.Bfun(q, n))
        s = M.encode_model_for_lean(model, rec['y'], target)
        assert len(s.split('|')) == 8
        entries.append((idx, q, n, p, lam, mu, op, model['N'], len(model['rows']), len(rec['y']), lbB, s))
        summary.append(dict(idx=idx, q=q, n=n, p=p, lam=lam, mu=mu, op=op,
                            N=model['N'], M=len(model['rows']), ysup=len(rec['y']),
                            lb=[lb.numerator, lb.denominator],
                            lbB=[lbB.numerator, lbB.denominator],
                            target=[target.numerator, target.denominator],
                            string_length=len(s)))
        print(f'case {idx}: q={q} n={n} p={p} N={model["N"]} M={len(model["rows"])} '
              f'ysup={len(rec["y"])} lbB={lbB} strlen={len(s)}')
    os.makedirs('out', exist_ok=True)
    json.dump(summary, open('out/lean_cert_summary.json', 'w'), indent=2)
    lines = []
    lines.append('import DualCertificateString')
    lines.append('set_option maxHeartbeats 8000000')
    lines.append('open DualCertificateString')
    lines.append('open DualCertificate')
    lines.append('')
    lines.append('namespace CertQ1112')
    lines.append('')
    for (idx, q, n, p, lam, mu, op, N, Mrows, ysup, lbB, s) in entries:
        lines.append(f'-- case {idx}: q={q} n={n} p={p} cell=[{lam},{mu}] open={op} N={N} M={Mrows} ysup={ysup} lbB={lbB}')
        lines.append(f'def cert{idx} : String :=')
        lines.append(f'  "{s}"')
        lines.append('')
    lines.append('def encodedList : List String := [')
    lines.append('  ' + ',\n  '.join(f'cert{i}' for i in range(len(entries))))
    lines.append(']')
    lines.append('')
    lines.append('theorem batch_ok : encodedList.all checkString = true := by native_decide')
    lines.append('')
    for i in range(len(entries)):
        lines.append(f'theorem cert{i}_ok : checkString cert{i} = true := by')
        lines.append(f'  exact (List.all_eq_true.mp batch_ok) cert{i} (by simp [encodedList])')
        lines.append('')
    lines.append('theorem encoded_check_sound {s : String} (hs : s ∈ encodedList) :')
    lines.append('    ∃ d : ModelData, parseData s = some d ∧')
    lines.append('      ∀ x : ℕ → ℚ,')
    lines.append('        (∀ k < d.N, k ∉ d.free → 0 ≤ x k) →')
    lines.append('        (∀ ri < d.rows.length,')
    lines.append('          rowEvalList x (d.rows.getD ri []) ≤ d.ubs.getD ri 0) →')
    lines.append('        d.target < d.const + objEval d.N d.c x := by')
    lines.append('  exact checkString_sound ((List.all_eq_true.mp batch_ok) s hs)')
    lines.append('')
    lines.append('end CertQ1112')
    open('Q1112Certs.lean', 'w').write('\n'.join(lines) + '\n')
    print('wrote Q1112Certs.lean', len('\n'.join(lines)), 'bytes')

if __name__ == '__main__':
    main()
