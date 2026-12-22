#!/usr/bin/env python3
import json, os
data = json.load(open(os.path.join(os.path.dirname(__file__), 'certs_data.json')))
lines = []
lines.append("\n/-! ## Headline invariant theorems for the verified witnesses -/\n")
names = ['d_min14','d_family_b2','d_family_b3','d_family_b4','d_family_b5','d_q10','d_q11','d_q12','d_q14','d_q4min','d_q6','d_conc_q4']
for name in names:
    d = data[name]
    q = d['q']; p = d['p']
    conj = []
    conj.append(f"(certNS {name} {name}_check).mult = {d['m']}")
    conj.append(f"(certNS {name} {name}_check).conductor = {d['c']}")
    conj.append(f"(certNS {name} {name}_check).q = {q}")
    conj.append(f"(certNS {name} {name}_check).rho = {d['rho']}")
    for j in range(1,q):
        conj.append(f"(certNS {name} {name}_check).p {j} = {p[j-1]}")
    conj.append(f"(certNS {name} {name}_check).p {q} = {d['pq']}")
    conj.append(f"(certNS {name} {name}_check).dq = {d['dq']}")
    conj.append(f"(certNS {name} {name}_check).L.card = {d['Lcard']}")
    conj.append(f"(certNS {name} {name}_check).W0 = {d['W0']}")
    conj.append(f"(certNS {name} {name}_check).W = {d['W']}")
    stmt = " ∧\n    ".join(conj)
    lines.append(f"theorem {name}_invariants :\n    {stmt} := by")
    lines.append(f"  have hinv := Check.sound {name} {name}_check")
    # first four and profile entries, then rest
    rest = (q-1) + 5  # profile, pq, dq, Lcard, W0, W
    holes = ", ".join(["?_"] * rest)
    lines.append(f"  refine ⟨hinv.mult_eq, hinv.cond_eq, hinv.q_eq, hinv.rho_eq, {holes}⟩")
    for j in range(1,q):
        lines.append(f"  · rw [hinv.p_eq {j} (by native_decide) (by native_decide)]; native_decide")
    lines.append("  · exact hinv.pq_eq")
    lines.append("  · exact hinv.dq_eq")
    lines.append(f"  · rw [hinv.L_eq]; native_decide")
    lines.append("  · exact hinv.W0_eq")
    lines.append("  · exact hinv.W_eq")
    lines.append("")
lines.append("""
/-- The refutation of the support-{1,2}, p_2 >= 1 conjecture `W0 >= 0`
at depth 7, multiplicity 14, with profile `(1,2,0,0,0,0)`. -/
theorem support12_refutation_W0_negative :
    (certNS d_min14 d_min14_check).q = 7 ∧
    (certNS d_min14 d_min14_check).rho = 0 ∧
    (certNS d_min14 d_min14_check).p 1 = 1 ∧
    (certNS d_min14 d_min14_check).p 2 = 2 ∧
    (certNS d_min14 d_min14_check).p 3 = 0 ∧
    (certNS d_min14 d_min14_check).p 4 = 0 ∧
    (certNS d_min14 d_min14_check).p 5 = 0 ∧
    (certNS d_min14 d_min14_check).p 6 = 0 ∧
    (certNS d_min14 d_min14_check).W0 = -1 ∧
    (certNS d_min14 d_min14_check).W = 63 := by
  rcases d_min14_invariants with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩
  exact ⟨h3, h4, h5, h6, h7, h8, h9, h10, h14, h15⟩
""")
lines.append("\nend Support12Cert\n")
base='lean/Support12Certs.lean'
# regenerate base from emitter
import subprocess
out=subprocess.check_output(['python3','scripts/emit_witness.py','d_min14','d_family_b2','d_family_b3','d_family_b4','d_family_b5','d_q10','d_q11','d_q12','d_q14','d_q4min','d_q6','d_conc_q4'], text=True)
out=out.replace('import CertSound\n','import CertSound\n\nset_option maxRecDepth 200000\n')
if out.rstrip().endswith('end Support12Cert'):
    out=out.rstrip()[:-len('end Support12Cert')]
open(base,'w').write(out + "\n".join(lines))
