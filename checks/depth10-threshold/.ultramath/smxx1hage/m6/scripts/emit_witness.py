#!/usr/bin/env python3
import json, sys, os
data = json.load(open(os.path.join(os.path.dirname(__file__), 'certs_data.json')))
names = sys.argv[1:] or ['d_min14']

def lean_finset(xs):
    if not xs: return "(∅ : Finset ℕ)"
    return "({" + ", ".join(str(x) for x in xs) + "} : Finset ℕ)"

def lean_def(name, d):
    return "\n".join([
        f"def {name} : CertData where",
        f"  c := {d['c']}",
        f"  m := {d['m']}",
        f"  q := {d['q']}",
        f"  rho := {d['rho']}",
        f"  L := {lean_finset(d['L'])}",
        f"  A := {lean_finset(d['A'])}",
        f"  P := {lean_finset(d['P'])}",
        f"  p := {d['p']}",
        f"  pq := {d['pq']}",
        f"  dq := {d['dq']}",
        f"  Lcard := {d['Lcard']}",
        f"  W0 := {d['W0']}",
        f"  W := {d['W']}",
    ])

print("import CertSound")
print()
print("namespace Support12Cert")
print()
for name in names:
    d = data[name]
    print(lean_def(name, d))
    print()
    print(f"theorem {name}_check : Check {name} := by native_decide")
    print()
# minimal witness headline
if 'd_min14' in names:
    print("""theorem support12_minimal_witness :
    (certNS d_min14 d_min14_check).mult = 14 ∧
    (certNS d_min14 d_min14_check).conductor = 98 ∧
    (certNS d_min14 d_min14_check).q = 7 ∧
    (certNS d_min14 d_min14_check).rho = 0 ∧
    (certNS d_min14 d_min14_check).p 1 = 1 ∧
    (certNS d_min14 d_min14_check).p 2 = 2 ∧
    (certNS d_min14 d_min14_check).p 3 = 0 ∧
    (certNS d_min14 d_min14_check).p 4 = 0 ∧
    (certNS d_min14 d_min14_check).p 5 = 0 ∧
    (certNS d_min14 d_min14_check).p 6 = 0 ∧
    (certNS d_min14 d_min14_check).p 7 = 4 ∧
    (certNS d_min14 d_min14_check).dq = 10 ∧
    (certNS d_min14 d_min14_check).L.card = 23 ∧
    (certNS d_min14 d_min14_check).W0 = -1 ∧
    (certNS d_min14 d_min14_check).W = 63 := by
  have hinv := Check.sound d_min14 d_min14_check
  refine ⟨hinv.mult_eq, hinv.cond_eq, hinv.q_eq, hinv.rho_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hinv.p_eq 1 (by native_decide) (by native_decide)]; native_decide
  · rw [hinv.p_eq 2 (by native_decide) (by native_decide)]; native_decide
  · rw [hinv.p_eq 3 (by native_decide) (by native_decide)]; native_decide
  · rw [hinv.p_eq 4 (by native_decide) (by native_decide)]; native_decide
  · rw [hinv.p_eq 5 (by native_decide) (by native_decide)]; native_decide
  · rw [hinv.p_eq 6 (by native_decide) (by native_decide)]; native_decide
  · simpa [d_min14] using hinv.pq_eq
  · simpa [d_min14] using hinv.dq_eq
  · rw [hinv.L_eq]; native_decide
  · simpa [d_min14] using hinv.W0_eq
  · simpa [d_min14] using hinv.W_eq
""")
print("end Support12Cert")
