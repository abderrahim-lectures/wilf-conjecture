#!/usr/bin/env python3
from math import comb
names=[('d_min14',2),('d_family_b2',2),('d_family_b3',3),('d_family_b4',4),('d_family_b5',5)]
lines=[]
lines.append("import Q7Structure\n")
lines.append("set_option maxRecDepth 200000\n")
lines.append("namespace Support12Cert\n")
lines.append("open NumericalSemigroup\n\n")
for name,b in names:
    vals=[1,0,b,0,0,comb(b+1,2),0,comb(b+2,3)]
    conj=" ∧\n    ".join([f"(certNS {name} {name}_check).alpha {i} = {vals[i]}" for i in range(8)])
    lines.append(f"theorem {name}_alpha_values :\n    {conj} := by\n")
    lines.append(f"  have hinv := Check.sound {name} {name}_check\n")
    lines.append(f"  have h0 : (certNS {name} {name}_check).alpha 0 = 1 :=\n    N2Assembly.alpha_zero_NS _ (by have := NS.q_pos (certNS {name} {name}_check); omega)\n")
    lines.append(f"  refine ⟨h0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩\n")
    for i in range(1,7):
        lines.append(f"  · rw [hinv.alpha_eq {i} (by decide) (by decide)]; native_decide\n")
    lines.append(f"  · rw [show (certNS {name} {name}_check).alpha 7 = alphaQComp {name}.m {name}.rho {name}.q {name}.A {name}.P from hinv.alphaq_eq]; native_decide\n")
    lines.append("")
    # derive W0 from alpha counts and profile n
    lines.append(f"theorem {name}_W0_from_alpha :\n    (certNS {name} {name}_check).W0 = - (Nat.choose ({b} + 1) 3 : ℤ) := by\n")
    lines.append(f"  have ha := {name}_alpha_values\n")
    lines.append(f"  rcases ha with ⟨ha0,ha1,ha2,ha3,ha4,ha5,ha6,ha7⟩\n")
    lines.append(f"  have hinv := Check.sound {name} {name}_check\n")
    lines.append(f"  have hn : (certNS {name} {name}_check).Pleft.card = {b+1} := by\n")
    lines.append(f"    rw [hinv.Pleft_eq]; native_decide\n")
    lines.append(f"  have hq : (certNS {name} {name}_check).q = 7 := hinv.q_eq\n")
    lines.append(f"  have hrho : (certNS {name} {name}_check).rho = 0 := hinv.rho_eq\n")
    lines.append(f"  exact q7_support12_W0_from_alpha (certNS {name} {name}_check) {b} hq hrho ha1 ha2 ha3 ha4 ha5 ha6 ha7 hn\n")
    lines.append("")
lines.append("end Support12Cert\n")
open('lean/Q7Witness.lean','w').write("\n".join(lines))
