import NumericalSemigroup.M4TreeBridge
import NumericalSemigroup.Q7SmallCert
import NumericalSemigroup.M3DirectProof

/-!
# Semantic `Q7SmallCoverage` from the kernel-verified checker

Uses the checker's `certificate_coverage` together with the cell alignment
`mem_cells_iff_exists_core`, the LP bridge `checkLP_directOK`, and the
support-tree bridge `checkTree_supportTreeOK` to obtain semantic coverage
for all `n ∈ {3,4,5}` profiles and all 24 cells.
-/

open scoped BigOperators
open NumericalSemigroup

namespace GeneralProfilesD7
namespace Q7Small

noncomputable section
open GeneralProfilesQ7Small

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-- Inversion of semantic `profilesOf n` membership. -/
lemma mem_profilesOf_inv {n : Nat} {p : List Nat}
    (hp : p ∈ GeneralProfilesD7.Q7Small.profilesOf n) :
    ∃ a b c d e : Nat, p = [a,b,c,d,e] ∧ 1 ≤ a ∧ a + b + c + d + e = n := by
  unfold GeneralProfilesD7.Q7Small.profilesOf at hp
  simp only [List.mem_flatMap, List.mem_filterMap, List.mem_range] at hp
  rcases hp with ⟨a, ha, b, hb, c, hc, d, hd, e, he, hpe⟩
  by_cases hcond : 1 ≤ a ∧ a + b + c + d + e = n
  · rw [ite_eq_left hcond] at hpe
    exact ⟨a, b, c, d, e, (Option.some.inj hpe).symm, hcond.1, hcond.2⟩
  · rw [ite_eq_right hcond] at hpe
    cases hpe

theorem q7_small_coverage_proved : GeneralProfilesD7.Q7Small.Q7SmallCoverage := by
  classical
  intro n hn p hp c hc
  rcases mem_profilesOf_inv hp with ⟨a, b, c1, d, e, hpEq, ha, hsum⟩
  subst hpEq
  have hsum345 : a + b + c1 + d + e = 3 ∨ a + b + c1 + d + e = 4 ∨
      a + b + c1 + d + e = 5 := by omega
  have h1 : a - 1 ≤ 5 := by omega
  have h2 : b ≤ 5 := by omega
  have h3 : c1 ≤ 5 := by omega
  have h4 : d ≤ 5 := by omega
  have h5 : e ≤ 5 := by omega
  have hn3 : 3 ≤ a + b + c1 + d + e := by omega
  have hn5 : a + b + c1 + d + e ≤ 5 := by omega
  -- semantic cell as a checker core cell
  rcases (mem_cells_iff_exists_core c).mp hc with ⟨i, hi24, hci⟩
  rw [← hci]
  change CaseCertified [a, b, c1, d, e]
    (toModelCell (GeneralProfilesQ7Small.cellAt i))
  -- covered checker entry
  rcases GeneralProfilesQ7Small.certificate_coverage ha hsum345 i hi24 with
    ⟨entry, hlook, hpE, hcellE, hrawE, hvalid, hcheck⟩
  rcases entry with ⟨ep, eraw, ecell, ecert⟩
  simp only at hpE hcellE hrawE
  subst hpE
  subst hrawE
  rw [hcellE] at hcheck
  simp only [GeneralProfilesQ7Small.checkEntry] at hcheck
  cases ecert with
  | lp L typeW rsumW hW =>
      simp only [GeneralProfilesQ7Small.checkCert] at hcheck
      exact Or.inl (checkLP_directOK a b c1 d e ha h1 h2 h3 h4 h5 hn3 hn5
        i hi24 L typeW rsumW hW hcheck)
  | tree root =>
      simp only [GeneralProfilesQ7Small.checkCert] at hcheck
      set M : Nat := GeneralProfilesQ7Small.sumBr (nOf5 a b c1 d e) +
        nOf5 a b c1 d e + 9
      have hM : M = Mbig (nOf [a, b, c1, d, e]) :=
        (Mbig_cons5_eq a b c1 d e (by omega) hn5).symm
      exact Or.inr (checkTree_supportTreeOK a b c1 d e ha h1 h2 h3 h4 h5
        hn3 hn5 i hi24 M hM root hcheck)

end

end Q7Small
end GeneralProfilesD7
