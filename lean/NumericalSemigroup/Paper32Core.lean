import NumericalSemigroup.Paper28MatchingBound
import NumericalSemigroup.Paper28Foundation

/-!
# Paper 32 core definitions and identities

Canonical definitions for `papers/wilf-etame-matching.tex`:
`X = Ap(S,m) \ {0}`, `X ∩ D`, Eliahou's loopy graph `G(S)`, its integral
vertex matching number `vm`, the total depth `τ`, the margin and `special`.
-/

namespace NumericalSemigroup
namespace Paper32

open Paper28MatchingBound Paper28Section2
attribute [local instance] Classical.propDecidable

variable (S : NS)

/-- `X = Ap(S,m) \ {0}`. -/
noncomputable def Xap : Finset ℕ := Paper28MatchingBound.Xstar S

@[simp] lemma mem_Xap {x : ℕ} : x ∈ Xap S ↔ x ∈ S.apery ∧ x ≠ 0 := by
  rw [Xap, Paper28MatchingBound.mem_Xstar]

/-- `x ∈ D = S^* + S^*`: `x` is a sum of two positive elements of `S`. -/
def IsDecomposable (x : ℕ) : Prop :=
  ∃ y z : ℕ, y ∈ S ∧ z ∈ S ∧ 0 < y ∧ 0 < z ∧ x = y + z

/-- `X ∩ D`. -/
noncomputable def XcapD : Finset ℕ := by
  exact (Xap S).filter (fun x => IsDecomposable S x)

lemma mem_XcapD {x : ℕ} :
    x ∈ XcapD S ↔ x ∈ Xap S ∧ IsDecomposable S x := by
  unfold XcapD
  exact Finset.mem_filter

lemma XcapD_subset_X : XcapD S ⊆ Xap S := by
  intro x hx
  exact ((mem_XcapD S).mp hx).1

/-- A set of edges of the Eliahou graph is a matching when distinct edges have
disjoint endpoint sets (a loop covers one vertex). -/
def IsMatching (M : Finset (ℕ × ℕ)) : Prop :=
  M ⊆ Paper28MatchingBound.EdgeFinset S ∧
    ∀ e1 ∈ M, ∀ e2 ∈ M, e1 ≠ e2 →
      Disjoint (Paper28MatchingBound.endpts e1) (Paper28MatchingBound.endpts e2)

/-- Number of vertices covered by a matching (loops count one, true edges two). -/
noncomputable def covered (M : Finset (ℕ × ℕ)) : ℕ :=
  (M.biUnion Paper28MatchingBound.endpts).card

/-- `vm(G(S))`: maximum number of vertices covered by a matching. -/
noncomputable def vm : ℕ :=
  (Paper28MatchingBound.EdgeFinset S).powerset.sup
    (fun M => if IsMatching S M then covered M else 0)

/-- Total depth `τ(X) = ∑_{x∈X} δ(x)`. -/
noncomputable def tau : ℕ :=
  ∑ x ∈ Xap S, Paper28MatchingBound.depth S x

/-- The e-tame margin `e·vm - 2|X∩D|`, as an integer. -/
noncomputable def margin : ℤ :=
  (S.embeddingDim : ℤ) * (vm S : ℤ) - 2 * ((XcapD S).card : ℤ)

/-- `S` is special when `ρ = 0`. -/
def IsSpecial : Prop := S.rho = 0

lemma X_card : (Xap S).card = S.mult - 1 := by
  unfold Xap
  rw [show Paper28MatchingBound.Xstar S = S.apery.erase 0 from rfl,
    Finset.card_erase_of_mem ((S.mem_apery).mpr S.isApery_zero), S.apery_card]

lemma primitives_erase_mult_card :
    (S.primitives.erase S.mult).card = S.embeddingDim - 1 := by
  rw [Finset.card_erase_of_mem S.mult_mem_primitives]
  rfl

lemma primitives_erase_mult_subset_X : S.primitives.erase S.mult ⊆ Xap S := by
  intro x hx
  have hp := Finset.mem_erase.mp hx
  have hprim := (S.mem_primitives).mp hp.2
  have hm_le : S.mult ≤ x := S.mult_le hprim.1 hprim.2.1
  have hne : x ≠ S.mult := hp.1
  have hgt : S.mult < x := lt_of_le_of_ne hm_le (Ne.symm hne)
  refine (mem_Xap S).mpr ⟨?_, ?_⟩
  · refine (S.mem_apery).mpr ⟨hprim.1, Or.inr ?_⟩
    intro hsubmem
    have hpos : 0 < x - S.mult := Nat.sub_pos_of_lt hgt
    exact hprim.2.2 S.mult (x - S.mult) S.mult_mem hsubmem S.mult_pos hpos
      (Nat.add_sub_of_le hm_le).symm
  · exact Nat.pos_iff_ne_zero.mp hprim.2.1

lemma embeddingDim_le_mult : S.embeddingDim ≤ S.mult := by
  have hcardle := Finset.card_le_card (primitives_erase_mult_subset_X S)
  rw [primitives_erase_mult_card, X_card] at hcardle
  have hepos : 1 ≤ S.embeddingDim := by
    rw [show S.embeddingDim = S.primitives.card from rfl]
    exact Finset.card_pos.mpr ⟨S.mult, S.mult_mem_primitives⟩
  have hmpos : 1 ≤ S.mult := S.mult_pos
  have hcardle' : S.embeddingDim - 1 ≤ S.mult - 1 := hcardle
  omega

lemma XcapD_card : (XcapD S).card = S.mult - S.embeddingDim := by
  let P' := S.primitives.erase S.mult
  have hXsplit : Xap S = XcapD S ∪ P' := by
    ext x
    constructor
    · intro hx
      by_cases hdec : IsDecomposable S x
      · exact Finset.mem_union_left _ ((mem_XcapD S).mpr ⟨hx, hdec⟩)
      · have hxap : x ∈ S.apery := ((mem_Xap S).mp hx).1
        have hxne : x ≠ 0 := ((mem_Xap S).mp hx).2
        have hxS : x ∈ S := ((S.mem_apery).mp hxap).1
        have hxpos : 0 < x := Nat.pos_of_ne_zero hxne
        have hprim : S.IsPrimitive x := by
          refine ⟨hxS, hxpos, ?_⟩
          intro y z hy hz hyp hzp hxz
          exact hdec ⟨y, z, hy, hz, hyp, hzp, hxz⟩
        have hne_m : x ≠ S.mult := by
          intro hxm
          have hmem := (S.mem_apery).mp hxap
          rcases hmem.2 with hlt | hsub
          · rw [hxm] at hlt; exact lt_irrefl _ hlt
          · rw [hxm, Nat.sub_self] at hsub; exact hsub S.zero_mem
        have hp' : x ∈ P' := Finset.mem_erase.mpr ⟨hne_m, (S.mem_primitives).mpr hprim⟩
        exact Finset.mem_union_right _ hp'
    · intro hx
      rcases Finset.mem_union.mp hx with h | h
      · exact XcapD_subset_X S h
      · exact primitives_erase_mult_subset_X S h
  have hdisj : Disjoint (XcapD S) P' := by
    rw [Finset.disjoint_left]
    intro x hxd hxp
    have hdec := ((mem_XcapD S).mp hxd).2
    have hprim := (S.mem_primitives).mp (Finset.mem_erase.mp hxp).2
    rcases hdec with ⟨y, z, hy, hz, hyp, hzp, hxz⟩
    exact hprim.2.2 y z hy hz hyp hzp hxz
  have hcard := congrArg Finset.card hXsplit
  rw [Finset.card_union_of_disjoint hdisj, X_card S] at hcard
  have hPcard : P'.card = S.embeddingDim - 1 := primitives_erase_mult_card S
  rw [hPcard] at hcard
  have hepos : 1 ≤ S.embeddingDim := by
    rw [show S.embeddingDim = S.primitives.card from rfl]
    exact Finset.card_pos.mpr ⟨S.mult, S.mult_mem_primitives⟩
  omega

lemma mult_eq_embeddingDim_add_XcapD_card :
    S.mult = S.embeddingDim + (XcapD S).card := by
  have hd := XcapD_card S
  have he := embeddingDim_le_mult S
  omega

/-- Decomposable Apéry elements are exactly sums of two nonzero Apéry elements. -/
lemma mem_XcapD_iff_exists_X {x : ℕ} :
    x ∈ XcapD S ↔ x ∈ Xap S ∧
      ∃ y z : ℕ, y ∈ Xap S ∧ z ∈ Xap S ∧ x = y + z := by
  constructor
  · intro hx
    obtain ⟨hxX, hdec⟩ := (mem_XcapD S).mp hx
    obtain ⟨y0, z0, hy0, hz0, hy0pos, hz0pos, hxsum⟩ := hdec
    obtain ⟨a, k, haap, hyeq⟩ := exists_apery_decomp (S := S) hy0
    obtain ⟨b, l, hbap, hzeq⟩ := exists_apery_decomp (S := S) hz0
    have hxap : x ∈ S.apery := ((mem_Xap S).mp hxX).1
    have hxne : x ≠ 0 := ((mem_Xap S).mp hxX).2
    have hxS : x ∈ S := ((S.mem_apery).mp hxap).1
    have hxs : x = (a + b) + (k + l) * S.mult := by
      rw [hxsum, hyeq, hzeq]; ring
    have hkl0 : k + l = 0 := by
      by_contra hne
      have hposkl : 0 < k + l := Nat.pos_of_ne_zero hne
      have hsumS : a + b ∈ S := S.add_mem ((S.mem_apery).mp haap).1
        ((S.mem_apery).mp hbap).1
      have hxmS : x - S.mult ∈ S := by
        have hk : k + l = (k + l - 1) + 1 := (Nat.sub_add_cancel hposkl).symm
        have hxeq' : x = ((a + b) + (k + l - 1) * S.mult) + S.mult := by
          have hk' : k + l = (k + l - 1) + 1 := hk
          calc x = (a + b) + (k + l) * S.mult := hxs
            _ = (a + b) + (((k + l - 1) + 1) * S.mult) := by
                  exact congrArg (fun c => (a + b) + c * S.mult) hk'
            _ = (a + b) + ((k + l - 1) * S.mult + S.mult) := by
                  rw [Nat.add_mul, Nat.one_mul]
            _ = ((a + b) + (k + l - 1) * S.mult) + S.mult := by
                  simp [Nat.add_assoc]
        have hsub : x - S.mult = (a + b) + (k + l - 1) * S.mult := by
          rw [hxeq', Nat.add_sub_cancel]
        rw [hsub]
        exact S.add_mem hsumS (S.mul_mult_mem (k + l - 1))
      have hxge : S.mult ≤ x := by
        have := S.mult_le hxS (Nat.pos_of_ne_zero hxne)
        exact this
      have hnotlt : ¬ x < S.mult := Nat.not_lt.mpr hxge
      rcases ((S.mem_apery).mp hxap).2 with hlt | hnot
      · exact hnotlt hlt
      · exact hnot hxmS
    have hk0 : k = 0 := by omega
    have hl0 : l = 0 := by omega
    have hxeq : x = a + b := by rw [hxs, hk0, hl0]; ring
    have ha0 : a ≠ 0 := by
      intro h0
      have : y0 = 0 := by rw [hyeq, h0, hk0]; ring
      omega
    have hb0 : b ≠ 0 := by
      intro h0
      have : z0 = 0 := by rw [hzeq, h0, hl0]; ring
      omega
    have haX : a ∈ Xap S := (mem_Xap S).mpr ⟨haap, ha0⟩
    have hbX : b ∈ Xap S := (mem_Xap S).mpr ⟨hbap, hb0⟩
    exact ⟨hxX, a, b, haX, hbX, hxeq⟩
  · rintro ⟨hxX, y, z, hyX, hzX, hxeq⟩
    have hyS : y ∈ S := ((S.mem_apery).mp ((mem_Xap S).mp hyX).1).1
    have hzS : z ∈ S := ((S.mem_apery).mp ((mem_Xap S).mp hzX).1).1
    have hypos : 0 < y := Nat.pos_of_ne_zero ((mem_Xap S).mp hyX).2
    have hzpos : 0 < z := Nat.pos_of_ne_zero ((mem_Xap S).mp hzX).2
    exact (mem_XcapD S).mpr ⟨hxX, ⟨y, z, hyS, hzS, hypos, hzpos, hxeq⟩⟩

lemma L_card_eq_q_add_tau : S.L.card = S.q + tau S := by
  have h := Paper28Section2.card_L_eq_sum_apery_weights S
  have h0 : (0 : ℕ) ∈ S.apery := (S.mem_apery).mpr S.isApery_zero
  have h0lev : Paper28Section2.levelOf S 0 = 0 := by
    unfold Paper28Section2.levelOf
    rw [zero_add]
    exact Nat.div_eq_of_lt S.rho_lt_mult
  rw [h, ← Finset.add_sum_erase S.apery
    (fun a => S.q - Paper28Section2.levelOf S a) h0]
  rw [h0lev, Nat.sub_zero]
  rfl

lemma W_eq_tau_identity :
    S.W = (S.embeddingDim : ℤ) * (tau S : ℤ) -
      (S.q : ℤ) * ((XcapD S).card : ℤ) + (S.rho : ℤ) := by
  have hL := L_card_eq_q_add_tau S
  have hm := mult_eq_embeddingDim_add_XcapD_card S
  have hLz : (S.L.card : ℤ) = (S.q : ℤ) + (tau S : ℤ) := by
    exact_mod_cast hL
  have hmz : (S.mult : ℤ) = (S.embeddingDim : ℤ) + ((XcapD S).card : ℤ) := by
    exact_mod_cast hm
  have hcz : (S.conductor : ℤ) + (S.rho : ℤ) = (S.q : ℤ) * (S.mult : ℤ) := by
    exact_mod_cast S.conductor_add_rho
  unfold NumericalSemigroup.NS.W
  rw [hLz]
  have hc' : (S.conductor : ℤ) = (S.q : ℤ) * (S.mult : ℤ) - (S.rho : ℤ) := by omega
  rw [hc', hmz]
  ring

lemma W_eq_tau_of_special (h : S.rho = 0) :
    S.W = (S.embeddingDim : ℤ) * (tau S : ℤ) -
      (S.q : ℤ) * ((XcapD S).card : ℤ) := by
  rw [W_eq_tau_identity S, h]
  simp


end Paper32
end NumericalSemigroup
