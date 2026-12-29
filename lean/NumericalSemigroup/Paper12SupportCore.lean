import NumericalSemigroup.Paper28Saturation
import NumericalSemigroup.Paper10Profile120Witnesses
import NumericalSemigroup.Paper11LP

/-!
# Paper 12: support-`{1,2}` profiles and exact-minimum interfaces

Finite enumeration, CAD and LP inputs are represented by explicit semantic
propositions. This file contains the reusable structural and arithmetic
bridges; no finite certificate is asserted.
-/

open scoped BigOperators
open NumericalSemigroup
open NumericalSemigroup.Paper6Corrected

namespace NumericalSemigroup.Paper12.Support

/-- A support-`{1,2}` semigroup with the two displayed profile entries. -/
def Profile (S : NS) (q p₁ p₂ : ℕ) : Prop :=
  S.q = q ∧ S.p 1 = p₁ ∧ S.p 2 = p₂ ∧
    ∀ j, 3 ≤ j → j < q → S.p j = 0

/-- Values of `W₀` on a support profile, with a multiplicity bound. -/
def boundedW0Values (q n p₁ p₂ M : ℕ) : Set ℤ :=
  {w | ∃ S : NS, Profile S q p₁ p₂ ∧ S.Pleft.card = n ∧
    S.mult ≤ M ∧ w = S.W0}

/-- Values of `W₀` on a support profile, without a multiplicity bound. -/
def globalW0Values (q n p₁ p₂ : ℕ) : Set ℤ :=
  {w | ∃ S : NS, Profile S q p₁ p₂ ∧ S.Pleft.card = n ∧ w = S.W0}

/-- Exact minimum over the finite multiplicity box `m ≤ M`. -/
def BoundedMin (q n p₁ p₂ M : ℕ) (v : ℤ) : Prop :=
  IsLeast (boundedW0Values q n p₁ p₂ M) v

/-- Exact minimum over all multiplicities. -/
def GlobalMin (q n p₁ p₂ : ℕ) (v : ℤ) : Prop :=
  IsLeast (globalW0Values q n p₁ p₂) v

/-- The analytic/CAD/LP tail input above a finite multiplicity box. -/
def TailBound (q n p₁ p₂ M : ℕ) (v : ℤ) : Prop :=
  ∀ S : NS, Profile S q p₁ p₂ → S.Pleft.card = n →
    M < S.mult → v ≤ S.W0

/-- A lower bound over all multiplicities. -/
def LowerBound (q n p₁ p₂ : ℕ) (v : ℤ) : Prop :=
  ∀ S : NS, Profile S q p₁ p₂ → S.Pleft.card = n → v ≤ S.W0

/-- An exact realization of a support profile and its `W₀` value. -/
def Witness (q n p₁ p₂ : ℕ) (v : ℤ) : Prop :=
  ∃ S : NS, Profile S q p₁ p₂ ∧ S.Pleft.card = n ∧ S.W0 = v

/-- A bounded exact minimum and a tail bound give the global exact minimum. -/
theorem globalMin_of_boundedMin_tail {q n p₁ p₂ M : ℕ} {v : ℤ}
    (hbox : BoundedMin q n p₁ p₂ M v)
    (htail : TailBound q n p₁ p₂ M v) : GlobalMin q n p₁ p₂ v := by
  constructor
  · rcases hbox.1 with ⟨S, hprofile, hn, hm, rfl⟩
    exact ⟨S, hprofile, hn, rfl⟩
  · intro w hw
    rcases hw with ⟨S, hprofile, hn, rfl⟩
    by_cases hm : S.mult ≤ M
    · exact hbox.2 ⟨S, hprofile, hn, hm, rfl⟩
    · exact htail S hprofile hn (Nat.lt_of_not_ge hm)

/-- A global exact minimum packages the lower bound and an exact witness. -/
theorem globalMin_iff_lowerBound_and_witness {q n p₁ p₂ : ℕ} {v : ℤ} :
    GlobalMin q n p₁ p₂ v ↔
      LowerBound q n p₁ p₂ v ∧ Witness q n p₁ p₂ v := by
  constructor
  · intro h
    constructor
    · intro S hS hn
      exact h.2 ⟨S, hS, hn, rfl⟩
    · rcases h.1 with ⟨S, hS, hn, hw⟩
      exact ⟨S, hS, hn, hw.symm⟩
  · rintro ⟨hlower, S, hS, hn, hw⟩
    refine ⟨⟨S, hS, hn, hw.symm⟩, ?_⟩
    intro w hw'
    rcases hw' with ⟨T, hT, hnT, rfl⟩
    exact hlower T hT hnT

/-- Number of nonprimitive Apéry elements in level `j` (the paper's `η_j`). -/
noncomputable def eta (S : NS) (j : ℕ) : ℕ :=
  ((S.Xlevel j).filter (fun x => x ∉ S.primitives)).card

/-- For `2≤j<q`, the primitives and nonprimitives in `Xlevel j`
partition its cardinality, with the primitive part equal to `p_j`. -/
theorem p_add_eta_eq_alpha (S : NS) {j : ℕ} (hj2 : 2 ≤ j) (hjq : j < S.q) :
    S.p j + eta S j = S.alpha j := by
  classical
  have hfilter : S.Plevel j =
      (S.Xlevel j).filter (fun x => x ∈ S.primitives) := by
    ext x
    constructor
    · intro hx
      have hxd := (S.mem_Plevel).1 hx
      have hxP : x ∈ S.Pleft := (S.mem_Pleft).2 ⟨hxd.2.2,
        GeneralProfileBands.Plevel_lt_conductor_gen (by omega) hjq hx⟩
      have hxI : x ∈ S.Xlevel j ∩ S.Pleft := by
        rw [GeneralProfileBands.Xlevel_inter_Pleft_eq_gen hj2 hjq]
        exact hx
      exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hxI).1,
        ((S.mem_Pleft).1 hxP).1⟩
    · intro hx
      have hxd := Finset.mem_filter.mp hx
      have hxX := hxd.1
      have hxprim := hxd.2
      have hup := ((S.mem_Xlevel).1 hxX).2.2
      have hc := S.conductor_eq_q_mul_sub_rho
      have hmul : (j + 1) * S.mult ≤ S.q * S.mult :=
        Nat.mul_le_mul_right S.mult (by omega)
      have hrho := S.rho_lt_mult
      have hxlt : x < S.conductor := by omega
      have hxP : x ∈ S.Pleft := (S.mem_Pleft).2 ⟨hxprim, hxlt⟩
      have hxI : x ∈ S.Xlevel j ∩ S.Pleft := Finset.mem_inter.mpr ⟨hxX, hxP⟩
      rw [GeneralProfileBands.Xlevel_inter_Pleft_eq_gen hj2 hjq] at hxI
      exact hxI
  have hc := Finset.card_filter_add_card_filter_not
    (s := S.Xlevel j) (p := fun x => x ∈ S.primitives)
  rw [← hfilter] at hc
  have ha : S.alpha j = (S.Xlevel j).card := by
    unfold NS.alpha
    simp [hjq]
  rw [ha]
  exact hc

/-- At the top level, `alpha q` is precisely `eta q`. -/
theorem alpha_q_eq_eta (S : NS) : S.alpha S.q = eta S S.q := by
  unfold NS.alpha eta NS.XqMinusP
  simp

/-- The two cardinality identities in `lem:supportq4win`, proved from the
support profile rather than assumed as certificate data. -/
theorem q4_window_identities (S : NS) (hprofile : Profile S 4 3 1) :
    S.L.card = 12 + 2 * eta S 2 + eta S 3 ∧
    S.dq = 4 + eta S 2 + eta S 3 + eta S 4 := by
  have hq : S.q = 4 := hprofile.1
  have h0 : S.alpha 0 = 1 := N2Assembly.alpha_zero_NS S (by omega)
  have h1 : S.p 1 = S.alpha 1 + 1 :=
    GeneralProfileBands.p_one_eq_alpha_one_add_one S (by omega)
  have hp1 : S.p 1 = 3 := hprofile.2.1
  have ha1 : S.alpha 1 = 2 := by omega
  have h2 := p_add_eta_eq_alpha S (j := 2) (by omega) (by omega)
  have hp2 : S.p 2 = 1 := hprofile.2.2.1
  have ha2 : S.alpha 2 = 1 + eta S 2 := by omega
  have h3 := p_add_eta_eq_alpha S (j := 3) (by omega) (by omega)
  have hp3 : S.p 3 = 0 := hprofile.2.2.2 3 (by norm_num) (by omega)
  have ha3 : S.alpha 3 = eta S 3 := by omega
  have ha4 : S.alpha 4 = eta S 4 := by
    rw [← hq]
    exact alpha_q_eq_eta S
  have hL := N2Assembly.L_card_eq_sum_alpha S (by omega : 2 ≤ S.q)
  have hdq := N2Assembly.dq_eq_sum_alpha S (by omega : 2 ≤ S.q)
  rw [hq] at hL hdq
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hL hdq
  rw [h0, ha1, ha2, ha3] at hL
  rw [h0, ha1, ha2, ha3, ha4] at hdq
  constructor <;> norm_num at hL hdq ⊢ <;> omega

/-- The final arithmetic in `lem:supportq4win`. -/
theorem q4_window_arithmetic (S : NS)
    (hq : S.q = 4) (hn : S.Pleft.card = 4)
    (hL : S.L.card = 12 + 2 * eta S 2 + eta S 3)
    (hdq : S.dq = 4 + eta S 2 + eta S 3 + eta S 4)
    (heta : eta S 4 ≤ eta S 2 + 7) :
    (S.rho : ℤ) + 4 ≤ S.W0 ∧ (4 : ℤ) ≤ S.W0 := by
  have hid : S.W0 = (S.rho : ℤ) +
      32 + 4 * ((eta S 2 : ℤ) - (eta S 4 : ℤ)) := by
    unfold NS.W0
    rw [hq, hn, hL, hdq]
    push_cast
    ring
  have hetaZ : (eta S 4 : ℤ) ≤ (eta S 2 : ℤ) + 7 := by
    exact_mod_cast heta
  constructor
  · rw [hid]
    linarith
  · rw [hid]
    have hrho : 0 ≤ (S.rho : ℤ) := Int.natCast_nonneg S.rho
    linarith

/-- The sole remaining combinatorial input of `lem:supportq4win`: the
multiset case analysis giving `eta₄-eta₂ ≤ 7`. -/
def Q4WindowCombinatorialCertificate (S : NS) : Prop :=
  Profile S 4 3 1 → S.Pleft.card = 4 → 51 ≤ S.mult → S.rho ≤ 7 →
    eta S 4 ≤ eta S 2 + 7

/-- **Candidate `lem:supportq4win`.**  The level-count identities are proved
in `q4_window_identities`; only the displayed estimate is an input. -/
theorem lem_supportq4win (S : NS)
    (hcert : Q4WindowCombinatorialCertificate S)
    (hprofile : Profile S 4 3 1) (hn : S.Pleft.card = 4)
    (hm : 51 ≤ S.mult) (hrho : S.rho ≤ 7) :
    (S.rho : ℤ) + 4 ≤ S.W0 ∧ (4 : ℤ) ≤ S.W0 := by
  have heta := hcert hprofile hn hm hrho
  rcases q4_window_identities S hprofile with ⟨hL, hdq⟩
  exact q4_window_arithmetic S hprofile.1 hn hL hdq heta

/-! ## Profile calculations from an explicit partition of the left primitives -/

/-- If all left primitives lie in level one, then `Plevel 1` is the displayed
set and every later profile entry below the top vanishes. -/
theorem profile_of_Pleft_level_one {S : NS} {G : Finset ℕ}
    (hP : S.Pleft = G) (hG : ∀ x ∈ G, S.inLevel 1 x)
    (hq : 2 ≤ S.q) :
    S.Plevel 1 = G ∧ ∀ j, 2 ≤ j → j < S.q → S.Plevel j = ∅ := by
  have hbelow : ∀ {j x : ℕ}, 1 ≤ j → j < S.q → x ∈ S.Plevel j →
      x ∈ S.Pleft := by
    intro j x hj hjq hx
    exact (S.mem_Pleft).2 ⟨((S.mem_Plevel).1 hx).2.2,
      GeneralProfileBands.Plevel_lt_conductor_gen hj hjq hx⟩
  constructor
  · ext x
    constructor
    · intro hx
      have hxP := hbelow (by omega) (by omega) hx
      rwa [hP] at hxP
    · intro hx
      have hxP : x ∈ S.Pleft := by rw [hP]; exact hx
      exact (S.mem_Plevel).2 ⟨((S.mem_primitives).1 ((S.mem_Pleft).1 hxP).1).1,
        hG x hx, ((S.mem_Pleft).1 hxP).1⟩
  · intro j hj hjq
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hxP := hbelow (by omega) hjq hx
    rw [hP] at hxP
    have h₁ := hG x hxP
    have h₂ := ((S.mem_Plevel).1 hx).2.1
    have := Section5.inLevel_unique h₂ h₁
    omega

/-- Profile entries from a partition of all left primitives between levels
one and two. -/
theorem profile_of_Pleft_levels_one_two {S : NS} {G₁ G₂ : Finset ℕ}
    (hP : S.Pleft = G₁ ∪ G₂)
    (hG₁ : ∀ x ∈ G₁, S.inLevel 1 x)
    (hG₂ : ∀ x ∈ G₂, S.inLevel 2 x)
    (hq : 3 ≤ S.q) :
    S.Plevel 1 = G₁ ∧ S.Plevel 2 = G₂ ∧
      ∀ j, 3 ≤ j → j < S.q → S.Plevel j = ∅ := by
  have hbelow : ∀ {j x : ℕ}, 1 ≤ j → j < S.q → x ∈ S.Plevel j →
      x ∈ S.Pleft := by
    intro j x hj hjq hx
    exact (S.mem_Pleft).2 ⟨((S.mem_Plevel).1 hx).2.2,
      GeneralProfileBands.Plevel_lt_conductor_gen hj hjq hx⟩
  have hone : S.Plevel 1 = G₁ := by
    ext x
    constructor
    · intro hx
      have hxP := hbelow (by omega) (by omega) hx
      rw [hP] at hxP
      rcases Finset.mem_union.mp hxP with hx₁ | hx₂
      · exact hx₁
      · have h₁ := ((S.mem_Plevel).1 hx).2.1
        have h₂ := hG₂ x hx₂
        have := Section5.inLevel_unique h₁ h₂
        omega
    · intro hx
      have hxP : x ∈ S.Pleft := by rw [hP]; exact Finset.mem_union_left _ hx
      exact (S.mem_Plevel).2 ⟨((S.mem_primitives).1 ((S.mem_Pleft).1 hxP).1).1,
        hG₁ x hx, ((S.mem_Pleft).1 hxP).1⟩
  have htwo : S.Plevel 2 = G₂ := by
    ext x
    constructor
    · intro hx
      have hxP := hbelow (by omega) (by omega) hx
      rw [hP] at hxP
      rcases Finset.mem_union.mp hxP with hx₁ | hx₂
      · have h₁ := hG₁ x hx₁
        have h₂ := ((S.mem_Plevel).1 hx).2.1
        have := Section5.inLevel_unique h₂ h₁
        omega
      · exact hx₂
    · intro hx
      have hxP : x ∈ S.Pleft := by rw [hP]; exact Finset.mem_union_right _ hx
      exact (S.mem_Plevel).2 ⟨((S.mem_primitives).1 ((S.mem_Pleft).1 hxP).1).1,
        hG₂ x hx, ((S.mem_Pleft).1 hxP).1⟩
  refine ⟨hone, htwo, ?_⟩
  intro j hj hjq
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hxP := hbelow (by omega) hjq hx
  rw [hP] at hxP
  have hjlev := ((S.mem_Plevel).1 hx).2.1
  rcases Finset.mem_union.mp hxP with hx₁ | hx₂
  · have := Section5.inLevel_unique hjlev (hG₁ x hx₁)
    omega
  · have := Section5.inLevel_unique hjlev (hG₂ x hx₂)
    omega

/-- Convert an explicit left-primitive partition into `Profile` and the
left-primitive count. -/
theorem profile_of_Pleft_levels_one_two_card {S : NS} {G₁ G₂ : Finset ℕ}
    {q : ℕ} (hq : S.q = q)
    (hP : S.Pleft = G₁ ∪ G₂)
    (hG₁ : ∀ x ∈ G₁, S.inLevel 1 x)
    (hG₂ : ∀ x ∈ G₂, S.inLevel 2 x)
    (hq3 : 3 ≤ q) :
    Profile S q G₁.card G₂.card ∧ S.Pleft.card = (G₁ ∪ G₂).card := by
  have h := profile_of_Pleft_levels_one_two hP hG₁ hG₂ (by omega)
  refine ⟨⟨hq, ?_, ?_, ?_⟩, by rw [hP]⟩
  · unfold NS.p
    rw [h.1]
  · unfold NS.p
    rw [h.2.1]
  · intro j hj hjq
    unfold NS.p
    rw [h.2.2 j hj (by omega)]
    rfl

end NumericalSemigroup.Paper12.Support

#print axioms NumericalSemigroup.Paper12.Support.globalMin_of_boundedMin_tail
#print axioms NumericalSemigroup.Paper12.Support.globalMin_iff_lowerBound_and_witness
#print axioms NumericalSemigroup.Paper12.Support.lem_supportq4win
#print axioms NumericalSemigroup.Paper12.Support.profile_of_Pleft_levels_one_two_card
