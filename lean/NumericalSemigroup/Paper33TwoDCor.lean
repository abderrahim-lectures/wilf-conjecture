import NumericalSemigroup.Paper33TwoDStrong
import NumericalSemigroup.Paper32Divset

/-!
# Corollary `cor:ritm2d` of Paper 33

Every two-variable downset `X` with `|X₁| = 2` satisfies RIT_m at every
modulus `M ≥ |X|`. At `M = |X|` this is Paper 32's `cor_rit_n2`; for
`M > |X|` it follows from `thm:2dmatching` without any injection hypothesis.
-/

set_option linter.all false

namespace NumericalSemigroup.Paper33

open scoped BigOperators

noncomputable section

/-- The degree-one monomials of a 2D downset. -/
def X1 (X : Finset P2) : Finset P2 :=
  X.filter (fun p => p.1 + p.2 = 1)

/-- The monomials of degree at least two. -/
def D2 (X : Finset P2) : Finset P2 :=
  X.filter (fun p => 2 ≤ p.1 + p.2)

lemma mem_X1 {X : Finset P2} {p : P2} : p ∈ X1 X ↔ p ∈ X ∧ p.1 + p.2 = 1 := by
  simp [X1]

lemma mem_D2 {X : Finset P2} {p : P2} : p ∈ D2 X ↔ p ∈ X ∧ 2 ≤ p.1 + p.2 := by
  simp [D2]

lemma card_partition2 (X : Finset P2) (hX : IsDown2 X) :
    (D2 X).card + (X1 X).card + 1 = X.card := by
  classical
  let A : Finset P2 := X.filter (fun p => 2 ≤ p.1 + p.2)
  let B : Finset P2 := X.filter (fun p => p.1 + p.2 = 1)
  let C : Finset P2 := X.filter (fun p => p.1 + p.2 = 0)
  have hC : C = {z2} := by
    ext p
    rw [Finset.mem_singleton]
    constructor
    · intro hp
      obtain ⟨hpX, hdeg⟩ := Finset.mem_filter.mp hp
      have h1 : p.1 = 0 := by omega
      have h2 : p.2 = 0 := by omega
      exact eq_z2_of_coords h1 h2
    · intro hp
      rw [hp]
      refine Finset.mem_filter.mpr ⟨hX.1, ?_⟩
      simp [z2]
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    obtain ⟨_, hA⟩ := Finset.mem_filter.mp hpA
    obtain ⟨_, hB⟩ := Finset.mem_filter.mp hpB
    omega
  have hABC : Disjoint (A ∪ B) C := by
    rw [Finset.disjoint_left]
    intro p hpAB hpC
    obtain ⟨_, hCdeg⟩ := Finset.mem_filter.mp hpC
    rcases Finset.mem_union.mp hpAB with hA | hB
    · obtain ⟨_, hA⟩ := Finset.mem_filter.mp hA; omega
    · obtain ⟨_, hB⟩ := Finset.mem_filter.mp hB; omega
  have hcover : A ∪ B ∪ C = X := by
    apply Finset.Subset.antisymm
    · intro p hp
      rcases Finset.mem_union.mp hp with hpAB | hpC
      · rcases Finset.mem_union.mp hpAB with hA | hB
        · exact (Finset.mem_filter.mp hA).1
        · exact (Finset.mem_filter.mp hB).1
      · exact (Finset.mem_filter.mp hpC).1
    · intro p hp
      have hdeg : 2 ≤ p.1 + p.2 ∨ p.1 + p.2 = 1 ∨ p.1 + p.2 = 0 := by omega
      rcases hdeg with h2 | h1 | h0
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h2⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h1⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h0⟩)
  have hcard1 : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hAB
  have hcard2 : (A ∪ B ∪ C).card = (A ∪ B).card + C.card :=
    Finset.card_union_of_disjoint hABC
  have hXcard : X.card = A.card + B.card + 1 := by
    calc X.card = (A ∪ B ∪ C).card := by rw [hcover]
      _ = (A ∪ B).card + C.card := hcard2
      _ = A.card + B.card + 1 := by rw [hcard1, hC, Finset.card_singleton]
  have hA : (D2 X).card = A.card := rfl
  have hB : (X1 X).card = B.card := rfl
  rw [hA, hB, hXcard]

/-- `X₁` is contained in `{(1,0),(0,1)}`. -/
lemma X1_subset (X : Finset P2) :
    X1 X ⊆ ({((1, 0) : P2), ((0, 1) : P2)} : Finset P2) := by
  intro p hp
  rw [mem_X1] at hp
  have hsum := hp.2
  have hcases : p = (1, 0) ∨ p = (0, 1) := by
    have h1 : p.1 = 0 ∨ p.1 = 1 := by omega
    rcases h1 with h1 | h1
    · right
      exact Prod.ext h1 (by omega)
    · left
      exact Prod.ext h1 (by omega)
  rcases hcases with rfl | rfl <;> simp

lemma X1_card_two_gives_both (X : Finset P2) (hx1 : (X1 X).card = 2) :
    ((1, 0) : P2) ∈ X ∧ ((0, 1) : P2) ∈ X := by
  have htargetcard : (({((1, 0) : P2), ((0, 1) : P2)} : Finset P2)).card = 2 := by
    rw [Finset.card_insert_of_notMem]
    · simp
    · simp
  have hsub := X1_subset X
  have hcardle : (({((1, 0) : P2), ((0, 1) : P2)} : Finset P2)).card ≤ (X1 X).card := by
    rw [hx1, htargetcard]
  have heq := Finset.eq_of_subset_of_card_le hsub hcardle
  have h10 : ((1, 0) : P2) ∈ X1 X := by
    rw [heq]; simp
  have h01 : ((0, 1) : P2) ∈ X1 X := by
    rw [heq]; simp
  exact ⟨(mem_X1.mp h10).1, (mem_X1.mp h01).1⟩

lemma D2_card_eq_card_sub_three (X : Finset P2) (hX : IsDown2 X)
    (hx1 : (X1 X).card = 2) : (D2 X).card = X.card - 3 := by
  have hpart := card_partition2 X hX
  omega

/-! ## Comparing `Paper32.vm2` with `vmG` -/

/-- A single Paper-32 edge gives a loopy matching on the same endpoints. -/
lemma match_of_paper_edge (X : Finset P2) {e : P2 × P2}
    (he : Paper32.IsEdge2 X e) :
    ∃ L : LoopyMatch X, L.IsG ∧ L.S = Paper32.endpts2 e := by
  classical
  rcases he with ⟨he1, he2, hne1, hne2, hsum⟩
  by_cases hloop : e.1 = e.2
  · -- A loop.
    have hsumloop : e.1 + e.1 ∈ X := by
      rw [← hloop] at hsum
      exact hsum
    let M : LoopyMatch X := {
      S := {e.1}
      partner := fun _ => e.1
      hS := by
        intro u hu
        rw [Finset.mem_singleton] at hu
        rw [hu]
        exact he1
      hpartner := by
        intro u hu
        exact Finset.mem_singleton.mpr rfl
      hinvol := by
        intro u hu
        rw [Finset.mem_singleton] at hu
        exact hu.symm
      hsum := by
        intro u hu
        rw [Finset.mem_singleton] at hu
        rw [hu]
        exact hsumloop }
    have hS : M.S = Paper32.endpts2 e := by
      change ({e.1} : Finset P2) = Paper32.endpts2 e
      simp [Paper32.endpts2, hloop]
    refine ⟨M, ?_, hS⟩
    intro u hu
    change u ∈ ({e.1} : Finset P2) at hu
    rw [Finset.mem_singleton] at hu
    rw [hu]
    exact hne1
  · -- A true edge.
    have hne : e.1 ≠ e.2 := hloop
    let partner : P2 → P2 := fun u =>
      if u = e.1 then e.2 else if u = e.2 then e.1 else z2
    let M : LoopyMatch X := {
      S := {e.1, e.2}
      partner := partner
      hS := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact he1
        · exact he2
      hpartner := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
        rcases hu with rfl | rfl
        · right; simp [partner, hne]
        · left; simp [partner, hne.symm]
      hinvol := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · simp [partner, hne, hne.symm]
        · simp [partner, hne, hne.symm]
      hsum := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · have hp : partner e.1 = e.2 := by simp [partner, hne]
          rw [hp]
          exact hsum
        · have hp : partner e.2 = e.1 := by simp [partner, hne.symm]
          rw [hp]
          have hcomm : e.2 + e.1 = e.1 + e.2 := by
            ext <;> simp [add_comm]
          rw [hcomm]
          exact hsum }
    have hS : M.S = Paper32.endpts2 e := rfl
    refine ⟨M, ?_, hS⟩
    intro u hu
    change u ∈ ({e.1, e.2} : Finset P2) at hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact hne1
    · exact hne2

/-- Every Paper-32 matching gives a loopy matching on the same covered set. -/
lemma matching2_to_loopMatch (X : Finset P2) :
    ∀ M : Finset (P2 × P2), Paper32.IsMatching2 X M →
      ∃ L : LoopyMatch X, L.IsG ∧ L.S = M.biUnion Paper32.endpts2 := by
  classical
  intro M
  induction M using Finset.induction_on with
  | empty =>
      intro hM
      refine ⟨emptyMatch X, emptyMatch_isG X, ?_⟩
      simp [emptyMatch]
  | insert e s he ih =>
      intro hM
      have he_edge : Paper32.IsEdge2 X e := hM.1 e (Finset.mem_insert_self e s)
      have hMs : Paper32.IsMatching2 X s := by
        constructor
        · intro f hf
          exact hM.1 f (Finset.mem_insert_of_mem hf)
        · intro f hf g hg hfg
          exact hM.2 f (Finset.mem_insert_of_mem hf) g (Finset.mem_insert_of_mem hg) hfg
      obtain ⟨Le, hLeG, hLeS⟩ := match_of_paper_edge X he_edge
      obtain ⟨L, hLG, hLS⟩ := ih hMs
      have hdisj_bi : Disjoint L.S (Paper32.endpts2 e) := by
        rw [hLS, Finset.disjoint_left]
        intro x hx hxe
        rw [Finset.mem_biUnion] at hx
        rcases hx with ⟨f, hf, hxf⟩
        have hef : e ≠ f := by
          intro h; apply he; rw [h]; exact hf
        have hd := hM.2 e (Finset.mem_insert_self e s) f
          (Finset.mem_insert_of_mem hf) hef
        exact (Finset.disjoint_left.mp hd) hxe hxf
      have hdisj : Disjoint L.S Le.S := by
        rw [hLeS]
        exact hdisj_bi
      let L' := L.union Le hdisj
      have hL'G : L'.IsG := LoopyMatch.union_isG hdisj hLG hLeG
      have hS' : L'.S = (insert e s).biUnion Paper32.endpts2 := by
        change L.S ∪ Le.S = (insert e s).biUnion Paper32.endpts2
        rw [hLS, hLeS, Finset.biUnion_insert, Finset.union_comm]
      exact ⟨L', hL'G, hS'⟩

/-- Paper 32's `vm2` is bounded by our `vmG`. -/
lemma paper32_vm2_le_vmG (X : Finset P2) : Paper32.vm2 X ≤ vmG X := by
  classical
  unfold Paper32.vm2
  rw [Finset.sup_le_iff]
  intro M hMpow
  rw [Finset.mem_powerset] at hMpow
  by_cases hM : Paper32.IsMatching2 X M
  · rw [if_pos hM]
    obtain ⟨L, hLG, hLS⟩ := matching2_to_loopMatch X M hM
    have hle := le_vmG (M := L) hLG
    have hcov : Paper32.covered2 M = L.S.card := by
      unfold Paper32.covered2
      rw [hLS]
    rw [hcov]
    exact hle
  · rw [if_neg hM]
    exact Nat.zero_le _


section RitmTwoD

lemma two_vm_ge_card_sub_three {m v : ℕ} (hm : 3 ≤ m)
    (hv : v ≥ m / 2 - 1) : 2 * v ≥ m - 3 := by
  have hdm := Nat.div_add_mod m 2
  have hmod := Nat.mod_lt m (by norm_num : 0 < 2)
  omega

/-- Paper 33, Corollary `cor:ritm2d`: every two-variable downset with
`|X₁| = 2` satisfies RIT_m at every modulus `M ≥ |X|`. -/
theorem cor_ritm2d (X : Finset P2) (hX : IsDown2 X) (hx1 : (X1 X).card = 2)
    (M : ℕ) (hM : X.card ≤ M) (a b : ℤ)
    (hinj : Set.InjOn (Paper32.residueMap M a b) (X : Set P2)) :
    ((X1 X).card + 1 + (M - X.card)) * vmG X ≥ 2 * (D2 X).card := by
  classical
  have hboth := X1_card_two_gives_both X hx1
  have hDcard := D2_card_eq_card_sub_three X hX hx1
  have hpart := card_partition2 X hX
  have hcard3 : 3 ≤ X.card := by omega
  rcases Nat.eq_or_lt_of_le hM with hMeq | hlt
  · -- At `M = |X|`, use Paper 32, Corollary `cor_rit_n2`.
    subst M
    have hXp : Paper32.DivClosed2 X := isDown2_iff_paper32.mp hX
    have h32 := Paper32.cor_rit_n2 X hXp X.card rfl a b hinj
    have hvm := paper32_vm2_le_vmG X
    have hD32 : (Paper32.D2 X).card = (D2 X).card := rfl
    have hgoal : 3 * vmG X ≥ 2 * (D2 X).card := by
      have h1 : 3 * Paper32.vm2 X ≤ 3 * vmG X :=
        Nat.mul_le_mul_left 3 hvm
      omega
    rw [Nat.sub_self, add_zero, hx1]
    simpa using hgoal
  · -- At `M > |X|`, use `thm:2dmatching`; no injection hypothesis is needed.
    have hs1 : 1 ≤ M - X.card := by omega
    have hvm := thm_2dmatching X hX (isDown2_nonempty hX)
    have h2vm : 2 * vmG X ≥ X.card - 3 := two_vm_ge_card_sub_three hcard3 hvm
    have h4vm : 4 * vmG X ≥ 2 * (D2 X).card := by
      rw [hDcard]
      omega
    have hcoeff1 : 4 ≤ 3 + (M - X.card) := by omega
    have hcoeff2 : 3 + (M - X.card) ≤ (X1 X).card + 1 + (M - X.card) := by
      rw [hx1]
    have hmul1 : 4 * vmG X ≤ (3 + (M - X.card)) * vmG X :=
      Nat.mul_le_mul_right (vmG X) hcoeff1
    have hmul2 : (3 + (M - X.card)) * vmG X ≤
        ((X1 X).card + 1 + (M - X.card)) * vmG X :=
      Nat.mul_le_mul_right (vmG X) hcoeff2
    exact le_trans h4vm (le_trans hmul1 hmul2)

/-- Specialized form with `|X₁| = 2` substituted in the coefficient. -/
theorem cor_ritm2d_three (X : Finset P2) (hX : IsDown2 X) (hx1 : (X1 X).card = 2)
    (M : ℕ) (hM : X.card ≤ M) (a b : ℤ)
    (hinj : Set.InjOn (Paper32.residueMap M a b) (X : Set P2)) :
    (3 + (M - X.card)) * vmG X ≥ 2 * (D2 X).card := by
  have h := cor_ritm2d X hX hx1 M hM a b hinj
  rwa [hx1] at h

end RitmTwoD

end

end NumericalSemigroup.Paper33
