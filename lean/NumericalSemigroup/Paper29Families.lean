import NumericalSemigroup.Basic
import NumericalSemigroup.Paper29Core

/-!
# Paper 29: the affine family `S_{e,k}` and the ordinary family `O_m`

This file formalizes the family section of `papers/wilf-positioned-semigroups.tex`:
the numerical semigroups
`S_{e,k} = {0,e,2e,...,(k-1)e} ∪ [ke,∞)` (`e ≥ 2`, `k ≥ 1`) and the ordinary
semigroup `O_m = {0} ∪ [m,∞) = S_{m,1}`, their invariants (`m=e`, `F=ke-1`,
`c=ke`, `ℓ=k`, `d=(e-2)k`, `W=0`, `q=k`, `ρ=0`, `P={e,ke+1,...,ke+e-1}`,
`n=1` for `k ≥ 2`), `thm:no-affine-bound`, and `prop:affine-families`.
-/

open scoped BigOperators

namespace NumericalSemigroup
namespace NS

/-! ## The affine family `S_{e,k}` -/

/-- Carrier of `S_{e,k} = {0,e,2e,...,(k-1)e} ∪ [ke,∞)`. -/
def familyCarrier (e k : ℕ) : Set ℕ :=
  {n : ℕ | (∃ j : ℕ, j < k ∧ n = j * e) ∨ k * e ≤ n}

lemma mem_familyCarrier {e k n : ℕ} :
    n ∈ familyCarrier e k ↔ (∃ j : ℕ, j < k ∧ n = j * e) ∨ k * e ≤ n := Iff.rfl

/-- The numerical semigroup `S_{e,k}` for `e ≥ 2`, `k ≥ 1`. -/
def familyNS (e k : ℕ) (he : 2 ≤ e) (hk : 1 ≤ k) : NS where
  carrier := familyCarrier e k
  zero_mem := by
    rw [mem_familyCarrier]
    exact Or.inl ⟨0, by omega, by simp⟩
  add_mem := by
    intro a b ha hb
    rw [mem_familyCarrier] at ha hb ⊢
    rcases ha with ⟨ja, hja, rfl⟩ | ha
    · rcases hb with ⟨jb, hjb, rfl⟩ | hb
      · by_cases h : ja + jb < k
        · refine Or.inl ⟨ja + jb, h, ?_⟩
          rw [Nat.add_mul]
        · refine Or.inr ?_
          have hle : k ≤ ja + jb := Nat.le_of_not_gt h
          have hmul := Nat.mul_le_mul_right e hle
          rw [← Nat.add_mul]
          exact hmul
      · refine Or.inr ?_
        omega
    · rcases hb with ⟨jb, hjb, rfl⟩ | hb
      · refine Or.inr ?_
        omega
      · refine Or.inr ?_
        omega
  finite_compl := by
    apply Set.Finite.subset (s := Set.Iio (k * e)) (Set.finite_Iio (k * e))
    intro n hn
    rw [Set.mem_Iio]
    by_contra hge
    exact hn (Or.inr (Nat.le_of_not_gt hge))
  exists_gap := by
    refine ⟨1, ?_⟩
    change 1 ∉ familyCarrier e k
    rw [mem_familyCarrier]
    rintro (⟨j, hj, hje⟩ | hge)
    · rcases Nat.eq_zero_or_pos j with hj0 | hjpos
      · subst hj0
        simp at hje
      · have hj1 : 1 ≤ j := Nat.succ_le_of_lt hjpos
        have he1 : e ≤ j * e := by
          have := Nat.mul_le_mul_right e hj1
          simpa using this
        omega
    · have h2 : 2 ≤ k * e := by
        have := Nat.mul_le_mul hk he
        simpa using this
      omega

lemma mem_familyNS (e k : ℕ) (he : 2 ≤ e) (hk : 1 ≤ k) {n : ℕ} :
    n ∈ familyNS e k he hk ↔ (∃ j : ℕ, j < k ∧ n = j * e) ∨ k * e ≤ n :=
  Iff.rfl

/-- Multiplicity of `S_{e,k}` is `e`. -/
lemma familyNS_mult (e k : ℕ) (he : 2 ≤ e) (hk : 1 ≤ k) :
    (familyNS e k he hk).mult = e := by
  set S := familyNS e k he hk
  apply le_antisymm
  · apply S.mult_le
    · rw [mem_familyNS]
      by_cases hk1 : k = 1
      · subst hk1
        exact Or.inr (by simp)
      · exact Or.inl ⟨1, by omega, by simp⟩
    · omega
  · have hpos : 0 < S.mult := S.mult_pos
    have hmem : S.mult ∈ S := S.mult_mem
    rw [mem_familyNS] at hmem
    rcases hmem with ⟨j, hj, hje⟩ | hge
    · rcases Nat.eq_zero_or_pos j with hj0 | hjpos
      · subst hj0
        simp at hje
        omega
      · have hj1 : 1 ≤ j := Nat.succ_le_of_lt hjpos
        have : e ≤ j * e := by
          have h' := Nat.mul_le_mul_right e hj1
          simpa using h'
        omega
    · have : e ≤ k * e := by
        have h' := Nat.mul_le_mul_right e hk
        simpa using h'
      omega

/-- Frobenius number of `S_{e,k}` is `ke - 1`. -/
lemma familyNS_frob (e k : ℕ) (he : 2 ≤ e) (hk : 1 ≤ k) :
    (familyNS e k he hk).frob = k * e - 1 := by
  set S := familyNS e k he hk
  have hgap : k * e - 1 ∉ S := by
    rw [mem_familyNS]
    have h2 : 2 ≤ k * e := by
      have := Nat.mul_le_mul hk he
      simpa using this
    rintro (⟨j, hj, hje⟩ | hge)
    · have hjk : j + 1 ≤ k := Nat.succ_le_of_lt hj
      have hmul := Nat.mul_le_mul_right e hjk
      rw [Nat.succ_mul] at hmul
      omega
    · omega
  have hle1 : k * e - 1 ≤ S.frob := S.le_frob hgap
  have hle2 : S.frob ≤ k * e - 1 := by
    have hfnot : S.frob ∉ S := S.frob_not_mem
    rw [mem_familyNS] at hfnot
    have hlt : S.frob < k * e := by
      by_contra hge
      exact hfnot (Or.inr (Nat.le_of_not_gt hge))
    omega
  exact le_antisymm hle2 hle1

/-- Conductor of `S_{e,k}` is `ke`. -/
lemma familyNS_conductor (e k : ℕ) (he : 2 ≤ e) (hk : 1 ≤ k) :
    (familyNS e k he hk).conductor = k * e := by
  unfold conductor
  rw [familyNS_frob]
  have h : 2 ≤ k * e := by
    have := Nat.mul_le_mul hk he
    simpa using this
  omega

/-- Left part of `S_{e,k}` is `{0,e,2e,...,(k-1)e}`. -/
lemma familyNS_L (e k : ℕ) (he : 2 ≤ e) (hk : 1 ≤ k) :
    (familyNS e k he hk).L = (Finset.range k).image (fun j => j * e) := by
  set S := familyNS e k he hk
  ext n
  rw [mem_L, familyNS_conductor]
  constructor
  · rintro ⟨hn, hlt⟩
    rw [mem_familyNS] at hn
    rcases hn with ⟨j, hj, rfl⟩ | hge
    · exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
    · omega
  · intro hn
    rw [Finset.mem_image] at hn
    obtain ⟨j, hj, rfl⟩ := hn
    rw [Finset.mem_range] at hj
    refine ⟨?_, ?_⟩
    · rw [mem_familyNS]
      exact Or.inl ⟨j, hj, rfl⟩
    · have hjk : j + 1 ≤ k := Nat.succ_le_of_lt hj
      have hmul := Nat.mul_le_mul_right e hjk
      rw [Nat.succ_mul] at hmul
      omega

/-- `ℓ(S_{e,k}) = k`. -/
lemma familyNS_ell (e k : ℕ) (he : 2 ≤ e) (hk : 1 ≤ k) :
    (familyNS e k he hk).ell = k := by
  unfold ell
  rw [familyNS_L]
  rw [Finset.card_image_of_injective]
  · exact Finset.card_range k
  · intro a b hab
    exact Nat.mul_right_cancel (by omega : 0 < e) hab

/-- Defect `d(S_{e,k}) = (e-2)k`. -/
lemma familyNS_d (e k : ℕ) (he : 2 ≤ e) (hk : 1 ≤ k) :
    (familyNS e k he hk).d = (e - 2) * k := by
  set S := familyNS e k he hk
  rw [d_eq_conductor_sub_two_ell, familyNS_conductor, familyNS_ell]
  rw [Nat.sub_mul]
  rw [Nat.mul_comm k e]

/-- `q(S_{e,k}) = k`. -/
lemma familyNS_q (e k : ℕ) (he : 2 ≤ e) (hk : 1 ≤ k) :
    (familyNS e k he hk).q = k := by
  set S := familyNS e k he hk
  unfold q
  rw [familyNS_conductor, familyNS_mult]
  have h1 : k * e ≤ k * e + e - 1 := by omega
  have h2 : k * e + e - 1 < (k + 1) * e := by
    rw [Nat.succ_mul]
    omega
  exact Nat.div_eq_of_lt_le (n := e) h1 h2

/-- `rho(S_{e,k}) = 0`. -/
lemma familyNS_rho (e k : ℕ) (he : 2 ≤ e) (hk : 1 ≤ k) :
    (familyNS e k he hk).rho = 0 := by
  set S := familyNS e k he hk
  unfold rho
  rw [familyNS_q, familyNS_conductor, familyNS_mult]
  exact Nat.sub_self (k * e)

/-- `e ∈ S_{e,k}`. -/
lemma familyNS_e_mem (e k : ℕ) (he : 2 ≤ e) (hk : 1 ≤ k) :
    e ∈ familyNS e k he hk := by
  rw [mem_familyNS]
  by_cases hk1 : k = 1
  · subst hk1
    exact Or.inr (by simp)
  · exact Or.inl ⟨1, by omega, by simp⟩

/-- Every positive element of `S_{e,k}` is at least `e`. -/
lemma familyNS_pos_ge (e k : ℕ) (he : 2 ≤ e) (hk : 1 ≤ k) {x : ℕ}
    (hx : x ∈ familyNS e k he hk) (hpos : 0 < x) :
    e ≤ x := by
  have h := (familyNS e k he hk).mult_le hx hpos
  rwa [familyNS_mult] at h

/-- The minimal generators of `S_{e,k}`: `{e} ∪ {ke+1, ..., ke+e-1}`. -/
lemma familyNS_primitives (e k : ℕ) (he : 2 ≤ e) (hk : 1 ≤ k) :
    (familyNS e k he hk).primitives =
      insert e (Finset.Ico (k * e + 1) (k * e + e)) := by
  set S := familyNS e k he hk
  ext x
  rw [mem_primitives]
  constructor
  · intro hx
    have hxS := hx.1
    have hxpos := hx.2.1
    have hxlt : x < k * e + e := by
      have h := S.primitive_lt_conductor_add_mult hx
      rwa [familyNS_conductor, familyNS_mult] at h
    rw [mem_familyNS] at hxS
    rcases hxS with ⟨j, hj, rfl⟩ | hge
    · have hjpos : 0 < j := by
        by_contra hnot
        have hj0 : j = 0 := Nat.eq_zero_of_not_pos hnot
        subst hj0
        simp at hxpos
      have hjle1 : j ≤ 1 := by
        by_contra hgt
        have hj2 : 2 ≤ j := by omega
        have hjm_mem : (j - 1) * e ∈ S := by
          rw [mem_familyNS]
          exact Or.inl ⟨j - 1, by omega, rfl⟩
        have hjm_pos : 0 < (j - 1) * e := by
          have h1 : 1 ≤ j - 1 := by omega
          have h' := Nat.mul_le_mul_right e h1
          simp at h'
          omega
        have hsum : j * e = e + (j - 1) * e := by
          have h1 : 1 + (j - 1) = j := by omega
          calc j * e = (1 + (j - 1)) * e := by rw [h1]
            _ = 1 * e + (j - 1) * e := Nat.add_mul 1 (j - 1) e
            _ = e + (j - 1) * e := by simp
        exact hx.2.2 e ((j - 1) * e) (familyNS_e_mem e k he hk) hjm_mem
          (by omega) hjm_pos hsum
      have hj1 : j = 1 := by omega
      subst hj1
      rw [Finset.mem_insert]
      left
      simp
    · by_cases hxeq : x = k * e
      · by_cases hk1 : k = 1
        · subst hk1
          rw [Finset.mem_insert]
          left
          rw [hxeq]
          simp
        · have hk2 : 2 ≤ k := by omega
          have hkm_mem : (k - 1) * e ∈ S := by
            rw [mem_familyNS]
            exact Or.inl ⟨k - 1, by omega, rfl⟩
          have hkm_pos : 0 < (k - 1) * e := by
            have h1 : 1 ≤ k - 1 := by omega
            have h' := Nat.mul_le_mul_right e h1
            simp at h'
            omega
          have hsum : k * e = e + (k - 1) * e := by
            have h1 : 1 + (k - 1) = k := by omega
            calc k * e = (1 + (k - 1)) * e := by rw [h1]
              _ = 1 * e + (k - 1) * e := Nat.add_mul 1 (k - 1) e
              _ = e + (k - 1) * e := by simp
          exact False.elim (hx.2.2 e ((k - 1) * e)
            (familyNS_e_mem e k he hk) hkm_mem (by omega) hkm_pos
            (by rw [hxeq]; exact hsum))
      · rw [Finset.mem_insert]
        right
        rw [Finset.mem_Ico]
        exact ⟨by omega, hxlt⟩
  · intro hx
    rw [Finset.mem_insert] at hx
    rcases hx with hxe | hxIco
    · rw [hxe]
      refine ⟨familyNS_e_mem e k he hk, by omega, ?_⟩
      intro y z hy hz hypos hzpos heq
      have hyge := familyNS_pos_ge e k he hk hy hypos
      have hzge := familyNS_pos_ge e k he hk hz hzpos
      omega
    · rw [Finset.mem_Ico] at hxIco
      obtain ⟨hxlo, hxhi⟩ := hxIco
      have hxS : x ∈ S := by
        rw [mem_familyNS]
        exact Or.inr (by omega)
      have hxpos : 0 < x := by omega
      refine ⟨hxS, hxpos, ?_⟩
      intro y z hy hz hypos hzpos heq
      have hyge := familyNS_pos_ge e k he hk hy hypos
      have hzge := familyNS_pos_ge e k he hk hz hzpos
      rw [mem_familyNS] at hy hz
      rcases hy with ⟨jy, hjy, rfl⟩ | hyke
      · rcases hz with ⟨jz, hjz, rfl⟩ | hzke
        · have hx_eq : x = (jy + jz) * e := by
            rw [heq, Nat.add_mul]
          have hJle : jy + jz ≤ k := by
            by_contra hgt
            have hk1le : k + 1 ≤ jy + jz :=
              Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
            have hle : (k + 1) * e ≤ (jy + jz) * e :=
              Nat.mul_le_mul_right e hk1le
            rw [Nat.succ_mul] at hle
            omega
          have hJgt : k < jy + jz := by
            by_contra hnot
            have hle' : jy + jz ≤ k := Nat.le_of_not_gt hnot
            have hm := Nat.mul_le_mul_right e hle'
            omega
          omega
        · omega
      · omega

/-- `e(S_{e,k}) = e`. -/
lemma familyNS_embeddingDim (e k : ℕ) (he : 2 ≤ e) (hk : 1 ≤ k) :
    (familyNS e k he hk).embeddingDim = e := by
  set S := familyNS e k he hk
  unfold embeddingDim
  rw [familyNS_primitives]
  have hnotmem : e ∉ Finset.Ico (k * e + 1) (k * e + e) := by
    rw [Finset.mem_Ico]
    have hke : e ≤ k * e := by
      have h' := Nat.mul_le_mul_right e hk
      simpa using h'
    omega
  rw [Finset.card_insert_of_notMem hnotmem]
  have hcard : (Finset.Ico (k * e + 1) (k * e + e)).card = e - 1 := by
    rw [Nat.card_Ico]
    omega
  omega

/-- `W(S_{e,k}) = 0`. -/
lemma familyNS_W (e k : ℕ) (he : 2 ≤ e) (hk : 1 ≤ k) :
    (familyNS e k he hk).W = 0 := by
  set S := familyNS e k he hk
  unfold W
  change (S.embeddingDim : ℤ) * (S.ell : ℤ) - (S.conductor : ℤ) = 0
  rw [familyNS_embeddingDim, familyNS_ell, familyNS_conductor]
  rw [Nat.cast_mul]
  ring

/-- Minimal generators below the conductor of `S_{e,k}`: just `e` for `k ≥ 2`. -/
lemma familyNS_Pleft_eq_singleton (e k : ℕ) (he : 2 ≤ e) (hk : 2 ≤ k) :
    (familyNS e k he (by omega : 1 ≤ k)).Pleft = {e} := by
  set S := familyNS e k he (by omega : 1 ≤ k)
  ext x
  rw [mem_Pleft, familyNS_primitives, Finset.mem_singleton]
  constructor
  · rintro ⟨hxP, hxlt⟩
    rw [familyNS_conductor] at hxlt
    rw [Finset.mem_insert] at hxP
    rcases hxP with hxe | hxIco
    · exact hxe
    · rw [Finset.mem_Ico] at hxIco
      omega
  · intro hxe
    rw [hxe]
    refine ⟨?_, ?_⟩
    · rw [Finset.mem_insert]
      left
      rfl
    · rw [familyNS_conductor]
      have hke : e ≤ k * e := by
        have h' := Nat.mul_le_mul_right e (by omega : 1 ≤ k)
        simpa using h'
      have h2e : 2 * e ≤ k * e := Nat.mul_le_mul_right e hk
      omega

/-- `n(S_{e,k}) = |P ∩ L| = 1` for `k ≥ 2`. -/
lemma familyNS_Pleft_card_one (e k : ℕ) (he : 2 ≤ e) (hk : 2 ≤ k) :
    (familyNS e k he (by omega : 1 ≤ k)).Pleft.card = 1 := by
  rw [familyNS_Pleft_eq_singleton e k he hk]
  simp

/-- `n(S_{e,k}) = |P ∩ L| = 1` for `k ≥ 2`. -/
lemma familyNS_n (e k : ℕ) (he : 2 ≤ e) (hk : 2 ≤ k) :
    (familyNS e k he (by omega : 1 ≤ k)).n = 1 :=
  familyNS_Pleft_card_one e k he hk

/-! ## The ordinary semigroup `O_m = {0} ∪ [m,∞) = S_{m,1}` -/

/-- The ordinary numerical semigroup `O_m = {0} ∪ [m,∞)`, realized as `S_{m,1}`. -/
def ordinaryNS (m : ℕ) (hm : 2 ≤ m) : NS :=
  familyNS m 1 hm (le_refl 1)

lemma mem_ordinaryNS {m : ℕ} (hm : 2 ≤ m) {n : ℕ} :
    n ∈ ordinaryNS m hm ↔ n = 0 ∨ m ≤ n := by
  unfold ordinaryNS
  rw [mem_familyNS]
  constructor
  · rintro (⟨j, hj, rfl⟩ | hge)
    · have hj0 : j = 0 := by omega
      subst hj0
      left
      simp
    · right
      simpa using hge
  · rintro (rfl | hge)
    · left
      exact ⟨0, by omega, by simp⟩
    · right
      simpa using hge

lemma ordinaryNS_mult (m : ℕ) (hm : 2 ≤ m) :
    (ordinaryNS m hm).mult = m := by
  unfold ordinaryNS
  exact familyNS_mult m 1 hm (le_refl 1)

lemma ordinaryNS_frob (m : ℕ) (hm : 2 ≤ m) :
    (ordinaryNS m hm).frob = m - 1 := by
  unfold ordinaryNS
  have h := familyNS_frob m 1 hm (le_refl 1)
  simpa using h

lemma ordinaryNS_conductor (m : ℕ) (hm : 2 ≤ m) :
    (ordinaryNS m hm).conductor = m := by
  unfold ordinaryNS
  have h := familyNS_conductor m 1 hm (le_refl 1)
  simpa using h

lemma ordinaryNS_ell (m : ℕ) (hm : 2 ≤ m) :
    (ordinaryNS m hm).ell = 1 := by
  unfold ordinaryNS
  exact familyNS_ell m 1 hm (le_refl 1)

lemma ordinaryNS_d (m : ℕ) (hm : 2 ≤ m) :
    (ordinaryNS m hm).d = m - 2 := by
  unfold ordinaryNS
  have h := familyNS_d m 1 hm (le_refl 1)
  simpa using h

lemma ordinaryNS_W (m : ℕ) (hm : 2 ≤ m) :
    (ordinaryNS m hm).W = 0 := by
  unfold ordinaryNS
  exact familyNS_W m 1 hm (le_refl 1)

lemma ordinaryNS_q (m : ℕ) (hm : 2 ≤ m) :
    (ordinaryNS m hm).q = 1 := by
  unfold ordinaryNS
  exact familyNS_q m 1 hm (le_refl 1)

lemma ordinaryNS_rho (m : ℕ) (hm : 2 ≤ m) :
    (ordinaryNS m hm).rho = 0 := by
  unfold ordinaryNS
  exact familyNS_rho m 1 hm (le_refl 1)

lemma ordinaryNS_embeddingDim (m : ℕ) (hm : 2 ≤ m) :
    (ordinaryNS m hm).embeddingDim = m := by
  unfold ordinaryNS
  exact familyNS_embeddingDim m 1 hm (le_refl 1)

lemma ordinaryNS_primitives (m : ℕ) (hm : 2 ≤ m) :
    (ordinaryNS m hm).primitives = Finset.Ico m (2 * m) := by
  unfold ordinaryNS
  rw [familyNS_primitives]
  ext x
  rw [Finset.mem_insert, Finset.mem_Ico, Finset.mem_Ico]
  simp only [Nat.one_mul, Nat.two_mul]
  constructor
  · rintro (rfl | ⟨h1, h2⟩)
    · exact ⟨le_rfl, by omega⟩
    · omega
  · intro h
    by_cases hx : x = m
    · left
      exact hx
    · right
      exact ⟨by omega, h.2⟩

lemma ordinaryNS_Pleft_card (m : ℕ) (hm : 2 ≤ m) :
    (ordinaryNS m hm).Pleft.card = 0 := by
  have hempty : (ordinaryNS m hm).Pleft = ∅ := by
    ext x
    constructor
    · intro hx
      rw [mem_Pleft, ordinaryNS_primitives, Finset.mem_Ico] at hx
      rw [ordinaryNS_conductor] at hx
      omega
    · intro hx
      simp at hx
  rw [hempty]
  simp

lemma ordinaryNS_n (m : ℕ) (hm : 2 ≤ m) :
    (ordinaryNS m hm).n = 0 :=
  ordinaryNS_Pleft_card m hm

/-- All family invariants of `S_{e,k}` collected in one place. -/
theorem familyNS_invariants (e k : ℕ) (he : 2 ≤ e) (hk : 1 ≤ k) :
    let S := familyNS e k he hk
    S.mult = e ∧ S.frob = k * e - 1 ∧ S.conductor = k * e ∧
      S.ell = k ∧ S.d = (e - 2) * k ∧ S.W = 0 ∧
      S.q = k ∧ S.rho = 0 ∧ S.embeddingDim = e ∧
      S.primitives = insert e (Finset.Ico (k * e + 1) (k * e + e)) ∧
      (k = 1 → S.n = 0) ∧ (2 ≤ k → S.n = 1) := by
  dsimp only
  refine ⟨familyNS_mult e k he hk, familyNS_frob e k he hk,
    familyNS_conductor e k he hk, familyNS_ell e k he hk,
    familyNS_d e k he hk, familyNS_W e k he hk,
    familyNS_q e k he hk, familyNS_rho e k he hk,
    familyNS_embeddingDim e k he hk, familyNS_primitives e k he hk, ?_, ?_⟩
  · intro hk1
    subst hk1
    have hPleft : (familyNS e 1 he hk).Pleft = ∅ := by
      ext x
      constructor
      · intro hx
        rw [mem_Pleft, familyNS_primitives] at hx
        rcases hx with ⟨hxP, hxlt⟩
        rw [familyNS_conductor] at hxlt
        rw [Finset.mem_insert] at hxP
        rcases hxP with hxe | hxIco
        · rw [hxe] at hxlt
          omega
        · rw [Finset.mem_Ico] at hxIco
          omega
      · intro hx
        simp at hx
    rw [n, hPleft]
    simp
  · intro hk2
    exact familyNS_n e k he hk2

/-- All ordinary-family invariants of `O_m` collected in one place. -/
theorem ordinaryNS_invariants (m : ℕ) (hm : 2 ≤ m) :
    let S := ordinaryNS m hm
    S.mult = m ∧ S.frob = m - 1 ∧ S.conductor = m ∧
      S.ell = 1 ∧ S.d = m - 2 ∧ S.W = 0 ∧
      S.q = 1 ∧ S.rho = 0 ∧ S.embeddingDim = m ∧
      S.primitives = Finset.Ico m (2 * m) ∧ S.n = 0 := by
  dsimp only
  exact ⟨ordinaryNS_mult m hm, ordinaryNS_frob m hm, ordinaryNS_conductor m hm,
    ordinaryNS_ell m hm, ordinaryNS_d m hm, ordinaryNS_W m hm,
    ordinaryNS_q m hm, ordinaryNS_rho m hm, ordinaryNS_embeddingDim m hm,
    ordinaryNS_primitives m hm, ordinaryNS_n m hm⟩

/-! ## No fixed affine bound, and optimal constants on the family -/

/-- `d(S_{e,k})` is unbounded as `e` grows at fixed `k ≥ 2`. -/
lemma familyNS_d_unbounded (k : ℕ) (hk : 2 ≤ k) :
    ∀ B : ℕ, ∃ e : ℕ, ∃ he : 2 ≤ e,
      B < (familyNS e k he (by omega : 1 ≤ k)).d := by
  intro B
  refine ⟨B + 3, by omega, ?_⟩
  rw [familyNS_d]
  have hsub : B + 3 - 2 = B + 1 := by omega
  rw [hsub]
  calc B < (B + 1) * 1 := by omega
    _ ≤ (B + 1) * k := Nat.mul_le_mul_left (B + 1) (by omega : 1 ≤ k)

/-- `d(O_m) = m - 2` is unbounded as `m` grows. -/
lemma ordinaryNS_d_unbounded :
    ∀ B : ℕ, ∃ m : ℕ, ∃ hm : 2 ≤ m, B < (ordinaryNS m hm).d := by
  intro B
  refine ⟨B + 3, by omega, ?_⟩
  rw [ordinaryNS_d]
  omega

/-- Paper 29, `thm:no-affine-bound`. -/
theorem no_affine_bound (c0 c1 : ℕ) :
    ∃ S : NS, c0 * S.ell + c1 < S.d := by
  refine ⟨ordinaryNS (c0 + c1 + 3) (by omega), ?_⟩
  rw [ordinaryNS_d, ordinaryNS_ell]
  omega

/-- Paper 29, `thm:no-affine-bound` (integer form, `c0, c1 ≥ 0`). -/
theorem no_affine_bound_int (c0 c1 : ℤ) (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1) :
    ∃ S : NS, c0 * (S.ell : ℤ) + c1 < (S.d : ℤ) := by
  obtain ⟨S, hS⟩ := no_affine_bound c0.toNat c1.toNat
  refine ⟨S, ?_⟩
  have hS' : ((c0.toNat : ℤ) * (S.ell : ℤ) + (c1.toNat : ℤ)) < (S.d : ℤ) := by
    exact_mod_cast hS
  rwa [Int.toNat_of_nonneg hc0, Int.toNat_of_nonneg hc1] at hS'

/-- Paper 29, `prop:affine-families` (i): for fixed `e`, the optimal constant in
`d ≤ c₀ ℓ` on `S_{e,k}` is `e-2`, with equality for every `k`. -/
theorem prop_affine_families_part1 (e : ℕ) (he : 2 ≤ e) :
    (∀ k (hk : 1 ≤ k),
      (familyNS e k he hk).d = (e - 2) * (familyNS e k he hk).ell)
    ∧ (∀ c0 : ℕ,
      (∀ k (hk : 1 ≤ k), (familyNS e k he hk).d ≤ c0 * (familyNS e k he hk).ell)
      → e - 2 ≤ c0)
    ∧ (∀ c0 : ℕ, c0 < e - 2 → ∃ k : ℕ, ∃ hk : 1 ≤ k,
      c0 * (familyNS e k he hk).ell < (familyNS e k he hk).d) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    rw [familyNS_d, familyNS_ell]
  · intro c0 hc
    have h := hc 1 (le_refl 1)
    rw [familyNS_d, familyNS_ell] at h
    simpa using h
  · intro c0 hc0
    refine ⟨1, le_refl 1, ?_⟩
    rw [familyNS_d, familyNS_ell]
    simpa using hc0

/-- Paper 29, `prop:affine-families` (ii), family half: fixed `q = ℓ = k` and
`n = 1` (for `k ≥ 2`), while `d = (e-2)k` is unbounded as `e` grows. -/
theorem prop_affine_families_part2_family (k : ℕ) (hk : 2 ≤ k) :
    (∀ e : ℕ, ∀ he : 2 ≤ e,
      (familyNS e k he (by omega : 1 ≤ k)).q = k ∧
      (familyNS e k he (by omega : 1 ≤ k)).ell = k ∧
      (familyNS e k he (by omega : 1 ≤ k)).n = 1 ∧
      (familyNS e k he (by omega : 1 ≤ k)).d = (e - 2) * k)
    ∧ (∀ B : ℕ, ∃ e : ℕ, ∃ he : 2 ≤ e,
      B < (familyNS e k he (by omega : 1 ≤ k)).d) := by
  constructor
  · intro e he
    exact ⟨familyNS_q e k he (by omega), familyNS_ell e k he (by omega),
      familyNS_n e k he hk, familyNS_d e k he (by omega)⟩
  · exact familyNS_d_unbounded k hk

/-- Paper 29, `prop:affine-families` (ii), ordinary half: `O_m` has `ℓ = 1`
and `d = m - 2` unbounded in `m`. -/
theorem prop_affine_families_part2_ordinary :
    (∀ m : ℕ, ∀ hm : 2 ≤ m,
      (ordinaryNS m hm).ell = 1 ∧ (ordinaryNS m hm).d = m - 2)
    ∧ (∀ B : ℕ, ∃ m : ℕ, ∃ hm : 2 ≤ m, B < (ordinaryNS m hm).d) := by
  exact ⟨fun m hm => ⟨ordinaryNS_ell m hm, ordinaryNS_d m hm⟩,
    ordinaryNS_d_unbounded⟩

/-- Paper 29, `prop:affine-families`. -/
theorem prop_affine_families :
    (∀ e (he : 2 ≤ e),
      (∀ k (hk : 1 ≤ k),
        (familyNS e k he hk).d = (e - 2) * (familyNS e k he hk).ell) ∧
      (∀ c0 : ℕ,
        (∀ k (hk : 1 ≤ k),
          (familyNS e k he hk).d ≤ c0 * (familyNS e k he hk).ell) → e - 2 ≤ c0) ∧
      (∀ c0 : ℕ, c0 < e - 2 → ∃ k : ℕ, ∃ hk : 1 ≤ k,
        c0 * (familyNS e k he hk).ell < (familyNS e k he hk).d)) ∧
    (∀ k (hk : 2 ≤ k),
      (∀ e (he : 2 ≤ e),
        (familyNS e k he (by omega : 1 ≤ k)).q = k ∧
        (familyNS e k he (by omega : 1 ≤ k)).ell = k ∧
        (familyNS e k he (by omega : 1 ≤ k)).n = 1 ∧
        (familyNS e k he (by omega : 1 ≤ k)).d = (e - 2) * k) ∧
      (∀ B : ℕ, ∃ e : ℕ, ∃ he : 2 ≤ e,
        B < (familyNS e k he (by omega : 1 ≤ k)).d)) ∧
    ((∀ m (hm : 2 ≤ m),
        (ordinaryNS m hm).ell = 1 ∧ (ordinaryNS m hm).d = m - 2) ∧
      (∀ B : ℕ, ∃ m : ℕ, ∃ hm : 2 ≤ m, B < (ordinaryNS m hm).d)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    exact prop_affine_families_part1 e he
  · intro k hk
    exact prop_affine_families_part2_family k hk
  · exact prop_affine_families_part2_ordinary

end NS
end NumericalSemigroup
