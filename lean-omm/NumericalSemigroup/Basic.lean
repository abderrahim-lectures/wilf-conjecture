import Mathlib

/-!
# Numerical semigroups: basic definitions and Apéry set

This file develops a self-contained API for numerical semigroups `S ⊆ ℕ`
(additive submonoids with finite complement), together with the invariants used
in Wilf's conjecture and in Eliahou's partition.
-/

namespace NumericalSemigroup

/-- A numerical semigroup is an additive submonoid of `ℕ` with finite complement. -/
structure NS where
  carrier : Set ℕ
  zero_mem : 0 ∈ carrier
  add_mem : ∀ {a b : ℕ}, a ∈ carrier → b ∈ carrier → a + b ∈ carrier
  finite_compl : {n : ℕ | n ∉ carrier}.Finite
  exists_gap : {n : ℕ | n ∉ carrier}.Nonempty

namespace NS

instance : Membership ℕ NS := ⟨fun S n => n ∈ S.carrier⟩

lemma mem_of_ge (S : NS) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → n ∈ S := by
  have hbdd : BddAbove {n : ℕ | n ∉ S} := S.finite_compl.bddAbove
  rcases hbdd with ⟨B, hB⟩
  refine ⟨B + 1, ?_⟩
  intro n hn
  by_contra hns
  have hle : n ≤ B := hB (show n ∈ {m : ℕ | m ∉ S} from hns)
  exact (Nat.not_succ_le_self B) (Nat.le_trans hn hle)

/-- Multiplicity: the least positive element of `S`. -/
noncomputable def mult (S : NS) : ℕ :=
  sInf {n : ℕ | n ∈ S ∧ 0 < n}

lemma mult_set_nonempty (S : NS) : {n : ℕ | n ∈ S ∧ 0 < n}.Nonempty := by
  rcases S.mem_of_ge with ⟨N, hN⟩
  refine ⟨N + 1, ?_, Nat.succ_pos N⟩
  exact hN (N + 1) (Nat.le_succ N)

lemma mult_mem (S : NS) : S.mult ∈ S :=
  (Nat.sInf_mem (S.mult_set_nonempty)).1

lemma mult_pos (S : NS) : 0 < S.mult :=
  (Nat.sInf_mem (S.mult_set_nonempty)).2

lemma mult_le {S : NS} {x : ℕ} (hx : x ∈ S) (hpos : 0 < x) : S.mult ≤ x :=
  Nat.sInf_le (show x ∈ {n : ℕ | n ∈ S ∧ 0 < n} from ⟨hx, hpos⟩)

/-- The finite set of gaps of `S`, i.e. `ℕ \ S`. -/
noncomputable def gapsFinset (S : NS) : Finset ℕ :=
  S.finite_compl.toFinset

lemma mem_gapsFinset {S : NS} {n : ℕ} : n ∈ S.gapsFinset ↔ n ∉ S := by
  unfold gapsFinset
  exact Set.Finite.mem_toFinset S.finite_compl

lemma gapsFinset_nonempty (S : NS) : S.gapsFinset.Nonempty := by
  unfold gapsFinset
  exact (Set.Finite.toFinset_nonempty S.finite_compl).2 S.exists_gap

/-- Frobenius number: the largest gap. -/
noncomputable def frob (S : NS) : ℕ :=
  S.gapsFinset.max' S.gapsFinset_nonempty

lemma frob_not_mem (S : NS) : S.frob ∉ S := by
  unfold frob
  have h := Finset.max'_mem S.gapsFinset S.gapsFinset_nonempty
  exact (S.mem_gapsFinset).1 h

lemma le_frob {S : NS} {n : ℕ} (hn : n ∉ S) : n ≤ S.frob := by
  unfold frob
  exact Finset.le_max' S.gapsFinset n ((S.mem_gapsFinset).2 hn)

/-- Conductor: `c = F + 1`. -/
noncomputable def conductor (S : NS) : ℕ := S.frob + 1

lemma conductor_mem (S : NS) : S.conductor ∈ S := by
  by_contra h
  have hle : S.conductor ≤ S.frob := S.le_frob h
  unfold conductor at hle
  exact (Nat.not_succ_le_self S.frob) hle

lemma mem_of_conductor_le {S : NS} {n : ℕ} (hn : S.conductor ≤ n) : n ∈ S := by
  by_contra h
  have hle : n ≤ S.frob := S.le_frob h
  have hsc : S.conductor ≤ S.frob := Nat.le_trans hn hle
  unfold conductor at hsc
  exact (Nat.not_succ_le_self S.frob) hsc

lemma conductor_pos (S : NS) : 0 < S.conductor :=
  Nat.succ_pos S.frob

/-- Genus: the number of gaps. -/
noncomputable def genus (S : NS) : ℕ := S.gapsFinset.card

/-- The left part `L = S ∩ [0, c)`. -/
noncomputable def L (S : NS) : Finset ℕ := by
  classical
  exact (Finset.range S.conductor).filter (fun n => n ∈ S)

lemma mem_L {S : NS} {n : ℕ} : n ∈ S.L ↔ n ∈ S ∧ n < S.conductor := by
  classical
  unfold L
  constructor
  · intro h
    have h' := Finset.mem_filter.mp h
    exact ⟨h'.2, Finset.mem_range.mp h'.1⟩
  · intro h
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h.2, h.1⟩

/-- Primitive elements (minimal generators, excluding `0`). -/
def IsPrimitive (S : NS) (x : ℕ) : Prop :=
  x ∈ S ∧ 0 < x ∧ ∀ y z : ℕ, y ∈ S → z ∈ S → 0 < y → 0 < z → x ≠ y + z

/-- Every primitive element lies below `c + m`. -/
lemma primitive_lt_conductor_add_mult {S : NS} {x : ℕ} (hx : S.IsPrimitive x) :
    x < S.conductor + S.mult := by
  by_contra hge
  have hge' : S.conductor + S.mult ≤ x := Nat.le_of_not_gt hge
  have hm_le : S.mult ≤ x :=
    Nat.le_trans (Nat.le_add_left S.mult S.conductor) hge'
  have hge_comm : S.mult + S.conductor ≤ x := by
    rw [Nat.add_comm]
    exact hge'
  have hsub_ge : S.conductor ≤ x - S.mult :=
    Nat.le_sub_of_add_le' hge_comm
  have hxm_mem : x - S.mult ∈ S := S.mem_of_conductor_le hsub_ge
  have hpos_m : 0 < S.mult := S.mult_pos
  have hpos_xm : 0 < x - S.mult :=
    Nat.lt_of_lt_of_le S.conductor_pos hsub_ge
  have hdecomp : x = S.mult + (x - S.mult) :=
    (Nat.add_sub_cancel' hm_le).symm
  exact hx.2.2 S.mult (x - S.mult) S.mult_mem hxm_mem hpos_m hpos_xm hdecomp

/-- The finite set of primitive elements (minimal generators excluding `0`). -/
noncomputable def primitives (S : NS) : Finset ℕ := by
  classical
  exact (Finset.range (S.conductor + S.mult)).filter S.IsPrimitive

lemma mem_primitives {S : NS} {x : ℕ} :
    x ∈ S.primitives ↔ S.IsPrimitive x := by
  classical
  unfold primitives
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (S.primitive_lt_conductor_add_mult h), h⟩

/-- Embedding dimension: the number of primitive elements. -/
noncomputable def embeddingDim (S : NS) : ℕ := S.primitives.card

/-- The Apéry set with respect to `m = S.mult`:
`x ∈ Ap(S,m)` iff `x ∈ S` and `x - m ∉ S` (with `0` included via `x < m`). -/
def IsApery (S : NS) (x : ℕ) : Prop :=
  x ∈ S ∧ (x < S.mult ∨ x - S.mult ∉ S)

lemma isApery_zero (S : NS) : S.IsApery 0 := by
  exact ⟨S.zero_mem, Or.inl S.mult_pos⟩

lemma apery_lt_conductor_add_mult {S : NS} {x : ℕ} (hx : S.IsApery x) :
    x < S.conductor + S.mult := by
  by_contra hge
  have hge' : S.conductor + S.mult ≤ x := Nat.le_of_not_gt hge
  have hxm_ge : S.conductor ≤ x - S.mult :=
    Nat.le_sub_of_add_le' (by
      rw [Nat.add_comm]
      exact hge')
  have hxm_mem : x - S.mult ∈ S := S.mem_of_conductor_le hxm_ge
  rcases hx.2 with hlt | hnot
  · have hcm_lt_m : S.conductor + S.mult < S.mult :=
      Nat.lt_of_le_of_lt hge' hlt
    exact (Nat.not_lt_of_ge (Nat.le_add_left S.mult S.conductor)) hcm_lt_m
  · exact hnot hxm_mem

noncomputable def apery (S : NS) : Finset ℕ := by
  classical
  exact (Finset.range (S.conductor + S.mult)).filter S.IsApery

lemma mem_apery {S : NS} {x : ℕ}:
    x ∈ S.apery ↔ S.IsApery x := by
  classical
  unfold apery
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (S.apery_lt_conductor_add_mult h), h⟩

lemma apery_nonempty (S : NS) : S.apery.Nonempty := by
  refine ⟨0, ?_⟩
  exact (S.mem_apery).2 (S.isApery_zero)

lemma frob_add_mult_apery (S : NS) : S.frob + S.mult ∈ S.apery := by
  have h1m : 1 ≤ S.mult := Nat.succ_le_iff.mpr S.mult_pos
  have hc_le : S.conductor ≤ S.frob + S.mult := by
    unfold conductor
    exact Nat.add_le_add_left h1m S.frob
  have hmem : S.frob + S.mult ∈ S := S.mem_of_conductor_le hc_le
  have hnot_lt : ¬ (S.frob + S.mult < S.mult) :=
    Nat.not_lt_of_ge (Nat.le_add_left S.mult S.frob)
  have hsub : S.frob + S.mult - S.mult = S.frob := Nat.add_sub_cancel S.frob S.mult
  apply (S.mem_apery).2
  refine ⟨hmem, Or.inr ?_⟩
  rw [hsub]
  exact S.frob_not_mem

lemma apery_le_frob_add_mult {S : NS} {x : ℕ} (hx : x ∈ S.apery) :
    x ≤ S.frob + S.mult := by
  have hx' : S.IsApery x := (S.mem_apery).1 hx
  have hlt : x < S.conductor + S.mult := S.apery_lt_conductor_add_mult hx'
  have hc : S.conductor + S.mult = S.frob + S.mult + 1 := by
    unfold conductor
    rw [Nat.add_assoc, Nat.add_comm 1 S.mult, ← Nat.add_assoc]
  -- x < (F+m)+1 hence x ≤ F+m
  have hlt' : x < (S.frob + S.mult) + 1 := by
    rw [← hc]
    exact hlt
  exact Nat.le_of_lt_succ hlt'

lemma mul_mult_mem (S : NS) (k : ℕ) : k * S.mult ∈ S := by
  induction k with
  | zero =>
      rw [Nat.zero_mul]
      exact S.zero_mem
  | succ k ih =>
      rw [Nat.succ_mul]
      exact S.add_mem ih S.mult_mem

lemma exists_mem_mod (S : NS) (r : ℕ) (hr : r < S.mult) :
    ∃ x : ℕ, x ∈ S ∧ x % S.mult = r := by
  rcases S.mem_of_ge with ⟨N, hN⟩
  have hm1 : 1 ≤ S.mult := Nat.succ_le_iff.mpr S.mult_pos
  have hNm : N ≤ N * S.mult := by
    have h := Nat.mul_le_mul_left N hm1
    rw [Nat.mul_one] at h
    exact h
  refine ⟨N * S.mult + r, hN _ (Nat.le_trans hNm (Nat.le_add_right _ _)), ?_⟩
  rw [Nat.mul_comm N S.mult, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt hr

/-- The least element of `S` in residue class `r mod m`. -/
noncomputable def aperyRep (S : NS) (r : Fin S.mult) : ℕ := by
  classical
  exact Nat.find (S.exists_mem_mod r.1 r.2)

lemma aperyRep_spec (S : NS) (r : Fin S.mult) :
    S.aperyRep r ∈ S ∧ S.aperyRep r % S.mult = r.1 := by
  classical
  unfold aperyRep
  exact Nat.find_spec (S.exists_mem_mod r.1 r.2)

lemma aperyRep_mod (S : NS) (r : Fin S.mult) :
    S.aperyRep r % S.mult = r.1 :=
  (S.aperyRep_spec r).2

lemma aperyRep_le (S : NS) (r : Fin S.mult) {x : ℕ}
    (hx : x ∈ S) (hmod : x % S.mult = r.1) : S.aperyRep r ≤ x := by
  classical
  unfold aperyRep
  exact Nat.find_min' (S.exists_mem_mod r.1 r.2) ⟨hx, hmod⟩

lemma aperyRep_apery (S : NS) (r : Fin S.mult) : S.IsApery (S.aperyRep r) := by
  have hspec := S.aperyRep_spec r
  refine ⟨hspec.1, ?_⟩
  by_cases hlt : S.aperyRep r < S.mult
  · exact Or.inl hlt
  · have hmle : S.mult ≤ S.aperyRep r := Nat.le_of_not_gt hlt
    apply Or.inr
    intro hsub
    have hmod : (S.aperyRep r - S.mult) % S.mult = r.1 := by
      have h := Nat.mod_eq_sub_mod hmle
      rw [← h, hspec.2]
    have hle := S.aperyRep_le r hsub hmod
    have hpos : 0 < S.aperyRep r := Nat.lt_of_lt_of_le S.mult_pos hmle
    have hlt_sub : S.aperyRep r - S.mult < S.aperyRep r :=
      Nat.sub_lt hpos S.mult_pos
    exact (Nat.not_lt_of_ge hle) hlt_sub

lemma eq_zero_of_mem_lt_mult {S : NS} {x : ℕ} (hx : x ∈ S) (hlt : x < S.mult) :
    x = 0 := by
  by_cases hx0 : x = 0
  · exact hx0
  · have hpos : 0 < x := Nat.pos_of_ne_zero hx0
    have hmle : S.mult ≤ x := S.mult_le hx hpos
    exact False.elim ((Nat.not_lt_of_ge hmle) hlt)

lemma eq_aperyRep_of_mem_apery {S : NS} {x : ℕ} (hx : x ∈ S.apery) :
    x = S.aperyRep ⟨x % S.mult, Nat.mod_lt x S.mult_pos⟩ := by
  let r : Fin S.mult := ⟨x % S.mult, Nat.mod_lt x S.mult_pos⟩
  have hx' : S.IsApery x := (S.mem_apery).1 hx
  have hle : S.aperyRep r ≤ x := S.aperyRep_le r hx'.1 (by rfl)
  by_cases heq : S.aperyRep r = x
  · exact heq.symm
  · exfalso
    have hlt : S.aperyRep r < x :=
      Nat.lt_of_le_of_ne hle heq
    have hmle : S.mult ≤ x := by
      by_contra hnotm
      have hxlt : x < S.mult := Nat.lt_of_not_ge hnotm
      have hx0 : x = 0 := S.eq_zero_of_mem_lt_mult hx'.1 hxlt
      have hrep0 : S.aperyRep r = 0 := by
        rw [hx0] at hle
        exact Nat.eq_zero_of_le_zero hle
      exact heq (hrep0.trans hx0.symm)
    rcases hx'.2 with hltm | hnot
    · exact (Nat.not_lt_of_ge hmle) hltm
    · have hmod_eq : x % S.mult = (S.aperyRep r) % S.mult := by
        rw [S.aperyRep_mod r]
      have hdvd : S.mult ∣ x - S.aperyRep r := by
        exact (Nat.modEq_iff_dvd' hle).1
          (show S.aperyRep r ≡ x [MOD S.mult] from hmod_eq.symm)
      rcases hdvd with ⟨k, hk⟩
      have hpos_diff : 0 < x - S.aperyRep r := Nat.sub_pos_of_lt hlt
      have hk_ne : k ≠ 0 := by
        intro hk0
        rw [hk0, Nat.mul_zero] at hk
        exact (Nat.ne_of_gt hpos_diff) hk
      rcases Nat.exists_eq_succ_of_ne_zero hk_ne with ⟨k', hk'⟩
      have hxeq : x = (S.aperyRep r + S.mult * k') + S.mult := by
        rw [← Nat.add_sub_cancel' hle]
        rw [hk, hk', Nat.mul_succ]
        rw [Nat.add_assoc]
      have hsub_eq : x - S.mult = S.aperyRep r + S.mult * k' := by
        rw [hxeq, Nat.add_sub_cancel]
      have hmem : x - S.mult ∈ S := by
        rw [hsub_eq, Nat.mul_comm S.mult k']
        exact S.add_mem (S.aperyRep_spec r).1 (S.mul_mult_mem k')
      exact hnot hmem

noncomputable def aperyEquiv (S : NS) : Fin S.mult ≃ ↥S.apery :=
  Equiv.ofBijective
    (fun r : Fin S.mult =>
      ⟨S.aperyRep r, (S.mem_apery).2 (S.aperyRep_apery r)⟩)
    ⟨by
      intro r s hrs
      apply Fin.ext
      have hval : S.aperyRep r = S.aperyRep s := congrArg Subtype.val hrs
      rw [← S.aperyRep_mod r, hval, S.aperyRep_mod s],
     by
      intro x
      let r : Fin S.mult := ⟨x.1 % S.mult, Nat.mod_lt x.1 S.mult_pos⟩
      refine ⟨r, ?_⟩
      apply Subtype.ext
      exact (S.eq_aperyRep_of_mem_apery x.2).symm⟩

/-- The Apéry set has exactly `m = S.mult` elements. -/
theorem apery_card (S : NS) : S.apery.card = S.mult := by
  calc
    S.apery.card = Fintype.card ↥S.apery := (Fintype.card_coe S.apery).symm
    _ = Fintype.card (Fin S.mult) := Fintype.card_congr (S.aperyEquiv.symm)
    _ = S.mult := Fintype.card_fin S.mult

/-- The Apéry set has exactly one element in each residue class modulo `m`. -/
theorem apery_one_per_residue (S : NS) (r : Fin S.mult) :
    ∃! x : ℕ, x ∈ S.apery ∧ x % S.mult = r.1 := by
  refine ⟨S.aperyRep r, ?_, ?_⟩
  · exact ⟨(S.mem_apery).2 (S.aperyRep_apery r), S.aperyRep_mod r⟩
  · intro x hx
    have hxap : x ∈ S.apery := hx.1
    have hmod : x % S.mult = r.1 := hx.2
    have hle : S.aperyRep r ≤ x := S.aperyRep_le r ((S.mem_apery).1 hxap).1 hmod
    have hge : x ≤ S.aperyRep r := by
      -- apply the same equality lemma with residue
      have hrep := S.eq_aperyRep_of_mem_apery hxap
      -- hrep : x = aperyRep ⟨x%m,...⟩, whose index equals r
      have r_eq : (⟨x % S.mult, Nat.mod_lt x S.mult_pos⟩ : Fin S.mult) = r :=
        Fin.ext hmod
      rw [hrep, r_eq]
    exact Nat.le_antisymm hge hle

/-- The largest Apéry element is `F + m = c + m - 1`. -/
theorem apery_max (S : NS) :
    S.apery.max' S.apery_nonempty = S.frob + S.mult := by
  apply le_antisymm
  · apply Finset.max'_le
    intro x hx
    exact S.apery_le_frob_add_mult hx
  · exact Finset.le_max' S.apery (S.frob + S.mult) (S.frob_add_mult_apery)

lemma conductor_add_mult_sub_one (S : NS) :
    S.conductor + S.mult - 1 = S.frob + S.mult := by
  unfold conductor
  rw [Nat.add_assoc]
  have h : S.frob + (1 + S.mult) = S.frob + S.mult + 1 := by
    rw [Nat.add_comm 1 S.mult, ← Nat.add_assoc]
  rw [h, Nat.add_sub_cancel]

/-! ## Eliahou's partition, profile, and `W₀` -/

/-- `q = ⌈c/m⌉`. -/
noncomputable def q (S : NS) : ℕ :=
  (S.conductor + S.mult - 1) / S.mult

/-- `ρ = q m - c`. -/
noncomputable def rho (S : NS) : ℕ :=
  S.q * S.mult - S.conductor

lemma conductor_add_mult_sub_one_eq (S : NS) :
    S.q * S.mult + (S.conductor + S.mult - 1) % S.mult =
      S.conductor + S.mult - 1 := by
  unfold q
  rw [Nat.mul_comm]
  exact Nat.div_add_mod (S.conductor + S.mult - 1) S.mult

lemma q_pos (S : NS) : 0 < S.q := by
  unfold q
  apply Nat.div_pos
  · have hc1 : 1 ≤ S.conductor := S.conductor_pos
    have hA : S.conductor + S.mult - 1 = S.mult + (S.conductor - 1) := by
      rw [Nat.add_comm S.conductor S.mult]
      exact Nat.add_sub_assoc hc1 S.mult
    rw [hA]
    exact Nat.le_add_right S.mult (S.conductor - 1)
  · exact S.mult_pos

lemma conductor_le_q_mul (S : NS) : S.conductor ≤ S.q * S.mult := by
  let r := (S.conductor + S.mult - 1) % S.mult
  have hdiv := S.conductor_add_mult_sub_one_eq
  have hm1 : 1 ≤ S.mult := Nat.succ_le_iff.mpr S.mult_pos
  have hdiv' : S.q * S.mult + r = S.conductor + (S.mult - 1) := by
    rw [hdiv, Nat.add_sub_assoc hm1]
  have hr : r < S.mult := Nat.mod_lt _ S.mult_pos
  have hsr : r + 1 ≤ S.mult := by
    rw [← Nat.succ_eq_add_one]
    exact Nat.succ_le_iff.mpr hr
  have hrle : r ≤ S.mult - 1 := Nat.le_sub_of_add_le hsr
  have hcr : S.conductor + r ≤ S.conductor + (S.mult - 1) :=
    Nat.add_le_add_left hrle S.conductor
  have hcr' : S.conductor + r ≤ S.q * S.mult + r := by
    rw [hdiv']
    exact hcr
  exact Nat.le_of_add_le_add_right hcr'

lemma conductor_add_rho (S : NS) : S.conductor + S.rho = S.q * S.mult := by
  unfold rho
  exact Nat.add_sub_cancel' S.conductor_le_q_mul

lemma rho_lt_mult (S : NS) : S.rho < S.mult := by
  let r := (S.conductor + S.mult - 1) % S.mult
  have hdiv := S.conductor_add_mult_sub_one_eq
  have hm1 : 1 ≤ S.mult := Nat.succ_le_iff.mpr S.mult_pos
  have hdiv' : S.q * S.mult + r = S.conductor + (S.mult - 1) := by
    rw [hdiv, Nat.add_sub_assoc hm1]
  have hsum : S.conductor + S.rho = S.q * S.mult := S.conductor_add_rho
  have hsumr : S.conductor + S.rho + r = S.conductor + (S.mult - 1) := by
    rw [hsum]
    exact hdiv'
  have hcancel : S.rho + r = S.mult - 1 := by
    apply Nat.add_left_cancel (n := S.conductor)
    calc
      S.conductor + (S.rho + r) = S.conductor + S.rho + r :=
        (Nat.add_assoc S.conductor S.rho r).symm
      _ = S.conductor + (S.mult - 1) := hsumr
  have hle : S.rho ≤ S.mult - 1 := by
    rw [← hcancel]
    exact Nat.le_add_right S.rho r
  exact Nat.lt_of_le_of_lt hle (Nat.sub_lt_self (a := 1) (b := S.mult) Nat.zero_lt_one hm1)

lemma conductor_eq_q_mul_sub_rho (S : NS) :
    S.conductor = S.q * S.mult - S.rho := by
  exact (Nat.sub_eq_of_eq_add S.conductor_add_rho.symm).symm

lemma q_succ_mul_sub_rho (S : NS) :
    (S.q + 1) * S.mult - S.rho = S.conductor + S.mult := by
  have hsum := S.conductor_add_rho
  have hq : (S.q + 1) * S.mult = S.conductor + S.rho + S.mult := by
    rw [Nat.succ_mul, ← S.conductor_add_rho, Nat.add_assoc]
  rw [hq]
  have hcomm : S.conductor + S.rho + S.mult = S.conductor + S.mult + S.rho := by
    rw [Nat.add_assoc, Nat.add_comm S.rho S.mult]
    exact (Nat.add_assoc S.conductor S.mult S.rho).symm
  rw [hcomm, Nat.add_sub_cancel]

/-- The level interval `I_j = [jm - ρ, (j+1)m - ρ)`. -/
def inLevel (S : NS) (j n : ℕ) : Prop :=
  j * S.mult - S.rho ≤ n ∧ n < (j + 1) * S.mult - S.rho

noncomputable def levelFinset (S : NS) (j : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico (j * S.mult - S.rho) ((j + 1) * S.mult - S.rho)).filter
    (fun n => n ∈ S)

lemma mem_levelFinset {S : NS} {j n : ℕ} :
    n ∈ S.levelFinset j ↔ n ∈ S ∧ S.inLevel j n := by
  classical
  unfold levelFinset inLevel
  constructor
  · intro h
    have h' := Finset.mem_filter.mp h
    exact ⟨h'.2, Finset.mem_Ico.mp h'.1⟩
  · intro h
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr h.2, h.1⟩

lemma inLevel_q_iff (S : NS) {n : ℕ} :
    S.inLevel S.q n ↔ S.conductor ≤ n ∧ n < S.conductor + S.mult := by
  unfold inLevel
  rw [← S.conductor_eq_q_mul_sub_rho, S.q_succ_mul_sub_rho]

lemma levelFinset_q_eq (S : NS) :
    S.levelFinset S.q = Finset.Ico S.conductor (S.conductor + S.mult) := by
  ext n
  rw [mem_levelFinset, Finset.mem_Ico]
  constructor
  · intro h
    exact (S.inLevel_q_iff).1 h.2
  · intro h
    exact ⟨S.mem_of_conductor_le h.1, (S.inLevel_q_iff).2 h⟩

lemma levelFinset_q_card (S : NS) :
    (S.levelFinset S.q).card = S.mult := by
  rw [S.levelFinset_q_eq, Nat.card_Ico]
  exact Nat.add_sub_cancel_left S.conductor S.mult

/-- Primitive elements in level `j`. -/
noncomputable def Plevel (S : NS) (j : ℕ) : Finset ℕ := by
  classical
  exact (S.levelFinset j).filter (fun x => x ∈ S.primitives)

/-- The profile entry `p_j = |P ∩ S_j|`. -/
noncomputable def p (S : NS) (j : ℕ) : ℕ := (S.Plevel j).card

/-- The profile `(p_1, ..., p_{q-1})`. -/
noncomputable def profile (S : NS) : Fin (S.q - 1) → ℕ :=
  fun i => S.p (i.1 + 1)

lemma mem_Plevel {S : NS} {j x : ℕ} :
    x ∈ S.Plevel j ↔ x ∈ S ∧ S.inLevel j x ∧ x ∈ S.primitives := by
  classical
  unfold Plevel
  constructor
  · intro h
    have h' := Finset.mem_filter.mp h
    have hlev := (S.mem_levelFinset).1 h'.1
    exact ⟨hlev.1, hlev.2, h'.2⟩
  · intro h
    exact Finset.mem_filter.mpr ⟨(S.mem_levelFinset).2 ⟨h.1, h.2.1⟩, h.2.2⟩

/-- Apéry elements in level `j`. -/
noncomputable def Xlevel (S : NS) (j : ℕ) : Finset ℕ := by
  classical
  exact S.apery.filter (fun x => S.inLevel j x)

lemma mem_Xlevel {S : NS} {j x : ℕ} :
    x ∈ S.Xlevel j ↔ x ∈ S.apery ∧ S.inLevel j x := by
  classical
  unfold Xlevel
  exact Finset.mem_filter

/-- Decomposable Apéry elements in the last level `I_q`. -/
noncomputable def XqMinusP (S : NS) : Finset ℕ := by
  classical
  exact (S.Xlevel S.q).filter (fun x => x ∉ S.primitives)

/-- Eliahou's `α_i` (`i ≤ q-1` counts `X_i`, `i = q` counts `X_q \ P`). -/
noncomputable def alpha (S : NS) (i : ℕ) : ℕ :=
  if i < S.q then (S.Xlevel i).card
  else if i = S.q then S.XqMinusP.card
  else 0

/-- Decomposable elements in the last level `I_q`. -/
noncomputable def Dq (S : NS) : Finset ℕ := by
  classical
  exact (S.levelFinset S.q).filter (fun x => x ∉ S.primitives)

/-- `d_q = |D ∩ I_q|`. -/
noncomputable def dq (S : NS) : ℕ := S.Dq.card

/-- Primitive elements below the conductor. -/
noncomputable def Pleft (S : NS) : Finset ℕ := by
  classical
  exact S.primitives.filter (fun x => x < S.conductor)

lemma mem_Pleft {S : NS} {x : ℕ} :
    x ∈ S.Pleft ↔ x ∈ S.primitives ∧ x < S.conductor := by
  classical
  unfold Pleft
  exact Finset.mem_filter

lemma mem_Dq {S : NS} {x : ℕ} :
    x ∈ S.Dq ↔ x ∈ S ∧ S.inLevel S.q x ∧ x ∉ S.primitives := by
  classical
  unfold Dq
  constructor
  · intro h
    have h' := Finset.mem_filter.mp h
    have hlev := (S.mem_levelFinset).1 h'.1
    exact ⟨hlev.1, hlev.2, h'.2⟩
  · intro h
    exact Finset.mem_filter.mpr ⟨(S.mem_levelFinset).2 ⟨h.1, h.2.1⟩, h.2.2⟩

lemma p_q_add_dq (S : NS) : S.p S.q + S.dq = S.mult := by
  classical
  have h := Finset.card_filter_add_card_filter_not
    (s := S.levelFinset S.q) (p := fun x => x ∈ S.primitives)
  have h' : S.p S.q + S.dq = (S.levelFinset S.q).card := h
  rw [S.levelFinset_q_card] at h'
  exact h'

lemma primitives_eq_Pleft_union_Plevel_q (S : NS) :
    S.primitives = S.Pleft ∪ S.Plevel S.q := by
  ext x
  constructor
  · intro hx
    have hx' := (S.mem_primitives).1 hx
    by_cases hlt : x < S.conductor
    · apply Finset.mem_union_left
      exact (S.mem_Pleft).2 ⟨hx, hlt⟩
    · have hc : S.conductor ≤ x := Nat.le_of_not_gt hlt
      have hltcm : x < S.conductor + S.mult := S.primitive_lt_conductor_add_mult hx'
      apply Finset.mem_union_right
      apply (S.mem_Plevel).2
      exact ⟨hx'.1, (S.inLevel_q_iff).2 ⟨hc, hltcm⟩, hx⟩
  · intro hx
    rcases Finset.mem_union.mp hx with h | h
    · exact (S.mem_Pleft).1 h |>.1
    · exact (S.mem_Plevel).1 h |>.2.2

lemma disjoint_Pleft_Plevel_q (S : NS) : Disjoint S.Pleft (S.Plevel S.q) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  have hlt : x < S.conductor := ((S.mem_Pleft).1 hx1).2
  have hlev : S.inLevel S.q x := ((S.mem_Plevel).1 hx2).2.1
  have hc : S.conductor ≤ x := ((S.inLevel_q_iff).1 hlev).1
  exact (Nat.not_lt_of_ge hc) hlt

lemma embeddingDim_eq_Pleft_add_pq (S : NS) :
    S.embeddingDim = S.Pleft.card + S.p S.q := by
  unfold embeddingDim
  rw [S.primitives_eq_Pleft_union_Plevel_q]
  rw [Finset.card_union_of_disjoint (S.disjoint_Pleft_Plevel_q)]
  rfl

/-- The Wilf number `W(S) = e |L| - c`, as an integer. -/
noncomputable def W (S : NS) : ℤ :=
  (S.embeddingDim : ℤ) * (S.L.card : ℤ) - (S.conductor : ℤ)

/-- Eliahou's constant `W₀(S) = |P ∩ L| |L| - q d_q + ρ`, as an integer. -/
noncomputable def W0 (S : NS) : ℤ :=
  (S.Pleft.card : ℤ) * (S.L.card : ℤ) - (S.q : ℤ) * (S.dq : ℤ) + (S.rho : ℤ)

/-- Eliahou's decomposition `W = p_q(|L| - q) + W₀`. -/
theorem wilf_eq_pq_add_W0 (S : NS) :
    S.W = (S.p S.q : ℤ) * ((S.L.card : ℤ) - (S.q : ℤ)) + S.W0 := by
  have he : S.embeddingDim = S.Pleft.card + S.p S.q :=
    S.embeddingDim_eq_Pleft_add_pq
  have hm : S.p S.q + S.dq = S.mult := S.p_q_add_dq
  have hc : S.conductor + S.rho = S.q * S.mult := S.conductor_add_rho
  have hmZ : (S.p S.q : ℤ) + (S.dq : ℤ) = (S.mult : ℤ) := by
    rw [← Int.natCast_add, hm]
  have hcZ : (S.conductor : ℤ) + (S.rho : ℤ) =
      (S.q : ℤ) * (S.mult : ℤ) := by
    exact_mod_cast hc
  unfold W W0
  rw [he, Int.natCast_add]
  have hc_eq : (S.conductor : ℤ) =
      (S.q : ℤ) * (S.mult : ℤ) - (S.rho : ℤ) := by
    exact eq_sub_of_add_eq hcZ
  rw [hc_eq]
  rw [← hmZ]
  ring

end NS

end NumericalSemigroup
