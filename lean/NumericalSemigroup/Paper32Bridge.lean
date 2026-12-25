import NumericalSemigroup.Paper32Core
import NumericalSemigroup.Paper32Capping
import NumericalSemigroup.Paper32Residue

/-!
# Paper 32: bridge from a special numerical semigroup to its Kunz vector

This coordinator module proves that every special numerical semigroup `S`
(`rho S = 0`) is represented by its Kunz vector `k = kunzOfNS S` in the
capping-filtration API of `Paper32Capping`: the Kunz vector is valid special,
its target set has the same cardinality as `X ∩ D`, its embedding dimension
equals `S.embeddingDim`, and its residue graph matching number equals
`vm(G(S))`.  This discharges the explicit `KunzModel` bridge hypothesis of
`cor:descent-reduction`.
-/

namespace NumericalSemigroup
namespace Paper32Bridge

open Paper32Capping

/-! ## The Kunz vector of a numerical semigroup -/

/-- The Kunz vector of `S` as a total function on `ℕ` (junk value `0` outside
the residue range `1 ≤ i < m`). -/
noncomputable def kunzOfNS (S : NS) (i : ℕ) : ℕ :=
  if h : i < S.mult then S.kunzCoord ⟨i, h⟩ else 0

lemma kunzOfNS_of_lt {S : NS} {i : ℕ} (h : i < S.mult) :
    kunzOfNS S i = S.kunzCoord ⟨i, h⟩ := by
  unfold kunzOfNS
  rw [dite_eq_left h]

lemma kunzOfNS_zero (S : NS) : kunzOfNS S 0 = 0 := by
  have h0 : 0 < S.mult := S.mult_pos
  rw [kunzOfNS_of_lt h0]
  exact S.kunzCoord_zero

lemma kunzOfNS_pos {S : NS} {i : ℕ} (hi1 : 1 ≤ i) (hi : i < S.mult) :
    1 ≤ kunzOfNS S i := by
  rw [kunzOfNS_of_lt hi]
  exact S.kunzCoord_pos_of_pos_residue ⟨i, hi⟩ (show 0 < i from lt_of_lt_of_le Nat.zero_lt_one hi1)

lemma kunzOfNS_le_q {S : NS} {i : ℕ} (hi : i < S.mult) :
    kunzOfNS S i ≤ S.q := by
  rw [kunzOfNS_of_lt hi]
  exact NumericalSemigroup.Paper32.kunzCoord_le_q S ⟨i, hi⟩

/-- Kunz inequality for a pair of residues, in the `ε` form of Paper 32. -/
lemma kunzOfNS_kunz {S : NS} {i j : ℕ}
    (_hi1 : 1 ≤ i) (him : i < S.mult) (_hj1 : 1 ≤ j) (hjm : j < S.mult)
    (hr : (i + j) % S.mult ≠ 0) :
    kunzOfNS S ((i + j) % S.mult) ≤
      kunzOfNS S i + kunzOfNS S j + (if S.mult ≤ i + j then 1 else 0) := by
  have hmodlt : (i + j) % S.mult < S.mult := Nat.mod_lt _ S.mult_pos
  rw [kunzOfNS_of_lt hmodlt, kunzOfNS_of_lt him, kunzOfNS_of_lt hjm]
  by_cases hlt : i + j < S.mult
  · have hmod : (i + j) % S.mult = i + j := Nat.mod_eq_of_lt hlt
    have hfin : (⟨(i + j) % S.mult, hmodlt⟩ : Fin S.mult) = ⟨i + j, hlt⟩ :=
      Fin.ext hmod
    rw [hfin]
    have h := S.kunz_ineq_add_lt him hjm hlt
    have hif : ¬ S.mult ≤ i + j := by omega
    rw [ite_eq_right hif]
    exact h
  · have hle : S.mult ≤ i + j := by omega
    have hgt : S.mult < i + j := by
      by_contra hnot
      have heq : i + j = S.mult := by omega
      exact hr (by rw [heq, Nat.mod_self])
    have hk : i + j - S.mult < S.mult := by
      have h2 : i + j < 2 * S.mult := by omega
      omega
    have hmod : (i + j) % S.mult = i + j - S.mult := by
      rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt hk]
    have hfin : (⟨(i + j) % S.mult, hmodlt⟩ : Fin S.mult) =
        ⟨i + j - S.mult, hk⟩ := Fin.ext hmod
    rw [hfin]
    have h := S.kunz_ineq_add_gt him hjm hgt
    rw [ite_eq_left hle]
    exact h

/-- The last Apéry representative of a special semigroup is `F + m`. -/
lemma aperyRep_last_eq (S : NS) (hρ : S.rho = 0) :
    S.aperyRep ⟨S.mult - 1, by have := S.mult_ge_two; omega⟩ =
      S.frob + S.mult := by
  have hm2 := S.mult_ge_two
  have hlt : S.mult - 1 < S.mult := by omega
  have hc : S.frob + 1 = S.q * S.mult := by
    have h := S.conductor_eq_q_mul_sub_rho
    unfold NS.conductor at h
    rw [hρ] at h
    simpa using h
  have hsum : S.frob + S.mult = (S.mult - 1) + S.q * S.mult := by omega
  have h1 : S.frob + S.mult ∈ S.apery := S.frob_add_mult_apery
  have h2 : S.aperyRep ⟨S.mult - 1, hlt⟩ ∈ S.apery :=
    (S.mem_apery).mpr (S.aperyRep_apery _)
  have hmod1 : (S.frob + S.mult) % S.mult = S.mult - 1 := by
    rw [hsum, Nat.add_mul_mod_self_right (S.mult - 1) S.q S.mult]
    exact Nat.mod_eq_of_lt hlt
  have hmod2 : (S.aperyRep ⟨S.mult - 1, hlt⟩) % S.mult = S.mult - 1 :=
    S.aperyRep_mod _
  exact (S.apery_eq_of_modEq h1 h2 (by rw [hmod1, hmod2])).symm

lemma kunzOfNS_last (S : NS) (hρ : S.rho = 0) :
    kunzOfNS S (S.mult - 1) = S.q := by
  have hm2 := S.mult_ge_two
  have hlt : S.mult - 1 < S.mult := by omega
  rw [kunzOfNS_of_lt hlt]
  have hrep := aperyRep_last_eq S hρ
  have hkc := S.aperyRep_eq_residue_add_mul_kunz ⟨S.mult - 1, hlt⟩
  rw [hrep] at hkc
  have hc : S.frob + 1 = S.q * S.mult := by
    have h := S.conductor_eq_q_mul_sub_rho
    unfold NS.conductor at h
    rw [hρ] at h
    simpa using h
  have hsum : S.frob + S.mult = (S.mult - 1) + S.q * S.mult := by omega
  rw [hsum, Nat.mul_comm S.q S.mult] at hkc
  have hkc' : (S.mult - 1) + S.mult * S.q =
      (S.mult - 1) + S.mult * S.kunzCoord ⟨S.mult - 1, hlt⟩ := by
    simpa using hkc
  have hmul : S.mult * S.q = S.mult * S.kunzCoord ⟨S.mult - 1, hlt⟩ :=
    Nat.add_left_cancel hkc'
  exact (Nat.eq_of_mul_eq_mul_left S.mult_pos hmul).symm

/-- The Kunz vector of a special numerical semigroup is a valid special Kunz
vector of depth `S.q`. -/
lemma kunzOfNS_valid (S : NS) (hρ : S.rho = 0) :
    IsSpecialKunz S.mult S.q (kunzOfNS S) := by
  refine ⟨S.mult_ge_two, kunzOfNS_zero S, ?_, kunzOfNS_last S hρ, ?_⟩
  · intro i hi1 him
    exact ⟨kunzOfNS_pos hi1 him, kunzOfNS_le_q him⟩
  · intro i j hi1 him hj1 hjm hr
    exact kunzOfNS_kunz hi1 him hj1 hjm hr

/-! ## Apéry values indexed by a natural number residue -/

/-- The Apéry element in residue `r` modulo `m`, with junk value `0` when
`r ≥ m`. -/
noncomputable def aperyOf (S : NS) (r : ℕ) : ℕ :=
  if h : r < S.mult then S.aperyRep ⟨r, h⟩ else 0

lemma aperyOf_of_lt {S : NS} {r : ℕ} (h : r < S.mult) :
    aperyOf S r = S.aperyRep ⟨r, h⟩ := by
  unfold aperyOf
  rw [dite_eq_left h]

lemma aperyOf_pos {S : NS} {r : ℕ} (hr : r < S.mult) (hr0 : r ≠ 0) :
    0 < aperyOf S r := by
  rw [aperyOf_of_lt hr]
  have hle : r ≤ S.aperyRep ⟨r, hr⟩ := S.aperyRep_ge_residue ⟨r, hr⟩
  omega

lemma aperyOf_ne_zero {S : NS} {r : ℕ} (hr : r < S.mult) (hr0 : r ≠ 0) :
    aperyOf S r ≠ 0 :=
  Nat.ne_of_gt (aperyOf_pos hr hr0)

lemma aperyOf_mem_apery {S : NS} {r : ℕ} (hr : r < S.mult) :
    aperyOf S r ∈ S.apery := by
  rw [aperyOf_of_lt hr]
  exact (S.mem_apery).mpr (S.aperyRep_apery _)

lemma aperyOf_mod {S : NS} {r : ℕ} (hr : r < S.mult) :
    (aperyOf S r) % S.mult = r := by
  rw [aperyOf_of_lt hr]
  exact S.aperyRep_mod _

lemma aperyOf_zero_eq_zero (S : NS) : aperyOf S 0 = 0 := by
  have h0 : 0 < S.mult := S.mult_pos
  rw [aperyOf_of_lt h0]
  exact S.aperyRep_zero

/-- The Apéry value expansion `aperyOf S i = i + m · k_i` for `i < m`. -/
lemma aperyOf_eq_add_mul_kunzOfNS {S : NS} {i : ℕ} (hi : i < S.mult) :
    aperyOf S i = i + S.mult * kunzOfNS S i := by
  rw [aperyOf_of_lt hi, kunzOfNS_of_lt hi]
  exact S.aperyRep_eq_residue_add_mul_kunz ⟨i, hi⟩

lemma residue_step_add {S : NS} {i j : ℕ} (him : i < S.mult) (hjm : j < S.mult) :
    i + j = (i + j) % S.mult +
      S.mult * (if S.mult ≤ i + j then 1 else 0) := by
  by_cases h : S.mult ≤ i + j
  · rw [ite_eq_left h]
    have hlt2 : i + j - S.mult < S.mult := by
      have h2 : i + j < 2 * S.mult := by omega
      omega
    rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt hlt2]
    omega
  · rw [ite_eq_right h]
    have hlt : i + j < S.mult := by omega
    rw [Nat.mod_eq_of_lt hlt]
    simp

/-- A tight Kunz equality gives an additive decomposition of Apéry values. -/
lemma aperyOf_target_eq_sum {S : NS} {i j : ℕ}
    (hi : i < S.mult) (hj : j < S.mult)
    (heq : kunzOfNS S ((i + j) % S.mult) =
      kunzOfNS S i + kunzOfNS S j + (if S.mult ≤ i + j then 1 else 0)) :
    aperyOf S ((i + j) % S.mult) = aperyOf S i + aperyOf S j := by
  have hrm : (i + j) % S.mult < S.mult := Nat.mod_lt _ S.mult_pos
  have hstep : i + j = (i + j) % S.mult +
      S.mult * (if S.mult ≤ i + j then 1 else 0) :=
    residue_step_add (S := S) hi hj
  rw [aperyOf_eq_add_mul_kunzOfNS hrm, aperyOf_eq_add_mul_kunzOfNS hi,
    aperyOf_eq_add_mul_kunzOfNS hj, heq]
  calc (i + j) % S.mult +
        S.mult * (kunzOfNS S i + kunzOfNS S j +
          (if S.mult ≤ i + j then 1 else 0))
      = ((i + j) % S.mult +
          S.mult * (if S.mult ≤ i + j then 1 else 0)) +
        (S.mult * kunzOfNS S i + S.mult * kunzOfNS S j) := by ring
    _ = (i + S.mult * kunzOfNS S i) + (j + S.mult * kunzOfNS S j) := by
        rw [← hstep]; ring

/-- Conversely an additive decomposition of Apéry values gives the tight Kunz
equality. -/
lemma kunz_eq_of_aperyOf_sum {S : NS} {i j : ℕ}
    (hi : i < S.mult) (hj : j < S.mult)
    (hsum : aperyOf S ((i + j) % S.mult) = aperyOf S i + aperyOf S j) :
    kunzOfNS S ((i + j) % S.mult) =
      kunzOfNS S i + kunzOfNS S j + (if S.mult ≤ i + j then 1 else 0) := by
  have hrm : (i + j) % S.mult < S.mult := Nat.mod_lt _ S.mult_pos
  have hstep : i + j = (i + j) % S.mult +
      S.mult * (if S.mult ≤ i + j then 1 else 0) :=
    residue_step_add (S := S) hi hj
  rw [aperyOf_eq_add_mul_kunzOfNS hrm, aperyOf_eq_add_mul_kunzOfNS hi,
    aperyOf_eq_add_mul_kunzOfNS hj] at hsum
  have h1 : (i + j) % S.mult + S.mult * kunzOfNS S ((i + j) % S.mult) =
      (i + j) % S.mult +
        S.mult * ((if S.mult ≤ i + j then 1 else 0) +
          kunzOfNS S i + kunzOfNS S j) := by
    calc (i + j) % S.mult + S.mult * kunzOfNS S ((i + j) % S.mult)
        = (i + S.mult * kunzOfNS S i) + (j + S.mult * kunzOfNS S j) := hsum
      _ = (i + j) + (S.mult * kunzOfNS S i + S.mult * kunzOfNS S j) := by ring
      _ = ((i + j) % S.mult +
            S.mult * (if S.mult ≤ i + j then 1 else 0)) +
          (S.mult * kunzOfNS S i + S.mult * kunzOfNS S j) := by
          exact congrArg (fun x => x + (S.mult * kunzOfNS S i +
            S.mult * kunzOfNS S j)) hstep
      _ = (i + j) % S.mult +
            S.mult * ((if S.mult ≤ i + j then 1 else 0) +
              kunzOfNS S i + kunzOfNS S j) := by ring
  have h2 : S.mult * kunzOfNS S ((i + j) % S.mult) =
      S.mult * ((if S.mult ≤ i + j then 1 else 0) +
        kunzOfNS S i + kunzOfNS S j) := Nat.add_left_cancel h1
  have h3 : kunzOfNS S ((i + j) % S.mult) =
      (if S.mult ≤ i + j then 1 else 0) + kunzOfNS S i + kunzOfNS S j :=
    Nat.eq_of_mul_eq_mul_left S.mult_pos h2
  omega

/-! ## `X ∩ D` as Apéry decompositions -/

lemma mem_XcapDN5 {S : NS} {x : ℕ} :
    x ∈ XcapDN5 S ↔
      x ∈ S.apery ∧ x ≠ 0 ∧
        ∃ y ∈ S.apery, y ≠ 0 ∧ ∃ z ∈ S.apery, z ≠ 0 ∧ y + z = x := by
  unfold XcapDN5 XstarNS
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨hx0, hxa⟩, y, ⟨hy0, hya⟩, z, ⟨hz0, hza⟩, hsum⟩
    exact ⟨hxa, hx0, y, hya, hy0, z, hza, hz0, hsum⟩
  · rintro ⟨hxa, hx0, y, hya, hy0, z, hza, hz0, hsum⟩
    exact ⟨⟨hx0, hxa⟩, y, ⟨hy0, hya⟩, z, ⟨hz0, hza⟩, hsum⟩

/-- Surjectivity of the target set onto `X ∩ D`, via `aperyOf`. -/
lemma targetSet_kunzOfNS_image_eq (S : NS) :
    (targetSet S.mult (kunzOfNS S)).image (aperyOf S) = XcapDN5 S := by
  classical
  apply Finset.Subset.antisymm
  · intro x hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨r, hr, rfl⟩
    rw [mem_targetSet] at hr
    rcases hr with ⟨p, hp, hpr⟩
    subst r
    rw [mem_edgePairs] at hp
    rcases hp with ⟨hi, hij, hj, hrne, heq⟩
    have him : p.1 < S.mult := by omega
    have hrm : target S.mult p.1 p.2 < S.mult :=
      target_lt (by have := S.mult_ge_two; omega) p.1 p.2
    have hsum := aperyOf_target_eq_sum (S := S) him hj heq
    rw [mem_XcapDN5]
    have hposr : 0 < aperyOf S (target S.mult p.1 p.2) := by
      rw [show target S.mult p.1 p.2 = (p.1 + p.2) % S.mult from rfl, hsum]
      have hpi := aperyOf_pos (S := S) him (by omega : p.1 ≠ 0)
      have hpj := aperyOf_pos (S := S) hj (by omega : p.2 ≠ 0)
      omega
    refine ⟨aperyOf_mem_apery (S := S) hrm, Nat.ne_of_gt hposr, ?_⟩
    refine ⟨aperyOf S p.1, aperyOf_mem_apery (S := S) him,
      aperyOf_ne_zero (S := S) him (by omega), ?_⟩
    refine ⟨aperyOf S p.2, aperyOf_mem_apery (S := S) hj,
      aperyOf_ne_zero (S := S) hj (by omega), ?_⟩
    rw [show target S.mult p.1 p.2 = (p.1 + p.2) % S.mult from rfl]
    exact hsum.symm
  · intro x hx
    rw [mem_XcapDN5] at hx
    rcases hx with ⟨hxa, hx0, y, hya, hy0, z, hza, hz0, hsum⟩
    obtain ⟨u, hu⟩ := (S.mem_apery_iff_exists_aperyRep).mp hya
    obtain ⟨v, hv⟩ := (S.mem_apery_iff_exists_aperyRep).mp hza
    have hyu : y = aperyOf S u.val := by
      rw [hu]
      unfold aperyOf
      rw [dite_eq_left u.isLt]
    have hzv : z = aperyOf S v.val := by
      rw [hv]
      unfold aperyOf
      rw [dite_eq_left v.isLt]
    have hu_ne : u.val ≠ 0 := by
      intro h0
      apply hy0
      rw [hu]
      have huf : u = ⟨0, S.mult_pos⟩ := Fin.ext h0
      rw [huf, S.aperyRep_zero]
    have hv_ne : v.val ≠ 0 := by
      intro h0
      apply hz0
      rw [hv]
      have hvf : v = ⟨0, S.mult_pos⟩ := Fin.ext h0
      rw [hvf, S.aperyRep_zero]
    let r : ℕ := x % S.mult
    have hrlt : r < S.mult := Nat.mod_lt _ S.mult_pos
    have hxeq := S.eq_aperyRep_of_mem_apery hxa
    have hxr : x = aperyOf S r := by
      rw [hxeq]
      unfold aperyOf
      rw [dite_eq_left hrlt]
    have hr_ne : r ≠ 0 := by
      intro h0
      apply hx0
      rw [hxr, h0, aperyOf_zero_eq_zero]
    have hr_mod : r = (u.val + v.val) % S.mult := by
      have hmod_sum : x % S.mult = (y + z) % S.mult := by rw [hsum]
      have hy_mod : y % S.mult = u.val := by
        rw [hyu]; exact aperyOf_mod (S := S) u.isLt
      have hz_mod : z % S.mult = v.val := by
        rw [hzv]; exact aperyOf_mod (S := S) v.isLt
      calc r = x % S.mult := rfl
        _ = (y + z) % S.mult := hmod_sum
        _ = (u.val + v.val) % S.mult := by
            rw [Nat.add_mod, hy_mod, hz_mod]
    have hsum' : aperyOf S ((u.val + v.val) % S.mult) =
        aperyOf S u.val + aperyOf S v.val := by
      rw [← hr_mod]
      rw [← hxr, ← hyu, ← hzv]
      exact hsum.symm
    have hv_mod_ne : (u.val + v.val) % S.mult ≠ 0 := by
      intro h0
      exact hr_ne (hr_mod.trans h0)
    have hk := kunz_eq_of_aperyOf_sum (S := S) u.isLt v.isLt hsum'
    have hu1 : 1 ≤ u.val := by omega
    have hv1 : 1 ≤ v.val := by omega
    have hex : ∃ p ∈ edgePairs S.mult (kunzOfNS S),
        target S.mult p.1 p.2 = r := by
      by_cases hle : u.val ≤ v.val
      · have hk_goal : kunzOfNS S ((u.val + v.val) % S.mult) =
            kunzOfNS S u.val + kunzOfNS S v.val + carry S.mult u.val v.val := by
          have hk' := hk
          rw [← hr_mod] at hk'
          rw [← hr_mod]
          simpa [carry] using hk'
        refine ⟨(u.val, v.val), ?_, ?_⟩
        · rw [mem_edgePairs]
          refine ⟨hu1, hle, v.isLt, ?_, ?_⟩
          · rw [target, ← hr_mod]; exact hr_ne
          · exact hk_goal
        · rw [target]; exact hr_mod.symm
      · have hle' : v.val ≤ u.val := by omega
        have hk_swap : kunzOfNS S ((v.val + u.val) % S.mult) =
            kunzOfNS S v.val + kunzOfNS S u.val + carry S.mult v.val u.val := by
          have hsum_comm : (v.val + u.val) % S.mult = (u.val + v.val) % S.mult := by
            rw [Nat.add_comm v.val u.val]
          have hcarry : (if S.mult ≤ u.val + v.val then 1 else 0) =
              (if S.mult ≤ v.val + u.val then 1 else 0) := by
            rw [Nat.add_comm v.val u.val]
          calc kunzOfNS S ((v.val + u.val) % S.mult)
              = kunzOfNS S ((u.val + v.val) % S.mult) := by rw [hsum_comm]
            _ = kunzOfNS S u.val + kunzOfNS S v.val +
                  (if S.mult ≤ u.val + v.val then 1 else 0) := hk
            _ = kunzOfNS S v.val + kunzOfNS S u.val +
                  (if S.mult ≤ v.val + u.val then 1 else 0) := by
                rw [hcarry]; omega
            _ = kunzOfNS S v.val + kunzOfNS S u.val +
                  carry S.mult v.val u.val := by rfl
        have hvu_mod : (v.val + u.val) % S.mult = r := by
          rw [Nat.add_comm v.val u.val]; exact hr_mod.symm
        refine ⟨(v.val, u.val), ?_, ?_⟩
        · rw [mem_edgePairs]
          refine ⟨hv1, hle', u.isLt, ?_, ?_⟩
          · rw [target]; rw [hvu_mod]; exact hr_ne
          · exact hk_swap
        · rw [target]; exact hvu_mod
    rcases hex with ⟨p, hp, hpr⟩
    rw [Finset.mem_image]
    refine ⟨r, ?_, hxr.symm⟩
    rw [mem_targetSet]
    exact ⟨p, hp, hpr⟩

lemma card_targetSet_kunzOfNS (S : NS) :
    D S.mult (kunzOfNS S) = (XcapDN5 S).card := by
  classical
  unfold D
  have hinj : Set.InjOn (aperyOf S) (targetSet S.mult (kunzOfNS S)) := by
    intro r1 hr1 r2 hr2 heq
    have h1 : r1 < S.mult := by
      have hr1' : r1 ∈ targetSet S.mult (kunzOfNS S) := Finset.mem_coe.mp hr1
      rw [mem_targetSet] at hr1'
      rcases hr1' with ⟨p, hp, rfl⟩
      exact target_lt (by have := S.mult_ge_two; omega) p.1 p.2
    have h2 : r2 < S.mult := by
      have hr2' : r2 ∈ targetSet S.mult (kunzOfNS S) := Finset.mem_coe.mp hr2
      rw [mem_targetSet] at hr2'
      rcases hr2' with ⟨p, hp, rfl⟩
      exact target_lt (by have := S.mult_ge_two; omega) p.1 p.2
    have := congrArg (fun x => x % S.mult) heq
    rwa [aperyOf_mod h1, aperyOf_mod h2] at this
  rw [← targetSet_kunzOfNS_image_eq S, Finset.card_image_of_injOn hinj]

/-! ## Matching-number agreement between the Apéry and residue graphs -/

/-- For nonzero residues `u ≤ v`, membership of `aperyRep u + aperyRep v` in
the Apéry set is equivalent to the tight Kunz edge `IsEdge`. -/
lemma aperyRep_sum_mem_iff_isEdge (S : NS) (u v : Fin S.mult)
    (hu0 : u.val ≠ 0) (hv0 : v.val ≠ 0) (hle : u.val ≤ v.val) :
    (S.aperyRep u + S.aperyRep v ∈ S.apery) ↔
      IsEdge S.mult (kunzOfNS S) u.val v.val := by
  let r : ℕ := (u.val + v.val) % S.mult
  have hrlt : r < S.mult := Nat.mod_lt _ S.mult_pos
  have hmod_sum : (S.aperyRep u + S.aperyRep v) % S.mult = r := by
    dsimp [r]
    rw [Nat.add_mod, S.aperyRep_mod u, S.aperyRep_mod v]
  have hsum_eq : (S.aperyRep u + S.aperyRep v ∈ S.apery) →
      S.aperyRep u + S.aperyRep v = S.aperyRep ⟨r, hrlt⟩ := by
    intro hmem
    have h := S.eq_aperyRep_of_mem_apery hmem
    have hfeq : (⟨(S.aperyRep u + S.aperyRep v) % S.mult,
        Nat.mod_lt _ S.mult_pos⟩ : Fin S.mult) = ⟨r, hrlt⟩ :=
      Fin.ext hmod_sum
    exact h.trans (congrArg S.aperyRep hfeq)
  constructor
  · intro hmem
    have hu1 : 1 ≤ u.val := by omega
    have hv1 : 1 ≤ v.val := by omega
    have hrne : r ≠ 0 := by
      intro hr0
      have hsum0 : S.aperyRep u + S.aperyRep v = 0 := by
        rw [hsum_eq hmem]
        have hf : (⟨r, hrlt⟩ : Fin S.mult) = ⟨0, S.mult_pos⟩ := Fin.ext hr0
        rw [hf, S.aperyRep_zero]
      have hpos : 0 < S.aperyRep u + S.aperyRep v := by
        have hge := S.aperyRep_ge_residue u
        omega
      omega
    have hsum' : aperyOf S ((u.val + v.val) % S.mult) =
        aperyOf S u.val + aperyOf S v.val := by
      rw [aperyOf_of_lt hrlt, aperyOf_of_lt u.isLt, aperyOf_of_lt v.isLt]
      exact (hsum_eq hmem).symm
    have hk := kunz_eq_of_aperyOf_sum (S := S) u.isLt v.isLt hsum'
    refine ⟨hu1, hle, v.isLt, ?_, ?_⟩
    · simpa [target, r] using hrne
    · simpa [target, carry, r] using hk
  · rintro ⟨hi1, hij, hj, hrne, heq⟩
    have hsum' : aperyOf S ((u.val + v.val) % S.mult) =
        aperyOf S u.val + aperyOf S v.val := by
      have heq' : kunzOfNS S ((u.val + v.val) % S.mult) =
          kunzOfNS S u.val + kunzOfNS S v.val +
            (if S.mult ≤ u.val + v.val then 1 else 0) := by
        simpa [target, carry] using heq
      exact aperyOf_target_eq_sum (S := S) u.isLt v.isLt heq'
    have hsum_eq' : S.aperyRep ⟨r, hrlt⟩ = S.aperyRep u + S.aperyRep v := by
      rw [aperyOf_of_lt hrlt, aperyOf_of_lt u.isLt, aperyOf_of_lt v.isLt] at hsum'
      exact hsum'
    rw [← hsum_eq']
    exact (S.mem_apery).mpr (S.aperyRep_apery _)

lemma adj_kunzOfNS_iff (S : NS) (u v : Fin S.mult) :
    Adj S.mult (kunzOfNS S) u v ↔ AdjNS S u v := by
  unfold Adj AdjNS
  constructor
  · rintro ⟨hlt, he⟩
    rcases he with ⟨hi1, hij, hj, hne, heq⟩
    have hu0 : u.val ≠ 0 := by omega
    have hv0 : v.val ≠ 0 := by omega
    exact ⟨hlt, hu0, hv0,
      (aperyRep_sum_mem_iff_isEdge S u v hu0 hv0 (le_of_lt hlt)).mpr
        ⟨hi1, hij, hj, hne, heq⟩⟩
  · rintro ⟨hlt, hu0, hv0, hmem⟩
    exact ⟨hlt, (aperyRep_sum_mem_iff_isEdge S u v hu0 hv0
      (le_of_lt hlt)).mp hmem⟩

lemma loop_kunzOfNS_iff (S : NS) (u : Fin S.mult) :
    Loop S.mult (kunzOfNS S) u ↔ LoopNS S u := by
  unfold Loop LoopNS
  constructor
  · intro he
    rcases he with ⟨hi1, hij, hj, hne, heq⟩
    have hu0 : u.val ≠ 0 := by omega
    exact ⟨hu0, (aperyRep_sum_mem_iff_isEdge S u u hu0 hu0 le_rfl).mpr
      ⟨hi1, hij, hj, hne, heq⟩⟩
  · rintro ⟨hu0, hmem⟩
    exact (aperyRep_sum_mem_iff_isEdge S u u hu0 hu0 le_rfl).mp hmem

/-- The capping-API matching number `v` of the Kunz vector of `S` equals the
residue-graph matching number `vmNS`. -/
lemma v_kunzOfNS_eq_vmNS (S : NS) :
    v S.mult (kunzOfNS S) = vmNS S := by
  classical
  unfold v vmNS
  exact vmLoopy_congr (fun u v => adj_kunzOfNS_iff S u v)
    (fun u => loop_kunzOfNS_iff S u)

/-! ## Agreement of `X ∩ D`, `e` and the Kunz model -/

lemma XcapDN5_eq_XcapD (S : NS) : XcapDN5 S = Paper32.XcapD S := by
  ext x
  rw [mem_XcapDN5, Paper32.mem_XcapD]
  constructor
  · rintro ⟨hxa, hx0, y, hya, hy0, z, hza, hz0, hsum⟩
    have hxX : x ∈ Paper32.Xap S :=
      (Paper32.mem_Xap S).mpr ⟨hxa, hx0⟩
    have hyS : y ∈ S := ((S.mem_apery).mp hya).1
    have hzS : z ∈ S := ((S.mem_apery).mp hza).1
    have hypos : 0 < y := Nat.pos_of_ne_zero hy0
    have hzpos : 0 < z := Nat.pos_of_ne_zero hz0
    exact ⟨hxX, y, z, hyS, hzS, hypos, hzpos, hsum.symm⟩
  · rintro ⟨hxX, y, z, hy, hz, hypos, hzpos, hsum⟩
    have hsub := Paper32.mem_XcapD_iff_exists_X (S := S) (x := x)
    have hxcap : x ∈ Paper32.XcapD S :=
      (Paper32.mem_XcapD S).mpr
        ⟨hxX, ⟨y, z, hy, hz, hypos, hzpos, hsum⟩⟩
    obtain ⟨_, a, b, haX, hbX, hab⟩ := hsub.mp hxcap
    have ha := (Paper32.mem_Xap S).mp haX
    have hb := (Paper32.mem_Xap S).mp hbX
    obtain ⟨hxap, hx0⟩ := (Paper32.mem_Xap S).mp hxX
    exact ⟨hxap, hx0, a, ha.1, ha.2, b, hb.1, hb.2, hab.symm⟩

lemma e_kunzOfNS_eq_embeddingDim (S : NS) :
    e S.mult (kunzOfNS S) = S.embeddingDim := by
  unfold e
  have hD := card_targetSet_kunzOfNS S
  rw [hD, XcapDN5_eq_XcapD]
  have hcard := Paper32.XcapD_card S
  have hle := Paper32.embeddingDim_le_mult S
  rw [hcard]
  exact Nat.sub_sub_self hle

/-- Every special numerical semigroup yields a Kunz model. -/
theorem kunzModel_exists (S : NS) (hρ : S.rho = 0) :
    ∃ q k, KunzModel S q k := by
  refine ⟨S.q, kunzOfNS S, ?_⟩
  exact ⟨hρ, rfl, kunzOfNS_valid S hρ, card_targetSet_kunzOfNS S,
    e_kunzOfNS_eq_embeddingDim S, v_kunzOfNS_eq_vmNS S⟩

/-! ## Unconditional descent reduction -/

/-- `cor:descent-reduction` without the explicit `KunzModel` hypothesis: if
every terminal special Kunz vector has nonnegative margin, then every special
numerical semigroup satisfies `e · vm ≥ 2|X ∩ D|`. -/
theorem cor_descent_reduction
    (hTerm : ∀ (m q : ℕ) (k : ℕ → ℕ), IsTerminal m q k → 0 ≤ M m k)
    (S : NS) (hρ : S.rho = 0) :
    (S.embeddingDim : ℤ) * (vmNS S : ℤ) ≥
      2 * ((XcapDN5 S).card : ℤ) := by
  obtain ⟨q, k, hmodel⟩ := kunzModel_exists S hρ
  have hMmodel : M S.mult k =
      (S.embeddingDim : ℤ) * (vmNS S : ℤ) -
        2 * ((XcapDN5 S).card : ℤ) := by
    unfold M
    rw [hmodel.e_eq, hmodel.v_eq, hmodel.D_eq]
  have hqeq : q = S.q := hmodel.q_eq
  have hMk : 0 ≤ M S.mult k := by
    by_cases hq1 : S.q = 1
    · have hq1' : q = 1 := by omega
      rw [M_eq_zero_of_depth_one hmodel.valid hq1']
    · have hq2 : 2 ≤ q := by
        have hqpos := S.q_pos
        omega
      obtain ⟨q', k', hk', hterm', hreach', hM'⟩ :=
        thm_descent hmodel.valid hq2
      exact le_trans (hTerm S.mult q' k' hterm') hM'
  rw [hMmodel] at hMk
  linarith

end Paper32Bridge
end NumericalSemigroup
