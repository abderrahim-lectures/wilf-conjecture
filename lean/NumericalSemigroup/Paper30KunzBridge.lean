import NumericalSemigroup.Basic
import NumericalSemigroup.Paper28Foundation
import NumericalSemigroup.Paper30CensusData
import NumericalSemigroup.Paper30KunzBase

open scoped BigOperators

namespace NumericalSemigroup
namespace Paper30
namespace CensusData

/-! ## Kunz coordinates and coverage counting -/

/-- Kunz coordinate of `S` at residue `i` (zero outside `i < m`). -/
noncomputable def kunzOf (S : NS) (i : Nat) : Nat :=
  if h : i < S.mult then S.kunzCoord ⟨i, h⟩ else 0

lemma kunzOf_eq (S : NS) {i : Nat} (h : i < S.mult) :
    kunzOf S i = S.kunzCoord ⟨i, h⟩ := by
  unfold kunzOf; rw [dite_eq_left h]

lemma aperyRep_eq_residue_add_mul_kunzOf (S : NS) {i : Nat} (h : i < S.mult) :
    S.aperyRep ⟨i, h⟩ = i + S.mult * kunzOf S i := by
  rw [kunzOf_eq S h]
  exact S.aperyRep_eq_residue_add_mul_kunz ⟨i, h⟩

/-- Semigroup membership in terms of Kunz coordinates:
`n ∈ S ↔ x_{n mod m} ≤ n / m`. -/
lemma mem_iff_kunz_le (S : NS) (n : Nat) :
    n ∈ S ↔ kunzOf S (n % S.mult) ≤ n / S.mult := by
  have hm := S.mult_pos
  let r : Fin S.mult := ⟨n % S.mult, Nat.mod_lt n hm⟩
  have hk : S.kunzCoord r = kunzOf S (n % S.mult) := by
    unfold kunzOf
    rw [dite_eq_left (Nat.mod_lt n hm)]
  have hrep : S.aperyRep r = n % S.mult + S.mult * kunzOf S (n % S.mult) := by
    have h := S.aperyRep_eq_residue_add_mul_kunz r
    rw [hk] at h
    exact h
  have hmem : n ∈ S ↔ S.aperyRep r ≤ n := by
    simpa [r] using (S.mem_iff_aperyRep_le (n := n))
  rw [hmem, hrep]
  have hdecomp : n % S.mult + S.mult * (n / S.mult) = n :=
    Nat.mod_add_div n S.mult
  have hstep : (n % S.mult + S.mult * kunzOf S (n % S.mult) ≤ n) ↔
      (S.mult * kunzOf S (n % S.mult) ≤ S.mult * (n / S.mult)) := by
    constructor
    · intro hle
      have hle' : n % S.mult + S.mult * kunzOf S (n % S.mult) ≤
          n % S.mult + S.mult * (n / S.mult) := by
        calc n % S.mult + S.mult * kunzOf S (n % S.mult) ≤ n := hle
          _ = n % S.mult + S.mult * (n / S.mult) := hdecomp.symm
      exact Nat.le_of_add_le_add_left hle'
    · intro hle
      calc n % S.mult + S.mult * kunzOf S (n % S.mult)
          ≤ n % S.mult + S.mult * (n / S.mult) :=
            Nat.add_le_add_left hle (n % S.mult)
        _ = n := hdecomp
  rw [hstep]
  constructor
  · intro hle
    exact Nat.le_of_mul_le_mul_left hle hm
  · intro hx
    exact Nat.mul_le_mul_left S.mult hx


/-- Gap set as the disjoint union over residues `r < m` of the `x_r` numbers
`r, r+m, ..., r+m(x_r-1)`. -/
lemma gapsFinset_eq_biUnion_kunz (S : NS) :
    S.gapsFinset = (Finset.univ : Finset (Fin S.mult)).biUnion
      (fun r => (Finset.range (S.kunzCoord r)).image
        (fun k => r.1 + S.mult * k)) := by
  classical
  ext n
  rw [S.mem_gapsFinset]
  constructor
  · intro hnS
    have hnS' : ¬ n ∈ S := hnS
    have hnot := (mem_iff_kunz_le S n).not.mp hnS'
    have hklt : n / S.mult < S.kunzCoord ⟨n % S.mult, Nat.mod_lt n S.mult_pos⟩ := by
      have hk : kunzOf S (n % S.mult) =
          S.kunzCoord ⟨n % S.mult, Nat.mod_lt n S.mult_pos⟩ := by
        unfold kunzOf; rw [dite_eq_left (Nat.mod_lt n S.mult_pos)]
      rw [hk] at hnot
      omega
    refine Finset.mem_biUnion.mpr ⟨⟨n % S.mult, Nat.mod_lt n S.mult_pos⟩,
      Finset.mem_univ _, ?_⟩
    refine Finset.mem_image.mpr ⟨n / S.mult, Finset.mem_range.mpr hklt, ?_⟩
    exact Nat.mod_add_div n S.mult
  · intro hn
    rcases Finset.mem_biUnion.mp hn with ⟨r, -, hnr⟩
    rcases Finset.mem_image.mp hnr with ⟨k, hk, rfl⟩
    have hklt : k < S.kunzCoord r := Finset.mem_range.mp hk
    have hmod : (r.1 + S.mult * k) % S.mult = r.1 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.2]
    have hdiv : (r.1 + S.mult * k) / S.mult = k := by
      rw [Nat.add_mul_div_left _ _ S.mult_pos, Nat.div_eq_of_lt r.2, zero_add]
    rw [mem_iff_kunz_le S]
    have hkz : kunzOf S ((r.1 + S.mult * k) % S.mult) = S.kunzCoord r := by
      rw [hmod]
      unfold kunzOf
      rw [dite_eq_left r.2]
    rw [hkz, hdiv]
    omega

/-- The genus is the sum of the Kunz coordinates. -/
theorem genus_eq_sum_kunz (S : NS) :
    S.genus = ∑ r : Fin S.mult, S.kunzCoord r := by
  classical
  unfold NS.genus
  rw [gapsFinset_eq_biUnion_kunz S]
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro r _
    have hinj : Set.InjOn (fun k => r.1 + S.mult * k)
        (↑(Finset.range (S.kunzCoord r)) : Set Nat) := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_range] at ha hb
      simp only at hab
      have h : S.mult * a = S.mult * b := by omega
      exact Nat.mul_left_cancel S.mult_pos h
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  · intro r _ s _ hrs
    change Disjoint
      ((Finset.range (S.kunzCoord r)).image (fun k => r.1 + S.mult * k))
      ((Finset.range (S.kunzCoord s)).image (fun k => s.1 + S.mult * k))
    rw [Finset.disjoint_left]
    intro n hnr hns
    rcases Finset.mem_image.mp hnr with ⟨k, -, rfl⟩
    rcases Finset.mem_image.mp hns with ⟨l, -, hls⟩
    have hmod1 : (r.1 + S.mult * k) % S.mult = r.1 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.2]
    have hmod2 : (r.1 + S.mult * k) % S.mult = s.1 := by
      rw [← hls, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s.2]
    exact hrs (Fin.ext (hmod1.symm.trans hmod2))

lemma genus_eq_sum_kunz_range (S : NS) :
    S.genus = ∑ i ∈ Finset.range S.mult, kunzOf S i := by
  rw [genus_eq_sum_kunz S]
  rw [← Fin.sum_univ_eq_sum_range (fun i => kunzOf S i) S.mult]
  apply Finset.sum_congr rfl
  intro r _
  exact (kunzOf_eq S r.2).symm


/-! ## Four-bit packing of Kunz coordinates -/

/-- Little-endian base-16 packing of the first `k` values of `f`. -/
def packFun (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => packFun f k + f k * 16 ^ k

lemma packFun_lt (f : Nat → Nat) (hf : ∀ i, f i < 16) :
    ∀ k, packFun f k < 16 ^ k := by
  intro k
  induction k with
  | zero => simp [packFun]
  | succ k ih =>
      rw [packFun]
      have hpow : 0 < 16 ^ k := pow_pos (by norm_num) k
      have hf15 : f k ≤ 15 := by have := hf k; omega
      have hmul : f k * 16 ^ k ≤ 15 * 16 ^ k :=
        Nat.mul_le_mul_right (16 ^ k) hf15
      rw [pow_succ]
      omega

lemma packFun_digit (f : Nat → Nat) (hf : ∀ i, f i < 16) :
    ∀ {i k : Nat}, i < k → (packFun f k / 16 ^ i) % 16 = f i := by
  intro i k
  induction k with
  | zero => intro hi; omega
  | succ k ih =>
      intro hi
      rw [packFun]
      by_cases hik : i = k
      · subst hik
        have hpos : 0 < 16 ^ i := pow_pos (by norm_num) i
        have hlt := packFun_lt f hf i
        rw [Nat.mul_comm (f i) (16 ^ i)]
        rw [Nat.add_mul_div_left (packFun f i) (f i) hpos]
        rw [Nat.div_eq_of_lt hlt, zero_add]
        exact Nat.mod_eq_of_lt (hf i)
      · have hik' : i < k := by omega
        have hpow : 16 ^ k = 16 ^ i * 16 ^ (k - i) := by
          rw [← pow_add]
          congr 1
          omega
        have hpos : 0 < 16 ^ i := pow_pos (by norm_num) i
        have hterm : f k * 16 ^ k = 16 ^ i * (f k * 16 ^ (k - i)) := by
          rw [hpow]
          ring
        rw [hterm]
        rw [Nat.add_mul_div_left (packFun f k) (f k * 16 ^ (k - i)) hpos]
        have hki : 1 ≤ k - i := by omega
        obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k - i ≠ 0)
        have hz : f k * 16 ^ (k - i) = 16 * (f k * 16 ^ d) := by
          rw [hd, pow_succ]
          ring
        rw [hz, Nat.add_mul_mod_self_left]
        exact ih hik'

lemma two_pow_four_mul (i : Nat) : 2 ^ (4 * i) = 16 ^ i := by
  rw [show (4 * i) = 4 * i from rfl, pow_mul]
  norm_num

lemma xget_packFun (f : Nat → Nat) (hf : ∀ i, f i < 16) {i k : Nat} (hi : i < k) :
    xget (packFun f k) i = f i := by
  unfold xget
  rw [Nat.shiftRight_eq_div_pow]
  have h15 : (15 : Nat) = 2 ^ 4 - 1 := by norm_num
  rw [h15, Nat.and_two_pow_sub_one_eq_mod]
  rw [two_pow_four_mul]
  exact packFun_digit f hf hi


/-- Packed Kunz code of `S`. -/
noncomputable def kunzCode (S : NS) : Nat :=
  packFun (kunzOf S) S.mult

lemma kunzOf_le_genus (S : NS) (i : Nat) : kunzOf S i ≤ S.genus := by
  by_cases hi : i < S.mult
  · rw [genus_eq_sum_kunz_range S]
    have hmem : i ∈ Finset.range S.mult := Finset.mem_range.mpr hi
    apply Finset.single_le_sum
    · intro j _; unfold kunzOf; split_ifs <;> omega
    · exact hmem
  · unfold kunzOf
    rw [dite_eq_right (by omega : ¬ i < S.mult)]
    omega

lemma kunzOf_lt_16_of_genus_le (S : NS) (hg : S.genus ≤ 13) (i : Nat) :
    kunzOf S i < 16 := by
  have := kunzOf_le_genus S i
  omega

lemma xget_kunzCode (S : NS) (hg : S.genus ≤ 13) {i : Nat} (hi : i < S.mult) :
    xget (kunzCode S) i = kunzOf S i := by
  unfold kunzCode
  apply xget_packFun _ (fun j => kunzOf_lt_16_of_genus_le S hg j) hi

lemma wv_kunzCode (S : NS) (hg : S.genus ≤ 13) {r : Nat} (hr : r < S.mult) :
    wv S.mult (kunzCode S) r = S.aperyRep ⟨r, hr⟩ := by
  unfold wv
  rw [xget_kunzCode S hg hr, kunzOf_eq S hr]
  exact (S.aperyRep_eq_residue_add_mul_kunz ⟨r, hr⟩).symm


/-! ## Maximum of the Apéry representatives -/

/-- `M f n` is the foldl max of `f 0,...,f(n-1)`, starting at `0`. -/
def M (f : Nat → Nat) (n : Nat) : Nat :=
  (List.range n).foldl (fun acc i => max acc (f i)) 0

lemma le_M (f : Nat → Nat) : ∀ {n r : Nat}, r < n → f r ≤ M f n := by
  intro n
  induction n with
  | zero => intro r hr; omega
  | succ n ih =>
      intro r hr
      rw [show n + 1 = n + 1 from rfl]
      unfold M at *
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl]
      by_cases hrn : r < n
      · have h1 := ih hrn
        exact le_trans h1 (le_max_left _ _)
      · have hrne : r = n := by omega
        subst hrne
        exact le_max_right _ _

lemma M_succ (f : Nat → Nat) (n : Nat) :
    M f (n + 1) = max (M f n) (f n) := by
  unfold M
  rw [List.range_succ, List.foldl_append]
  simp only [List.foldl]

lemma exists_eq_M (f : Nat → Nat) : ∀ {n : Nat}, 0 < n → ∃ r < n, M f n = f r := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
      intro _
      rw [M_succ]
      by_cases h : f n ≤ M f n
      · have hmax : max (M f n) (f n) = M f n := max_eq_left h
        rw [hmax]
        rcases Nat.eq_zero_or_pos n with hn0 | hnpos
        · subst hn0
          refine ⟨0, by omega, ?_⟩
          unfold M
          simp only [List.range_zero, List.foldl_nil]
          unfold M at h
          simp only [List.range_zero, List.foldl_nil] at h
          omega
        · rcases ih hnpos with ⟨r, hr, heq⟩
          exact ⟨r, by omega, heq⟩
      · have hmax : max (M f n) (f n) = f n := by
          apply max_eq_right
          omega
        rw [hmax]
        exact ⟨n, by omega, rfl⟩

lemma maxW_eq_M_kunzCode (S : NS) (hg : S.genus ≤ 13) :
    maxW S.mult (kunzCode S) =
      M (fun r => S.aperyRep ⟨r % S.mult, Nat.mod_lt r S.mult_pos⟩) S.mult := by
  unfold maxW M
  let f : Nat → Nat := fun r => S.aperyRep ⟨r % S.mult, Nat.mod_lt r S.mult_pos⟩
  have hfold : ∀ (l : List Nat) (acc : Nat),
      (∀ r ∈ l, wv S.mult (kunzCode S) r = f r) →
        l.foldl (fun acc i => max acc (wv S.mult (kunzCode S) i)) acc =
          l.foldl (fun acc i => max acc (f i)) acc := by
    intro l
    induction l with
    | nil => intro acc _; rfl
    | cons a t ih =>
        intro acc h
        simp only [List.foldl_cons]
        rw [h a (List.mem_cons_self ..)]
        exact ih (max acc (f a)) (fun r hr => h r (List.mem_cons_of_mem a hr))
  apply hfold
  intro r hr
  have hrm : r < S.mult := List.mem_range.mp hr
  rw [wv_kunzCode S hg hrm]
  show S.aperyRep ⟨r, hrm⟩ = S.aperyRep ⟨r % S.mult, Nat.mod_lt r S.mult_pos⟩
  congr 1
  exact Fin.ext (Nat.mod_eq_of_lt hrm).symm

lemma maxW_kunzCode (S : NS) (hg : S.genus ≤ 13) :
    maxW S.mult (kunzCode S) = S.frob + S.mult := by
  rw [maxW_eq_M_kunzCode S hg]
  let f : Nat → Nat := fun r => S.aperyRep ⟨r % S.mult, Nat.mod_lt r S.mult_pos⟩
  apply le_antisymm
  · rcases exists_eq_M f S.mult_pos with ⟨r, hr, heq⟩
    rw [heq]
    have hap : f r ∈ S.apery := by
      unfold f
      exact (S.mem_apery).2 (S.aperyRep_apery ⟨r % S.mult, Nat.mod_lt r S.mult_pos⟩)
    exact S.apery_le_frob_add_mult hap
  · have hmem : S.frob + S.mult ∈ S.apery := S.frob_add_mult_apery
    rcases S.mem_apery_iff_exists_aperyRep.mp hmem with ⟨r, hr⟩
    have hle := le_M f r.2
    have hfr : f r.1 = S.frob + S.mult := by
      unfold f
      have hidx : (⟨r.1 % S.mult, Nat.mod_lt r.1 S.mult_pos⟩ : Fin S.mult) = r := by
        apply Fin.ext
        exact Nat.mod_eq_of_lt r.2
      rw [hidx]
      exact hr.symm
    rw [hfr] at hle
    exact hle

lemma cExpr_kunzCode (S : NS) (hg : S.genus ≤ 13) :
    maxW S.mult (kunzCode S) - S.mult + 1 = S.conductor := by
  rw [maxW_kunzCode S hg]
  unfold NS.conductor
  have hm := S.mult_pos
  omega

lemma c_kunzCode (S : NS) (hg : S.genus ≤ 13) :
    (statsFromKunz S.mult (kunzCode S)).c = S.conductor := by
  change maxW S.mult (kunzCode S) - S.mult + 1 = S.conductor
  exact cExpr_kunzCode S hg

lemma q_kunzCode (S : NS) (hg : S.genus ≤ 13) :
    (statsFromKunz S.mult (kunzCode S)).q = S.q := by
  change ((maxW S.mult (kunzCode S) - S.mult + 1) + S.mult - 1) / S.mult =
    (S.conductor + S.mult - 1) / S.mult
  rw [cExpr_kunzCode S hg]

lemma rho_kunzCode (S : NS) (hg : S.genus ≤ 13) :
    (statsFromKunz S.mult (kunzCode S)).rho = S.rho := by
  change ((maxW S.mult (kunzCode S) - S.mult + 1) + S.mult - 1) / S.mult * S.mult -
      (maxW S.mult (kunzCode S) - S.mult + 1) =
    S.q * S.mult - S.conductor
  rw [cExpr_kunzCode S hg]
  rfl


/-! ## Bit masks for Apéry primitive tests -/

lemma shift_and_one_eq_testBit (mask k : Nat) :
    (((mask >>> k) &&& 1) == 1) = mask.testBit k := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  have hand : (mask / 2 ^ k &&& 1) = (mask / 2 ^ k) % 2 := by
    simpa using Nat.and_two_pow_sub_one_eq_mod (mask / 2 ^ k) 1
  rw [hand]
  have hmod := Nat.mod_lt (mask / 2 ^ k) (by norm_num : 0 < 2)
  have hcases : (mask / 2 ^ k) % 2 = 0 ∨ (mask / 2 ^ k) % 2 = 1 := by omega
  rcases hcases with h0 | h1
  · simp [h0]
  · simp [h1]

lemma foldl_or_bit (f : Nat → Nat) (l : List Nat) (acc j : Nat) :
    (l.foldl (fun acc i => acc ||| (1 <<< f i)) acc).testBit j =
      (acc.testBit j || l.any (fun i => decide (f i = j))) := by
  induction l generalizing acc with
  | nil => simp
  | cons a t ih =>
      simp only [List.foldl_cons, List.any_cons]
      rw [ih]
      rw [Nat.testBit_or]
      rw [Nat.one_shiftLeft, Nat.testBit_two_pow]
      -- bool algebra
      by_cases hacc : acc.testBit j <;> by_cases hfa : f a = j <;>
        by_cases hany : t.any (fun i => decide (f i = j)) <;> simp [hacc, hfa, hany]

lemma apMask_testBit (m code j : Nat) :
    (apMask m code).testBit j = true ↔
      ∃ i ∈ Finset.Icc 1 (m - 1), wv m code i = j := by
  unfold apMask
  let f : Nat → Nat := fun i0 => wv m code (i0 + 1)
  have h := foldl_or_bit f (List.range (m - 1)) 0 j
  -- rewrite the fold to use f
  have hfold : (List.range (m - 1)).foldl
      (fun acc i0 => acc ||| (1 <<< wv m code (i0 + 1))) 0 =
      (List.range (m - 1)).foldl
        (fun acc i0 => acc ||| (1 <<< f i0)) 0 := rfl
  rw [hfold, h]
  simp only [Nat.zero_testBit, Bool.false_or, List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨i0, hi0, hdec⟩
    refine ⟨i0 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    simpa [f] using of_decide_eq_true hdec
  · rintro ⟨i, hi, hwij⟩
    rcases Finset.mem_Icc.mp hi with ⟨hi1, him⟩
    refine ⟨i - 1, by omega, ?_⟩
    have hsucc : i - 1 + 1 = i := by omega
    simp [f, hsucc, hwij]


lemma aperyRep_pos_of_pos_residue (S : NS) (r : Fin S.mult) (hr : r.1 ≠ 0) :
    0 < S.aperyRep r := by
  by_contra h
  have h0 : S.aperyRep r = 0 := by omega
  have hmod := S.aperyRep_mod r
  rw [h0] at hmod
  simp at hmod
  exact hr hmod.symm

lemma mem_eq_aperyRep_add_mul (S : NS) {y : Nat} (hy : y ∈ S) :
    ∃ k : Nat, y = S.aperyRep ⟨y % S.mult, Nat.mod_lt y S.mult_pos⟩ +
      S.mult * k := by
  let r : Fin S.mult := ⟨y % S.mult, Nat.mod_lt y S.mult_pos⟩
  have hle : kunzOf S (y % S.mult) ≤ y / S.mult :=
    (mem_iff_kunz_le S y).mp hy
  have hap : S.aperyRep r = y % S.mult + S.mult * kunzOf S (y % S.mult) := by
    have h := S.aperyRep_eq_residue_add_mul_kunz r
    have hk : S.kunzCoord r = kunzOf S (y % S.mult) := by
      unfold kunzOf; rw [dite_eq_left (Nat.mod_lt y S.mult_pos)]
    rw [hk] at h
    exact h
  refine ⟨y / S.mult - kunzOf S (y % S.mult), ?_⟩
  have hmq : S.mult * (y / S.mult) =
      S.mult * kunzOf S (y % S.mult) +
        S.mult * (y / S.mult - kunzOf S (y % S.mult)) := by
    have hqeq : y / S.mult = kunzOf S (y % S.mult) +
        (y / S.mult - kunzOf S (y % S.mult)) :=
      (Nat.add_sub_cancel' hle).symm
    calc S.mult * (y / S.mult)
        = S.mult * (kunzOf S (y % S.mult) +
            (y / S.mult - kunzOf S (y % S.mult))) :=
          congrArg (fun t => S.mult * t) hqeq
      _ = S.mult * kunzOf S (y % S.mult) +
            S.mult * (y / S.mult - kunzOf S (y % S.mult)) := Nat.mul_add _ _ _
  calc y = y % S.mult + S.mult * (y / S.mult) :=
        (Nat.mod_add_div y S.mult).symm
    _ = y % S.mult + (S.mult * kunzOf S (y % S.mult) +
          S.mult * (y / S.mult - kunzOf S (y % S.mult))) := by rw [hmq]
    _ = (y % S.mult + S.mult * kunzOf S (y % S.mult)) +
          S.mult * (y / S.mult - kunzOf S (y % S.mult)) := by omega
    _ = S.aperyRep r + S.mult * (y / S.mult - kunzOf S (y % S.mult)) := by
        rw [hap]

lemma isPrimitive_aperyRep_iff (S : NS) (r : Fin S.mult) (hr : r.1 ≠ 0) :
    S.IsPrimitive (S.aperyRep r) ↔
      ¬ ∃ i j : Fin S.mult, i.1 ≠ 0 ∧ j.1 ≠ 0 ∧
        S.aperyRep i + S.aperyRep j = S.aperyRep r := by
  constructor
  · intro hprim hsplit
    rcases hsplit with ⟨i, j, hi0, hj0, hsum⟩
    have hpi := S.aperyRep_spec i
    have hpj := S.aperyRep_spec j
    have hipos := aperyRep_pos_of_pos_residue S i hi0
    have hjpos := aperyRep_pos_of_pos_residue S j hj0
    exact hprim.2.2 (S.aperyRep i) (S.aperyRep j) hpi.1 hpj.1 hipos hjpos hsum.symm
  · intro hnosplit
    refine ⟨(S.aperyRep_spec r).1,
      aperyRep_pos_of_pos_residue S r hr, ?_⟩
    intro y z hy hz hypos hzpos hyz
    let i : Fin S.mult := ⟨y % S.mult, Nat.mod_lt y S.mult_pos⟩
    let j : Fin S.mult := ⟨z % S.mult, Nat.mod_lt z S.mult_pos⟩
    rcases mem_eq_aperyRep_add_mul S hy with ⟨k, hk⟩
    rcases mem_eq_aperyRep_add_mul S hz with ⟨l, hl⟩
    have hki : y = S.aperyRep i + S.mult * k := hk
    have hkj : z = S.aperyRep j + S.mult * l := hl
    have hsum_mem : S.aperyRep i + S.aperyRep j ∈ S :=
      S.add_mem (S.aperyRep_spec i).1 (S.aperyRep_spec j).1
    have hmod : (S.aperyRep i + S.aperyRep j) % S.mult = r.1 := by
      calc (S.aperyRep i + S.aperyRep j) % S.mult
          = ((y % S.mult) + (z % S.mult)) % S.mult := by
              rw [Nat.add_mod, S.aperyRep_mod i, S.aperyRep_mod j]
          _ = (y + z) % S.mult := (Nat.add_mod y z S.mult).symm
          _ = S.aperyRep r % S.mult := by rw [hyz.symm]
          _ = r.1 := S.aperyRep_mod r
    have hle_min : S.aperyRep r ≤ S.aperyRep i + S.aperyRep j :=
      S.aperyRep_le r hsum_mem hmod
    have hle_sum : S.aperyRep i + S.aperyRep j ≤ S.aperyRep r := by
      calc S.aperyRep i + S.aperyRep j
          ≤ (S.aperyRep i + S.mult * k) + (S.aperyRep j + S.mult * l) := by omega
        _ = y + z := by rw [hki, hkj]
        _ = S.aperyRep r := hyz.symm
    have heq : S.aperyRep i + S.aperyRep j = S.aperyRep r :=
      Nat.le_antisymm hle_sum hle_min
    have hkl_term : S.aperyRep r =
        (S.aperyRep i + S.aperyRep j) + S.mult * (k + l) := by
      calc S.aperyRep r = y + z := hyz
        _ = (S.aperyRep i + S.mult * k) + (S.aperyRep j + S.mult * l) := by rw [hki, hkj]
        _ = (S.aperyRep i + S.aperyRep j) + S.mult * (k + l) := by
            rw [Nat.mul_add]; omega
    have hzero : S.mult * (k + l) = 0 := by
      have hc : (S.aperyRep i + S.aperyRep j) + S.mult * (k + l) =
          (S.aperyRep i + S.aperyRep j) + 0 := by
        calc (S.aperyRep i + S.aperyRep j) + S.mult * (k + l)
            = S.aperyRep r := hkl_term.symm
          _ = S.aperyRep i + S.aperyRep j := heq.symm
          _ = (S.aperyRep i + S.aperyRep j) + 0 := (Nat.add_zero _).symm
      exact Nat.add_left_cancel hc
    have hkl : k = 0 ∧ l = 0 := by
      have hsum0 : k + l = 0 := by
        rcases Nat.mul_eq_zero.mp hzero with hm0 | hkl0
        · exact absurd hm0 (Nat.ne_of_gt S.mult_pos)
        · exact hkl0
      omega
    have hiy : S.aperyRep i = y := by
      change S.aperyRep ⟨y % S.mult, Nat.mod_lt y S.mult_pos⟩ = y
      conv_rhs => rw [hk, hkl.1, Nat.mul_zero, add_zero]
    have hjz : S.aperyRep j = z := by
      change S.aperyRep ⟨z % S.mult, Nat.mod_lt z S.mult_pos⟩ = z
      conv_rhs => rw [hl, hkl.2, Nat.mul_zero, add_zero]
    have hi0 : i.1 ≠ 0 := by
      intro h0
      have : i = ⟨0, S.mult_pos⟩ := Fin.ext h0
      have hzeroRep : S.aperyRep i = 0 := by rw [this, S.aperyRep_zero]
      rw [hiy] at hzeroRep
      omega
    have hj0 : j.1 ≠ 0 := by
      intro h0
      have : j = ⟨0, S.mult_pos⟩ := Fin.ext h0
      have hzeroRep : S.aperyRep j = 0 := by rw [this, S.aperyRep_zero]
      rw [hjz] at hzeroRep
      omega
    exact hnosplit ⟨i, j, hi0, hj0, by rw [hiy, hjz, hyz.symm]⟩


lemma primAt_iff_no_split (m code r : Nat)
    (hpos : ∀ i ∈ Finset.Icc 1 (m - 1), 0 < wv m code i)
    (hr : r ∈ Finset.Icc 1 (m - 1)) :
    primAt m code (apMask m code) r = true ↔
      ¬ ∃ i j, i ∈ Finset.Icc 1 (m - 1) ∧ j ∈ Finset.Icc 1 (m - 1) ∧
        wv m code i + wv m code j = wv m code r := by
  have hbad : (List.range (m - 1)).any (fun i0 =>
      let i := i0 + 1
      let wr := wv m code r
      let wi := wv m code i
      if wi < wr then decide (((apMask m code >>> (wr - wi)) &&& 1) == 1)
      else false) = true ↔
      ∃ i ∈ Finset.Icc 1 (m - 1), wv m code i < wv m code r ∧
        (apMask m code).testBit (wv m code r - wv m code i) = true := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨i0, hi0, htrue⟩
      have hi0' : i0 < m - 1 := List.mem_range.mp hi0
      refine ⟨i0 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      dsimp only at htrue
      by_cases hlt : wv m code (i0 + 1) < wv m code r
      · rw [if_pos hlt] at htrue
        rw [shift_and_one_eq_testBit] at htrue
        exact ⟨hlt, htrue⟩
      · rw [if_neg hlt] at htrue
        exact absurd htrue (by simp)
    · rintro ⟨i, hi, hlt, hbit⟩
      rcases Finset.mem_Icc.mp hi with ⟨hi1, him⟩
      refine ⟨i - 1, Finset.mem_range.mpr (by omega), ?_⟩
      have hsucc : i - 1 + 1 = i := by omega
      dsimp only
      rw [hsucc]
      rw [if_pos hlt, shift_and_one_eq_testBit]
      exact hbit
  have hnot : primAt m code (apMask m code) r = true ↔
      ¬ (List.range (m - 1)).any (fun i0 =>
        let i := i0 + 1
        let wr := wv m code r
        let wi := wv m code i
        if wi < wr then decide (((apMask m code >>> (wr - wi)) &&& 1) == 1)
        else false) = true := by
    simp [primAt]
  rw [hnot, hbad]
  constructor
  · intro hno hsplit
    rcases hsplit with ⟨i, j, hi, hj, hsum⟩
    apply hno
    refine ⟨i, hi, ?_, ?_⟩
    · have hjpos : 0 < wv m code j := hpos j hj
      omega
    · have hdiff : wv m code r - wv m code i = wv m code j := by
        have := hpos j hj
        omega
      rw [hdiff]
      exact (apMask_testBit m code (wv m code j)).mpr ⟨j, hj, rfl⟩
  · intro hno hsplit
    obtain ⟨i, hi, hlt, hbit⟩ := hsplit
    have hiff := (apMask_testBit m code (wv m code r - wv m code i)).mp hbit
    rcases hiff with ⟨j, hj, hjEq⟩
    apply hno
    refine ⟨i, j, hi, hj, ?_⟩
    omega

lemma noSplit_nat_iff_fin (S : NS) (hg : S.genus ≤ 13) (r : Fin S.mult) :
    (¬ ∃ i j, i ∈ Finset.Icc 1 (S.mult - 1) ∧
        j ∈ Finset.Icc 1 (S.mult - 1) ∧
        wv S.mult (kunzCode S) i + wv S.mult (kunzCode S) j =
          wv S.mult (kunzCode S) r.1) ↔
      ¬ ∃ i j : Fin S.mult, i.1 ≠ 0 ∧ j.1 ≠ 0 ∧
        S.aperyRep i + S.aperyRep j = S.aperyRep r := by
  constructor
  · intro hno hsplit
    rcases hsplit with ⟨i, j, hi0, hj0, hsum⟩
    apply hno
    have hiI : i.1 ∈ Finset.Icc 1 (S.mult - 1) :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hjI : j.1 ∈ Finset.Icc 1 (S.mult - 1) :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    refine ⟨i.1, j.1, hiI, hjI, ?_⟩
    rw [wv_kunzCode S hg i.2, wv_kunzCode S hg j.2, wv_kunzCode S hg r.2]
    exact hsum
  · intro hno hsplit
    rcases hsplit with ⟨i, j, hi, hj, hsum⟩
    rcases Finset.mem_Icc.mp hi with ⟨hi1, him⟩
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjm⟩
    apply hno
    have hm := S.mult_pos
    let iF : Fin S.mult := ⟨i, by omega⟩
    let jF : Fin S.mult := ⟨j, by omega⟩
    refine ⟨iF, jF, ?_, ?_, ?_⟩
    · change i ≠ 0; omega
    · change j ≠ 0; omega
    change S.aperyRep iF + S.aperyRep jF = S.aperyRep r
    rw [← wv_kunzCode S hg iF.2, ← wv_kunzCode S hg jF.2,
      ← wv_kunzCode S hg r.2]
    exact hsum

lemma primAt_kunzCode_iff (S : NS) (hg : S.genus ≤ 13)
    (r : Fin S.mult) (hr0 : r.1 ≠ 0) :
    primAt S.mult (kunzCode S) (apMask S.mult (kunzCode S)) r.1 = true ↔
      S.IsPrimitive (S.aperyRep r) := by
  have hm := S.mult_pos
  have hpos : ∀ i ∈ Finset.Icc 1 (S.mult - 1), 0 < wv S.mult (kunzCode S) i := by
    intro i hi
    rcases Finset.mem_Icc.mp hi with ⟨hi1, him⟩
    have hilt : i < S.mult :=
      Nat.lt_of_le_of_lt him (Nat.sub_lt S.mult_pos (by norm_num))
    rw [wv_kunzCode S hg hilt]
    exact aperyRep_pos_of_pos_residue S ⟨i, hilt⟩ (by
      change i ≠ 0
      omega)
  have hrIcc : r.1 ∈ Finset.Icc 1 (S.mult - 1) := by
    have hlt : r.1 < S.mult := r.2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [primAt_iff_no_split _ _ _ hpos hrIcc]
  rw [isPrimitive_aperyRep_iff S r hr0]
  exact noSplit_nat_iff_fin S hg r


/-! ## Converting executable list counts to finset counts -/

lemma length_filter_range (n : Nat) (p : Nat → Bool) :
    ((List.range n).filter p).length =
      ((Finset.range n).filter (fun i => p i = true)).card := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.filter_append, List.length_append]
      have h : ((Finset.range (n + 1)).filter (fun i => p i = true)).card =
          ((Finset.range n).filter (fun i => p i = true)).card +
            (if p n = true then 1 else 0) := by
        rw [Finset.range_add_one, Finset.filter_insert]
        split_ifs <;> simp
      rw [h, ih]
      cases hp : p n <;> simp [hp]

lemma length_filter_map_succ_range (n : Nat) (q : Nat → Bool) :
    (((List.range n).map (fun i0 => i0 + 1)).filter q).length =
      ((Finset.Icc 1 n).filter (fun r => q r = true)).card := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.map_append, List.filter_append, List.length_append]
      rw [ih]
      have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.filter_insert]
      simp only [List.map_cons, List.map_nil, List.filter_cons, List.filter_nil]
      cases hq : q (n + 1) <;> simp [hq]

noncomputable def primApery (S : NS) : Finset Nat := by
  classical
  exact S.apery.filter S.IsPrimitive

lemma primitives_eq_insert_mult_apery_prim (S : NS) :
    S.primitives = insert S.mult (primApery S) := by
  classical
  ext x
  rw [Finset.mem_insert]
  constructor
  · intro hx
    have hp := (S.mem_primitives).1 hx
    by_cases hxm : x = S.mult
    · exact Or.inl hxm
    · right
      unfold primApery
      rw [Finset.mem_filter]
      refine ⟨(S.mem_apery).2 ⟨hp.1, ?_⟩, hp⟩
      have hle : S.mult ≤ x := S.mult_le hp.1 hp.2.1
      have hgt : S.mult < x := by omega
      rcases lt_or_ge x S.mult with hlt | hge
      · omega
      · right
        intro hsub
        have hpossub : 0 < x - S.mult := by omega
        have heq : x = S.mult + (x - S.mult) := (Nat.add_sub_cancel' hge).symm
        exact hp.2.2 S.mult (x - S.mult) S.mult_mem hsub S.mult_pos hpossub heq
  · intro hx
    rcases hx with rfl | hx
    · exact (S.mem_primitives).2 (by
        refine ⟨S.mult_mem, S.mult_pos, ?_⟩
        intro y z hy hz hypos hzpos heq
        have hyge : S.mult ≤ y := S.mult_le hy hypos
        have hzge : S.mult ≤ z := S.mult_le hz hzpos
        omega)
    · unfold primApery at hx
      rw [Finset.mem_filter] at hx
      exact (S.mem_primitives).2 hx.2


noncomputable def goodRes (S : NS) (P : Nat → Bool) : Finset (Fin S.mult) := by
  classical
  exact Finset.univ.filter (fun r : Fin S.mult =>
    r.1 ≠ 0 ∧ S.IsPrimitive (S.aperyRep r) ∧ P r.1 = true)

noncomputable def goodResQ (S : NS) (Q : Nat → Prop) [DecidablePred Q] :
    Finset (Fin S.mult) := by
  classical
  exact Finset.univ.filter (fun r : Fin S.mult =>
    r.1 ≠ 0 ∧ S.IsPrimitive (S.aperyRep r) ∧ Q (S.aperyRep r))

lemma card_primR_filter (S : NS) (hg : S.genus ≤ 13) (P : Nat → Bool) :
    (((((List.range (S.mult - 1)).map (fun i0 => i0 + 1)).filter
        (fun r => primAt S.mult (kunzCode S) (apMask S.mult (kunzCode S)) r))).filter P).length =
      (goodRes S P).card := by
  classical
  have hfilter : (((List.range (S.mult - 1)).map (fun i0 => i0 + 1)).filter
      (fun r => primAt S.mult (kunzCode S) (apMask S.mult (kunzCode S)) r)).filter P =
      ((List.range (S.mult - 1)).map (fun i0 => i0 + 1)).filter
        (fun r => (primAt S.mult (kunzCode S) (apMask S.mult (kunzCode S)) r) && P r) := by
    rw [List.filter_filter]
    congr 1
    funext r
    cases h : primAt S.mult (kunzCode S) (apMask S.mult (kunzCode S)) r <;>
      cases hP : P r <;> rfl
  rw [hfilter]
  rw [length_filter_map_succ_range (S.mult - 1) (fun r =>
    primAt S.mult (kunzCode S) (apMask S.mult (kunzCode S)) r && P r)]
  unfold goodRes
  refine Finset.card_bij (fun r hr => (⟨r, ?_⟩ : Fin S.mult)) ?_ ?_ ?_
  · have hrI := (Finset.mem_filter.mp hr).1
    rcases Finset.mem_Icc.mp hrI with ⟨h1, h2⟩
    exact Nat.lt_of_le_of_lt h2 (Nat.sub_lt S.mult_pos (by norm_num))
  · intro r hr
    have hrI := (Finset.mem_filter.mp hr).1
    have hcond := (Finset.mem_filter.mp hr).2
    rcases Finset.mem_Icc.mp hrI with ⟨h1, h2⟩
    have hlt : r < S.mult := Nat.lt_of_le_of_lt h2 (Nat.sub_lt S.mult_pos (by norm_num))
    have hne : r ≠ 0 := by omega
    have hcond' : (primAt S.mult (kunzCode S) (apMask S.mult (kunzCode S)) r = true ∧
        P r = true) := by simpa using hcond
    have hprim := (primAt_kunzCode_iff S hg ⟨r, hlt⟩ hne).mp hcond'.1
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    refine ⟨hne, hprim, ?_⟩
    simpa using hcond'.2
  · intro a _ b _ hab
    exact congrArg Fin.val hab
  · intro r hr
    have hrF := (Finset.mem_filter.mp hr)
    have hne : r.1 ≠ 0 := hrF.2.1
    have hprim : S.IsPrimitive (S.aperyRep r) := hrF.2.2.1
    have hP : P r.1 = true := hrF.2.2.2
    have hrIcc : r.1 ∈ Finset.Icc 1 (S.mult - 1) := by
      have hlt : r.1 < S.mult := r.2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    refine ⟨r.1, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨hrIcc, ?_⟩
      have hp := (primAt_kunzCode_iff S hg r hne).mpr hprim
      simp [hp, hP]
    · exact Fin.ext rfl

lemma card_goodRes_value (S : NS) (Q : Nat → Prop) [DecidablePred Q] :
    (goodResQ S Q).card = ((primApery S).filter Q).card := by
  classical
  unfold goodResQ
  refine Finset.card_bij (fun r _ => S.aperyRep r) ?_ ?_ ?_
  · intro r hr
    rcases Finset.mem_filter.mp hr with ⟨-, hne, hcond⟩
    rcases hcond with ⟨hprim, hQ⟩
    apply Finset.mem_filter.mpr
    refine ⟨?_, hQ⟩
    unfold primApery
    apply Finset.mem_filter.mpr
    refine ⟨?_, hprim⟩
    exact (S.mem_apery).2 (S.aperyRep_apery r)
  · intro a _ b _ hab
    apply Fin.ext
    calc a.1 = S.aperyRep a % S.mult := (S.aperyRep_mod a).symm
      _ = S.aperyRep b % S.mult := by rw [hab]
      _ = b.1 := S.aperyRep_mod b
  · intro x hx
    rw [Finset.mem_filter] at hx
    have hxap : x ∈ S.apery := by
      unfold primApery at hx
      exact (Finset.mem_filter.mp hx.1).1
    have hxprim : S.IsPrimitive x := by
      unfold primApery at hx
      exact (Finset.mem_filter.mp hx.1).2
    rcases S.mem_apery_iff_exists_aperyRep.mp hxap with ⟨r, hr⟩
    have hr0 : r.1 ≠ 0 := by
      intro h0
      have hrFin : r = ⟨0, S.mult_pos⟩ := Fin.ext h0
      have hz : S.aperyRep r = 0 := by rw [hrFin, S.aperyRep_zero]
      have hprim0 : S.IsPrimitive (S.aperyRep r) := by rw [← hr]; exact hxprim
      rw [hz] at hprim0
      exact (Nat.lt_irrefl 0) hprim0.2.1
    refine ⟨r, ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, hr0, ?_, ?_⟩
      · rw [← hr]; exact hxprim
      · rw [← hr]; exact hx.2
    · exact hr.symm


lemma mult_not_mem_primApery (S : NS) : S.mult ∉ primApery S := by
  classical
  intro h
  unfold primApery at h
  rw [Finset.mem_filter] at h
  have hap := h.1
  rw [S.mem_apery] at hap
  rcases hap.2 with hlt | hnot
  · exact Nat.lt_irrefl S.mult hlt
  · have h0 : S.mult - S.mult = 0 := Nat.sub_self S.mult
    rw [h0] at hnot
    exact hnot S.zero_mem

lemma card_primitives (S : NS) : S.primitives.card = (primApery S).card + 1 := by
  rw [primitives_eq_insert_mult_apery_prim S, Finset.card_insert_of_notMem (mult_not_mem_primApery S)]

lemma e_kunzCode (S : NS) (hg : S.genus ≤ 13) :
    (statsFromKunz S.mult (kunzCode S)).e = S.embeddingDim := by
  classical
  have hlen : ((((List.range (S.mult - 1)).map (fun i0 => i0 + 1)).filter
      (fun r => primAt S.mult (kunzCode S) (apMask S.mult (kunzCode S)) r))).length =
      (goodRes S (fun _ => true)).card := by
    have h := card_primR_filter S hg (fun _ => true)
    simpa [List.filter_true] using h
  have hcard : (goodRes S (fun _ => true)).card =
      (goodResQ S (fun _ => True)).card := by
    apply congrArg Finset.card
    ext r
    simp [goodRes, goodResQ]
  have hval : (goodResQ S (fun _ => True)).card = (primApery S).card := by
    have h := card_goodRes_value S (fun _ => True)
    simpa using h
  change 1 + ((((List.range (S.mult - 1)).map (fun i0 => i0 + 1)).filter
      (fun r => primAt S.mult (kunzCode S) (apMask S.mult (kunzCode S)) r))).length =
    S.embeddingDim
  rw [hlen, hcard, hval]
  unfold NS.embeddingDim
  rw [card_primitives S]
  omega


lemma card_Pleft (S : NS) :
    S.Pleft.card =
      (if S.mult < S.conductor then 1 else 0) +
        ((primApery S).filter (fun x => x < S.conductor)).card := by
  classical
  unfold NS.Pleft
  rw [primitives_eq_insert_mult_apery_prim S]
  by_cases h : S.mult < S.conductor
  · have hmnot : S.mult ∉ (primApery S).filter (fun x => x < S.conductor) := by
      intro hx
      exact mult_not_mem_primApery S (Finset.mem_filter.mp hx).1
    rw [Finset.filter_insert]
    simp only [h, ↓reduceIte]
    rw [Finset.card_insert_of_notMem hmnot]
    omega
  · rw [Finset.filter_insert]
    simp only [h, ↓reduceIte]
    have h' : ¬ (S.mult < S.conductor) := h
    simp [h']

lemma card_filter_primitives (S : NS) (T : Finset Nat) :
    (T.filter (fun x => x ∈ S.primitives)).card =
      (if S.mult ∈ T then 1 else 0) +
        (T.filter (fun x => x ∈ primApery S)).card := by
  classical
  have hset : T.filter (fun x => x ∈ S.primitives) =
      if S.mult ∈ T then insert S.mult (T.filter (fun x => x ∈ primApery S))
      else T.filter (fun x => x ∈ primApery S) := by
    ext x
    by_cases hmT : S.mult ∈ T
    · simp only [hmT, ↓reduceIte, Finset.mem_filter, Finset.mem_insert]
      rw [primitives_eq_insert_mult_apery_prim S]
      simp only [Finset.mem_insert, Finset.mem_filter]
      constructor
      · rintro ⟨hxT, h | h⟩
        · exact Or.inl h
        · exact Or.inr ⟨hxT, h⟩
      · rintro (rfl | ⟨hxT, h⟩)
        · exact ⟨hmT, Or.inl rfl⟩
        · exact ⟨hxT, Or.inr h⟩
    · simp only [hmT, ↓reduceIte, Finset.mem_filter, Finset.mem_insert]
      rw [primitives_eq_insert_mult_apery_prim S]
      simp only [Finset.mem_insert, Finset.mem_filter]
      constructor
      · rintro ⟨hxT, h | h⟩
        · exact False.elim (hmT (h ▸ hxT))
        · exact ⟨hxT, h⟩
      · rintro ⟨hxT, h⟩
        exact ⟨hxT, Or.inr h⟩
  rw [hset]
  by_cases hmT : S.mult ∈ T
  · rw [if_pos hmT, if_pos hmT, Finset.card_insert_of_notMem]
    · omega
    · intro hx
      exact mult_not_mem_primApery S (Finset.mem_filter.mp hx).2
  · rw [if_neg hmT, if_neg hmT, Nat.zero_add]

lemma card_pq (S : NS) :
    S.p S.q =
      (if S.conductor ≤ S.mult then 1 else 0) +
        ((primApery S).filter
          (fun x => S.conductor ≤ x ∧ x < S.conductor + S.mult)).card := by
  classical
  have hPlevel : S.p S.q = (((Finset.Ico S.conductor (S.conductor + S.mult)).filter
      (fun x => x ∈ S.primitives))).card := by
    unfold NS.p
    have hset : S.Plevel S.q = (S.levelFinset S.q).filter (fun x => x ∈ S.primitives) := by
      ext x
      simp only [NS.Plevel, Finset.mem_filter]
    rw [hset, S.levelFinset_q_eq]
  rw [hPlevel, card_filter_primitives S]
  have hfilter : (Finset.Ico S.conductor (S.conductor + S.mult)).filter
      (fun x => x ∈ primApery S) =
      (primApery S).filter
        (fun x => S.conductor ≤ x ∧ x < S.conductor + S.mult) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Ico]
    tauto
  rw [hfilter]
  have hmem : S.mult ∈ Finset.Ico S.conductor (S.conductor + S.mult) ↔
      S.conductor ≤ S.mult := by
    rw [Finset.mem_Ico]
    constructor
    · intro h; exact h.1
    · intro h
      refine ⟨h, ?_⟩
      have hcpos := S.conductor_pos
      omega
  by_cases h : S.conductor ≤ S.mult
  · rw [if_pos (hmem.mpr h), if_pos h]
  · rw [if_neg (fun hh => h (hmem.mp hh)), if_neg h]

lemma n_kunzCode (S : NS) (hg : S.genus ≤ 13) :
    (statsFromKunz S.mult (kunzCode S)).n = S.Pleft.card := by
  classical
  let P : Nat → Bool := fun r => decide (wv S.mult (kunzCode S) r < S.conductor)
  have hlen : (((((List.range (S.mult - 1)).map (fun i0 => i0 + 1)).filter
      (fun r => primAt S.mult (kunzCode S) (apMask S.mult (kunzCode S)) r)).filter P).length) =
      (goodRes S P).card := card_primR_filter S hg P
  have hred : (goodRes S P).card =
      (goodResQ S (fun x => x < S.conductor)).card := by
    apply congrArg Finset.card
    ext r
    simp only [goodRes, goodResQ, Finset.mem_filter, Finset.mem_univ, true_and]
    have hw := wv_kunzCode S hg r.2
    simp [P, hw, decide_eq_true_eq]
  have hval : (goodResQ S (fun x => x < S.conductor)).card =
      ((primApery S).filter (fun x => x < S.conductor)).card :=
    card_goodRes_value S (fun x => x < S.conductor)
  unfold statsFromKunz
  dsimp only
  rw [cExpr_kunzCode S hg]
  change (if S.mult < S.conductor then 1 else 0) +
      (((((List.range (S.mult - 1)).map (fun i0 => i0 + 1)).filter
        (fun r => primAt S.mult (kunzCode S) (apMask S.mult (kunzCode S)) r)).filter P).length) =
    S.Pleft.card
  rw [hlen, hred, hval, card_Pleft S]

lemma pq_kunzCode (S : NS) (hg : S.genus ≤ 13) :
    (statsFromKunz S.mult (kunzCode S)).pq = S.p S.q := by
  classical
  let P : Nat → Bool := fun r =>
    decide (S.conductor ≤ wv S.mult (kunzCode S) r ∧
      wv S.mult (kunzCode S) r < S.conductor + S.mult)
  have hlen : (((((List.range (S.mult - 1)).map (fun i0 => i0 + 1)).filter
      (fun r => primAt S.mult (kunzCode S) (apMask S.mult (kunzCode S)) r)).filter P).length) =
      (goodRes S P).card := card_primR_filter S hg P
  have hred : (goodRes S P).card =
      (goodResQ S (fun x => S.conductor ≤ x ∧ x < S.conductor + S.mult)).card := by
    apply congrArg Finset.card
    ext r
    simp only [goodRes, goodResQ, Finset.mem_filter, Finset.mem_univ, true_and]
    have hw := wv_kunzCode S hg r.2
    simp [P, hw, decide_eq_true_eq]
  have hval : (goodResQ S (fun x => S.conductor ≤ x ∧ x < S.conductor + S.mult)).card =
      ((primApery S).filter
        (fun x => S.conductor ≤ x ∧ x < S.conductor + S.mult)).card :=
    card_goodRes_value S (fun x => S.conductor ≤ x ∧ x < S.conductor + S.mult)
  unfold statsFromKunz
  dsimp only
  rw [cExpr_kunzCode S hg]
  change (if S.conductor ≤ S.mult then 1 else 0) +
      (((((List.range (S.mult - 1)).map (fun i0 => i0 + 1)).filter
        (fun r => primAt S.mult (kunzCode S) (apMask S.mult (kunzCode S)) r)).filter P).length) =
    S.p S.q
  rw [hlen, hred, hval, card_pq S]

lemma ell_kunzCode (S : NS) (hg : S.genus ≤ 13) :
    (statsFromKunz S.mult (kunzCode S)).ell = S.L.card := by
  classical
  let p : Nat → Bool := fun x =>
    decide (wv S.mult (kunzCode S) (x % S.mult) ≤ x)
  have hlen := length_filter_range S.conductor p
  have hset : ((Finset.range S.conductor).filter (fun x => p x = true)) =
      S.L := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, p, decide_eq_true_eq, NS.mem_L]
    constructor
    · rintro ⟨hxlt, hle⟩
      refine ⟨?_, hxlt⟩
      have hw := wv_kunzCode S hg (Nat.mod_lt x S.mult_pos)
      rw [hw] at hle
      exact (S.mem_iff_aperyRep_le (n := x)).mpr (by simpa using hle)
    · rintro ⟨hxS, hxlt⟩
      refine ⟨hxlt, ?_⟩
      have hmem := (S.mem_iff_aperyRep_le (n := x)).mp hxS
      have hw := wv_kunzCode S hg (Nat.mod_lt x S.mult_pos)
      rw [hw]
      simpa using hmem
  unfold statsFromKunz
  dsimp only
  rw [cExpr_kunzCode S hg]
  change ((List.range S.conductor).filter p).length = S.L.card
  rw [hlen, hset]

lemma dq_kunzCode (S : NS) (hg : S.genus ≤ 13) :
    (statsFromKunz S.mult (kunzCode S)).dq = S.dq := by
  change S.mult - (statsFromKunz S.mult (kunzCode S)).pq = S.dq
  rw [pq_kunzCode S hg]
  have h := S.p_q_add_dq
  omega


lemma statsFromKunz_kunzCode (S : NS) (hg : S.genus ≤ 13) :
    statsFromKunz S.mult (kunzCode S) =
      { m := S.mult, c := S.conductor, q := S.q, rho := S.rho,
        e := S.embeddingDim, n := S.Pleft.card, ell := S.L.card,
        pq := S.p S.q, dq := S.dq } := by
  rw [Stats.mk.injEq]
  exact ⟨rfl, c_kunzCode S hg, q_kunzCode S hg, rho_kunzCode S hg,
    e_kunzCode S hg, n_kunzCode S hg, ell_kunzCode S hg,
    pq_kunzCode S hg, dq_kunzCode S hg⟩


/-! ## Base-16 digit arithmetic for packed codes -/

lemma xget_eq_div_mod (code i : Nat) :
    xget code i = (code / 16 ^ i) % 16 := by
  unfold xget
  rw [Nat.shiftRight_eq_div_pow, two_pow_four_mul]
  have h := Nat.and_two_pow_sub_one_eq_mod (code / 16 ^ i) 4
  norm_num at h ⊢
  exact h

lemma xget_add_mul_low (code v i j : Nat) (hj : j < i) :
    xget (code + v * 16 ^ i) j = xget code j := by
  rw [xget_eq_div_mod, xget_eq_div_mod]
  have hpow : 16 ^ i = 16 ^ j * 16 ^ (i - j) := by
    rw [← pow_add]; congr 1; omega
  have hterm : v * 16 ^ i = 16 ^ j * (v * 16 ^ (i - j)) := by
    rw [hpow]; ring
  rw [hterm]
  rw [Nat.add_mul_div_left code (v * 16 ^ (i - j)) (pow_pos (by norm_num) j)]
  have hd : i - j = (i - j - 1) + 1 := by omega
  have hz : v * 16 ^ (i - j) = 16 * (v * 16 ^ (i - j - 1)) := by
    calc v * 16 ^ (i - j) = v * 16 ^ ((i - j - 1) + 1) := congrArg (fun t => v * 16 ^ t) hd
      _ = v * (16 ^ (i - j - 1) * 16) := by rw [pow_succ]
      _ = 16 * (v * 16 ^ (i - j - 1)) := by ring
  rw [hz, Nat.add_mul_mod_self_left]

lemma xget_add_mul_self (code v i : Nat) (hcode : code < 16 ^ i) (hv : v < 16) :
    xget (code + v * 16 ^ i) i = v := by
  rw [xget_eq_div_mod]
  have hterm : code + v * 16 ^ i = code + 16 ^ i * v := by rw [Nat.mul_comm]
  rw [hterm, Nat.add_mul_div_left code v (pow_pos (by norm_num) i)]
  rw [Nat.div_eq_of_lt hcode, zero_add]
  exact Nat.mod_eq_of_lt hv

lemma xget_eq_zero_of_lt (code j : Nat) (h : code < 16 ^ j) :
    xget code j = 0 := by
  simp [xget_eq_div_mod, Nat.div_eq_of_lt h]

lemma add_mul_lt_pow_succ (code v i : Nat) (hcode : code < 16 ^ i) (hv : v < 16) :
    code + v * 16 ^ i < 16 ^ (i + 1) := by
  have hpow := pow_pos (by norm_num : 0 < 16) i
  have hvle : v ≤ 15 := by omega
  have hmul : v * 16 ^ i ≤ 15 * 16 ^ i := Nat.mul_le_mul_right _ hvle
  rw [pow_succ]
  omega

lemma xget_div16 (a i : Nat) : xget (a / 16) i = xget a (i + 1) := by
  rw [xget_eq_div_mod, xget_eq_div_mod]
  have h : 16 ^ (i + 1) = 16 * 16 ^ i := by rw [pow_succ, Nat.mul_comm]
  rw [h, Nat.div_div_eq_div_mul]

lemma eq_of_xget {a b m : Nat} (ha : a < 16 ^ m) (hb : b < 16 ^ m)
    (h : ∀ i < m, xget a i = xget b i) : a = b := by
  induction m generalizing a b with
  | zero =>
      have ha1 : a < 1 := ha
      have hb1 : b < 1 := hb
      omega
  | succ m ih =>
      have h0 := h 0 (by omega)
      rw [xget_eq_div_mod a 0, xget_eq_div_mod b 0] at h0
      simp at h0
      have ha_mod : a % 16 = b % 16 := h0
      have ha' : a < 16 * 16 ^ m := by
        rw [pow_succ] at ha
        simpa [Nat.mul_comm] using ha
      have hb' : b < 16 * 16 ^ m := by
        rw [pow_succ] at hb
        simpa [Nat.mul_comm] using hb
      have ha_div : a / 16 < 16 ^ m := by
        have hle : 16 * (a / 16) ≤ a := by
          have := Nat.div_add_mod a 16
          omega
        have hlt : 16 * (a / 16) < 16 * 16 ^ m := lt_of_le_of_lt hle ha'
        exact (Nat.mul_lt_mul_left (by norm_num : 0 < 16)).mp hlt
      have hb_div : b / 16 < 16 ^ m := by
        have hle : 16 * (b / 16) ≤ b := by
          have := Nat.div_add_mod b 16
          omega
        have hlt : 16 * (b / 16) < 16 * 16 ^ m := lt_of_le_of_lt hle hb'
        exact (Nat.mul_lt_mul_left (by norm_num : 0 < 16)).mp hlt
      have hdig : ∀ i < m, xget (a / 16) i = xget (b / 16) i := by
        intro i hi
        rw [xget_div16, xget_div16]
        exact h (i + 1) (by omega)
      have hq : a / 16 = b / 16 := ih ha_div hb_div hdig
      have ha_decomp : 16 * (a / 16) + a % 16 = a := Nat.div_add_mod a 16
      have hb_decomp : 16 * (b / 16) + b % 16 = b := Nat.div_add_mod b 16
      rw [← ha_decomp, ← hb_decomp, hq, ha_mod]


/-! ## Decoding packed codes and soundness of the DFS -/

/-- Decode a packed Kunz code into the list `(x_1,...,x_{m-1})`. -/
def decodeCode (m code : Nat) : List Nat :=
  (List.range (m - 1)).map (fun i => xget code (i + 1))

lemma decodeCode_length (m code : Nat) : (decodeCode m code).length = m - 1 := by
  simp [decodeCode]

lemma nthDef_decodeCode (m code i : Nat) (hi : i < m - 1) :
    _root_.NumericalSemigroup.Paper30Census.nthDef (decodeCode m code) i = xget code (i + 1) := by
  have hlen : i < (decodeCode m code).length := by
    simp [decodeCode]; omega
  rw [_root_.NumericalSemigroup.Paper30Census.nthDef_eq_getElem _ hlen]
  simp [decodeCode]

lemma sum_map_range (f : Nat → Nat) (n : Nat) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih,
        Finset.sum_range_succ]
      simp

lemma sumL_decodeCode (m code : Nat) :
    _root_.NumericalSemigroup.Paper30Census.sumL (decodeCode m code) =
      ∑ i ∈ Finset.range (m - 1), xget code (i + 1) := by
  rw [_root_.NumericalSemigroup.Paper30Census.sumL_eq_sum]
  unfold decodeCode
  rw [sum_map_range]

lemma sum_range_succ_shift (f : Nat → Nat) (m : Nat) (hm : 1 ≤ m) :
    ∑ i ∈ Finset.range m, f i =
      (∑ i ∈ Finset.range (m - 1), f (i + 1)) + f 0 := by
  cases m with
  | zero => omega
  | succ m =>
      rw [Finset.sum_range_succ' f m]
      simp

lemma checkAdd_c1 (m code i v : Nat)
    (h : checkAdd m code i v = true) :
    ∀ a, 1 ≤ a → a < i → xget code a + xget code (i - a) ≥ v := by
  intro a ha1 hai
  unfold checkAdd at h
  simp only [Bool.and_eq_true] at h
  have h1 := h.1
  rw [List.all_eq_true] at h1
  have hmem : a - 1 ∈ List.range (i - 1) := by
    rw [List.mem_range]; omega
  have := h1 (a - 1) hmem
  have hsucc : a - 1 + 1 = a := by omega
  simpa [hsucc] using of_decide_eq_true this

lemma checkAdd_c2 (m code i v : Nat)
    (h : checkAdd m code i v = true) :
    ∀ j, 1 ≤ j → j ≤ i → m < i + j →
      xget code (i + j - m) ≤ v + (if j = i then v else xget code j) + 1 := by
  intro j hj1 hji hgt
  unfold checkAdd at h
  simp only [Bool.and_eq_true] at h
  have h2 := h.2
  rw [List.all_eq_true] at h2
  have hmem : j - 1 ∈ List.range i := by
    rw [List.mem_range]; omega
  have := h2 (j - 1) hmem
  have hsucc : j - 1 + 1 = j := by omega
  have hcond : m < i + (j - 1 + 1) := by simpa [hsucc] using hgt
  rw [hsucc, if_pos hgt] at this
  exact of_decide_eq_true this

lemma xget_add_mul_gt (code v i j : Nat) (hcode : code < 16 ^ i) (hv : v < 16)
    (hj : i < j) : xget (code + v * 16 ^ i) j = 0 := by
  apply xget_eq_zero_of_lt
  have hlt := add_mul_lt_pow_succ code v i hcode hv
  have hle : 16 ^ (i + 1) ≤ 16 ^ j :=
    pow_le_pow_right₀ (by norm_num : 1 ≤ 16) (by omega)
  exact lt_of_lt_of_le hlt hle

def sumDigits (code cutoff : Nat) : Nat :=
  ∑ j ∈ Finset.Ico 1 cutoff, xget code j

lemma sumDigits_succ (code v i : Nat) (hi : 1 ≤ i)
    (hcode : code < 16 ^ i) (hv : v < 16) :
    sumDigits (code + v * 16 ^ i) (i + 1) = sumDigits code i + v := by
  unfold sumDigits
  have hIco : Finset.Ico 1 (i + 1) = insert i (Finset.Ico 1 i) := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  rw [hIco, Finset.sum_insert]
  · rw [xget_add_mul_self code v i hcode hv, add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rcases Finset.mem_Ico.mp hj with ⟨hj1, hji⟩
    exact xget_add_mul_low code v i j (by omega)
  · simp only [Finset.mem_Ico]; omega


def PartialOK (m code cutoff : Nat) : Prop :=
  1 ≤ cutoff ∧ cutoff ≤ m ∧ code < 16 ^ cutoff ∧
  (∀ j, cutoff ≤ j → j < m → xget code j = 0) ∧
  (∀ j, 1 ≤ j → j < cutoff → 1 ≤ xget code j) ∧
  (∀ a b, 1 ≤ a → 1 ≤ b → a + b < m → a + b < cutoff →
    xget code (a + b) ≤ xget code a + xget code b) ∧
  (∀ a b, 1 ≤ a → 1 ≤ b → m < a + b → a < cutoff → b < cutoff →
    xget code (a + b - m) ≤ xget code a + xget code b + 1)

lemma PartialOK_initial (m : Nat) (hm : 1 ≤ m) : PartialOK m 0 1 := by
  refine ⟨le_rfl, hm, by norm_num, ?_, ?_, ?_, ?_⟩
  · intro j hj1 hj2
    simp [xget]
  · intro j hj1 hj2; omega
  · intro a b ha hb hab hcut; omega
  · intro a b ha hb hgt hcut; omega

lemma PartialOK_step (m code i v : Nat) (hOK : PartialOK m code i)
    (hi1 : 1 ≤ i) (him : i < m) (hv1 : 1 ≤ v) (hv16 : v < 16)
    (hchk : checkAdd m code i v = true) :
    PartialOK m (code + v * 16 ^ i) (i + 1) := by
  rcases hOK with ⟨hcut1, hcutm, hbound, hzero, hpos, hnonwrap, hwrap⟩
  have hbound' : code + v * 16 ^ i < 16 ^ (i + 1) :=
    add_mul_lt_pow_succ code v i hbound hv16
  refine ⟨by omega, by omega, hbound', ?_, ?_, ?_, ?_⟩
  · intro j hj1 hj2
    have hlt : i < j := by omega
    exact xget_add_mul_gt code v i j hbound hv16 hlt
  · intro j hj1 hjlt
    by_cases hji : j < i
    · rw [xget_add_mul_low code v i j hji]
      exact hpos j hj1 hji
    · have hjeq : j = i := by omega
      subst j
      rw [xget_add_mul_self code v i hbound hv16]
      exact hv1
  · intro a b ha hb hab hable
    by_cases hlt : a + b < i
    · have hai : a < i := by omega
      have hbi : b < i := by omega
      have hka : xget (code + v * 16 ^ i) a = xget code a :=
        xget_add_mul_low code v i a hai
      have hkb : xget (code + v * 16 ^ i) b = xget code b :=
        xget_add_mul_low code v i b hbi
      have hkab : xget (code + v * 16 ^ i) (a + b) = xget code (a + b) :=
        xget_add_mul_low code v i (a + b) hlt
      rw [hka, hkb, hkab]
      exact hnonwrap a b ha hb hab hlt
    · have heq : a + b = i := by omega
      have hai : a < i := by omega
      have hbi : b < i := by omega
      have hka : xget (code + v * 16 ^ i) a = xget code a :=
        xget_add_mul_low code v i a hai
      have hkb : xget (code + v * 16 ^ i) b = xget code b :=
        xget_add_mul_low code v i b hbi
      have hself : xget (code + v * 16 ^ i) i = v :=
        xget_add_mul_self code v i hbound hv16
      rw [hka, hkb, heq, hself]
      have hle := checkAdd_c1 m code i v hchk a ha hai
      have hsub : i - a = b := by omega
      rw [hsub] at hle
      omega
  · intro a b ha hb hgt ha_cut hb_cut
    by_cases hai : a < i
    · by_cases hbi : b < i
      · have hk1 : xget (code + v * 16 ^ i) a = xget code a :=
          xget_add_mul_low code v i a hai
        have hk2 : xget (code + v * 16 ^ i) b = xget code b :=
          xget_add_mul_low code v i b hbi
        have hk3 : xget (code + v * 16 ^ i) (a + b - m) = xget code (a + b - m) := by
          apply xget_add_mul_low
          have ham : a < m := by omega
          omega
        rw [hk1, hk2, hk3]
        exact hwrap a b ha hb hgt hai hbi
      · have hb_eq : b = i := by omega
        subst b
        have hai_lt_i : a < i := hai
        -- c2 j=a
        have hle := checkAdd_c2 m code i v hchk a ha (by omega) (by omega)
        have hne : a ≠ i := by omega
        simp only [if_neg hne] at hle
        have hsub : i + a - m = a + i - m := by omega
        have hka : xget (code + v * 16 ^ i) a = xget code a :=
          xget_add_mul_low code v i a hai_lt_i
        have hkb : xget (code + v * 16 ^ i) i = v :=
          xget_add_mul_self code v i hbound hv16
        have hkl : xget (code + v * 16 ^ i) (i + a - m) = xget code (i + a - m) := by
          apply xget_add_mul_low
          have ham : a < m := by omega
          omega
        rw [← hsub, hka, hkb, hkl]
        omega
    · have ha_eq : a = i := by omega
      subst a
      by_cases hbi : b < i
      · have hle := checkAdd_c2 m code i v hchk b hb (by omega) (by omega)
        have hne : b ≠ i := by omega
        simp only [if_neg hne] at hle
        have hka : xget (code + v * 16 ^ i) i = v :=
          xget_add_mul_self code v i hbound hv16
        have hkb : xget (code + v * 16 ^ i) b = xget code b :=
          xget_add_mul_low code v i b hbi
        have hkl : xget (code + v * 16 ^ i) (i + b - m) = xget code (i + b - m) := by
          apply xget_add_mul_low
          have hbm : b < m := by omega
          omega
        rw [hka, hkb, hkl]
        omega
      · have hb_eq : b = i := by omega
        subst b
        have hle := checkAdd_c2 m code i v hchk i (by omega) le_rfl (by omega)
        rw [if_pos rfl] at hle
        have hka : xget (code + v * 16 ^ i) i = v :=
          xget_add_mul_self code v i hbound hv16
        have hkl : xget (code + v * 16 ^ i) (i + i - m) = xget code (i + i - m) := by
          apply xget_add_mul_low
          omega
        rw [hka, hkl]
        omega


lemma sumDigits_eq_sumL_decode (m code : Nat) (hm : 1 ≤ m) :
    sumDigits code m = _root_.NumericalSemigroup.Paper30Census.sumL (decodeCode m code) := by
  unfold sumDigits
  rw [sumL_decodeCode]
  rw [Finset.sum_Ico_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  ring_nf

lemma allPairs_sound_aux (m : Nat) :
    ∀ (rem budget code : Nat), 1 ≤ m → rem < m → budget ≤ 13 →
      PartialOK m code (m - rem) → xget code 0 = 0 →
      ∀ p ∈ allPairs m rem budget code,
        p.1 = m ∧ PartialOK m p.2 m ∧ xget p.2 0 = 0 ∧
          _root_.NumericalSemigroup.Paper30Census.sumL (decodeCode m p.2) ≤
            sumDigits code (m - rem) + budget := by
  intro rem
  induction rem with
  | zero =>
      intro budget code hm hrem hbudget hOK hx0 p hp
      simp only [allPairs, List.mem_singleton] at hp
      subst p
      simp only [Nat.sub_zero]
      refine ⟨trivial, by simpa using hOK, hx0, ?_⟩
      rw [sumDigits_eq_sumL_decode m code hm]
      omega
  | succ rem ih =>
      intro budget code hm hrem hbudget hOK hx0 p hp
      let r := rem + 1
      let i := m - r
      have hi_eq : m - (rem + 1) = i := rfl
      have hi1 : 1 ≤ i := by omega
      have him : i < m := by omega
      have hcode_lt : code < 16 ^ i := by
        have := hOK.2.2.1
        simpa [i] using this
      rw [hi_eq] at hOK
      have hi_eq2 : m - rem - 1 = i := by omega
      unfold allPairs at hp
      rw [List.mem_flatMap] at hp
      rcases hp with ⟨v0, hv0mem, hpv⟩
      rw [hi_eq2] at hpv
      have hv0lt : v0 < budget := List.mem_range.mp hv0mem
      let v := v0 + 1
      have hv1 : 1 ≤ v := by omega
      have hvle : v ≤ budget := by omega
      have hv16 : v < 16 := by omega
      by_cases hchk : checkAdd m code i v = true
      · rw [if_pos hchk] at hpv
        have hOK' : PartialOK m (code + v * 16 ^ i) (i + 1) :=
          PartialOK_step m code i v hOK hi1 him hv1 hv16 hchk
        have hx0' : xget (code + v * 16 ^ i) 0 = 0 := by
          rw [xget_add_mul_low code v i 0 (by omega)]
          exact hx0
        have hcut : m - rem = i + 1 := by omega
        rw [hi_eq]
        have hbudget' : budget - v ≤ 13 := by omega
        have hrem' : rem < m := by omega
        obtain ⟨hp1, hpOK, hpX0, hsum⟩ := ih (budget - v) (code + v * 16 ^ i)
          hm hrem' hbudget' (by simpa [hcut] using hOK') hx0' p hpv
        rw [hcut] at hsum
        refine ⟨hp1, hpOK, hpX0, ?_⟩
        have hsumdig := sumDigits_succ code v i hi1 hcode_lt hv16
        have hsumdigit_le : sumDigits code i + v +
            (budget - v) = sumDigits code i + budget := by omega
        calc _root_.NumericalSemigroup.Paper30Census.sumL (decodeCode m p.2)
            ≤ sumDigits (code + v * 16 ^ i) (i + 1) + (budget - v) := hsum
          _ = sumDigits code i + v + (budget - v) := by rw [hsumdig]
          _ = sumDigits code i + budget := hsumdigit_le
      · rw [if_neg hchk] at hpv
        exact absurd hpv (List.not_mem_nil)

lemma allPairs_sound (m budget code : Nat) (hm : 2 ≤ m) (hbudget : budget ≤ 13)
    {p : Nat × Nat} (hp : p ∈ allPairs m (m - 1) budget code)
    (hOK : PartialOK m code 1) (hx0 : xget code 0 = 0) :
    p.1 = m ∧ PartialOK m p.2 m ∧ xget p.2 0 = 0 ∧
      _root_.NumericalSemigroup.Paper30Census.sumL (decodeCode m p.2) ≤
        sumDigits code 1 + budget := by
  have h := allPairs_sound_aux m (m - 1) budget code (by omega) (by omega) hbudget ?_ hx0 p hp
  · have hm1 : m - (m - 1) = 1 := by omega
    rw [hm1] at h
    exact h
  · have hm1 : m - (m - 1) = 1 := by omega
    rw [hm1]; exact hOK


lemma validKunz_decode_of_OK (m code : Nat) (hm : 2 ≤ m)
    (hOK : PartialOK m code m)
    (hsum : _root_.NumericalSemigroup.Paper30Census.sumL (decodeCode m code) ≤ 13) :
    _root_.NumericalSemigroup.Paper30Census.validKunz m (decodeCode m code) = true := by
  rw [_root_.NumericalSemigroup.Paper30Census.validKunz_eq_true_iff]
  rcases hOK with ⟨hcut1, hcutm, hbound, hzero, hpos, hnonwrap, hwrap⟩
  constructor
  · refine ⟨hm, decodeCode_length m code, ?_, ?_, ?_⟩
    · intro i hi
      rw [decodeCode_length] at hi
      rw [nthDef_decodeCode m code i hi]
      exact hpos (i + 1) (by omega) (by omega)
    · intro i j hi hj hij
      have hk1 : i < m - 1 := hi
      have hk2 : j < m - 1 := hj
      have hk3 : i + j + 1 < m - 1 := by omega
      rw [nthDef_decodeCode m code i hk1, nthDef_decodeCode m code j hk2,
        nthDef_decodeCode m code (i + j + 1) hk3]
      have h := hnonwrap (i + 1) (j + 1) (by omega) (by omega)
        (by omega) (by omega)
      have harg : i + 1 + (j + 1) = i + (j + 2) := by omega
      rwa [harg] at h
    · intro i j hi hj hij
      have hk1 : i < m - 1 := hi
      have hk2 : j < m - 1 := hj
      have hidxlt : i + j + 1 - m < m - 1 := by omega
      rw [nthDef_decodeCode m code i hk1, nthDef_decodeCode m code j hk2,
        nthDef_decodeCode m code (i + j + 1 - m) hidxlt]
      have h := hwrap (i + 1) (j + 1) (by omega) (by omega) (by omega)
        (by omega) (by omega)
      have hidx : i + j + 1 - m + 1 = i + 1 + (j + 1) - m := by omega
      rw [hidx]
      omega
  · exact hsum



noncomputable def kunzPartialCode (S : NS) (cutoff : Nat) : Nat :=
  packFun (fun j => if j < cutoff then kunzOf S j else 0) S.mult

lemma packFun_congr (f g : Nat → Nat) : ∀ k, (∀ j < k, f j = g j) →
    packFun f k = packFun g k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
      intro h
      rw [packFun, packFun, ih (fun j hj => h j (by omega)), h k (by omega)]

lemma packFun_zero (k : Nat) : packFun (fun _ => 0) k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [packFun, ih]

lemma packFun_eq_sum (f : Nat → Nat) (k : Nat) :
    packFun f k = ∑ j ∈ Finset.range k, f j * 16 ^ j := by
  induction k with
  | zero => simp [packFun]
  | succ k ih =>
      rw [packFun, ih, Finset.sum_range_succ]

lemma packFun_prefix_eq (f : Nat → Nat) {i m : Nat} (him : i ≤ m)
    (hzero : ∀ j, i ≤ j → j < m → f j = 0) :
    packFun f m = packFun f i := by
  rw [packFun_eq_sum, packFun_eq_sum]
  have hsplit : Finset.range m = Finset.range i ∪ Finset.Ico i m := by
    ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_union]
  · have hz : ∑ j ∈ Finset.Ico i m, f j * 16 ^ j = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [hzero j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2, zero_mul]
    simp [hz]
  · exact Finset.disjoint_left.mpr (fun x hx hx' => by
      have h1 := Finset.mem_range.mp hx
      have h2 := Finset.mem_Ico.mp hx'
      omega)

lemma kunzOf_zero (S : NS) : kunzOf S 0 = 0 := by
  unfold kunzOf
  rw [dite_eq_left S.mult_pos]
  exact S.kunzCoord_zero

lemma kunzPartialCode_lt (S : NS) (hg : S.genus ≤ 13)
    {cutoff : Nat} (hcut : cutoff ≤ S.mult) :
    kunzPartialCode S cutoff < 16 ^ cutoff := by
  unfold kunzPartialCode
  rw [packFun_prefix_eq _ hcut]
  · apply packFun_lt
    intro t; split_ifs
    · exact kunzOf_lt_16_of_genus_le S hg t
    · omega
  · intro j hj1 hj2
    have : ¬ j < cutoff := by omega
    simp [this]


/-! ## Completeness: every semigroup's Kunz code is enumerated -/

lemma xget_kunzPartialCode (S : NS) (hg : S.genus ≤ 13)
    {cutoff j : Nat} (hj : j < S.mult) :
    xget (kunzPartialCode S cutoff) j = if j < cutoff then kunzOf S j else 0 := by
  unfold kunzPartialCode
  apply xget_packFun
  intro t
  split_ifs
  · exact kunzOf_lt_16_of_genus_le S hg t
  · omega
  · exact hj

lemma kunzPartialCode_zero (S : NS) (hg : S.genus ≤ 13) {cutoff : Nat}
    (hcut : cutoff ≤ 1) : kunzPartialCode S cutoff = 0 := by
  have hzero : ∀ j < cutoff, (if j < cutoff then kunzOf S j else 0) = 0 := by
    intro j hj
    have hj0 : j = 0 := by omega
    subst j
    simp [kunzOf_zero S, hj]
  have hpc : packFun (fun j => if j < cutoff then kunzOf S j else 0) cutoff = 0 := by
    rw [packFun_congr _ (fun _ => 0) cutoff hzero, packFun_zero]
  unfold kunzPartialCode
  rw [packFun_prefix_eq _ (show cutoff ≤ S.mult by have := S.mult_pos; omega)]
  · exact hpc
  · intro j hj1 hj2
    have : ¬ j < cutoff := by omega
    simp [this]

lemma kunzPartialCode_succ (S : NS) (hg : S.genus ≤ 13)
    (i : Nat) (hi1 : 1 ≤ i) (him : i < S.mult) :
    kunzPartialCode S (i + 1) =
      kunzPartialCode S i + kunzOf S i * 16 ^ i := by
  have hb1 : kunzPartialCode S i < 16 ^ i :=
    kunzPartialCode_lt S hg (by omega)
  have hv16 : kunzOf S i < 16 := kunzOf_lt_16_of_genus_le S hg i
  have hb2 : kunzPartialCode S i + kunzOf S i * 16 ^ i < 16 ^ (i + 1) :=
    add_mul_lt_pow_succ _ _ _ hb1 hv16
  have hb3 : kunzPartialCode S (i + 1) < 16 ^ (i + 1) :=
    kunzPartialCode_lt S hg (by omega)
  apply eq_of_xget (a := kunzPartialCode S (i + 1)) (b := _) hb3 hb2
  intro j hj
  by_cases hji : j < i
  · rw [xget_kunzPartialCode S hg (by omega)]
    rw [xget_add_mul_low _ _ _ _ hji]
    rw [xget_kunzPartialCode S hg (by omega)]
    have hj1 : j < i + 1 := by omega
    simp [hji, hj1]
  · by_cases hjeq : j = i
    · subst j
      rw [xget_kunzPartialCode S hg him]
      rw [xget_add_mul_self _ _ _ hb1 hv16]
      simp
    · have hgt : i < j := by omega
      rw [xget_kunzPartialCode S hg (by omega)]
      rw [xget_add_mul_gt _ _ _ _ hb1 hv16 hgt]
      have hnoti : ¬ j < i := hji
      have hnoti1 : ¬ j < i + 1 := by omega
      simp [hnoti, hnoti1]

lemma sumDigits_kunzPartial (S : NS) (hg : S.genus ≤ 13)
    {cutoff : Nat} (hcut : cutoff ≤ S.mult) :
    sumDigits (kunzPartialCode S cutoff) cutoff =
      ∑ j ∈ Finset.Ico 1 cutoff, kunzOf S j := by
  unfold sumDigits
  apply Finset.sum_congr rfl
  intro j hj
  have hjm : j < S.mult := by
    rcases Finset.mem_Ico.mp hj with ⟨hj1, hj2⟩
    omega
  rw [xget_kunzPartialCode S hg hjm]
  have hjlt : j < cutoff := (Finset.mem_Ico.mp hj).2
  simp [hjlt]

lemma sum_Ico_succ_left (f : Nat → Nat) {i m : Nat} (hi : i < m) :
    ∑ j ∈ Finset.Ico i m, f j = f i + ∑ j ∈ Finset.Ico (i + 1) m, f j := by
  have hIco : Finset.Ico i m = insert i (Finset.Ico (i + 1) m) := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  rw [hIco, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega)]

lemma kunzPartialCode_PartialOK (S : NS) (hg : S.genus ≤ 13)
    {cutoff : Nat} (hcut1 : 1 ≤ cutoff) (hcutm : cutoff ≤ S.mult) :
    PartialOK S.mult (kunzPartialCode S cutoff) cutoff := by
  have hbound : kunzPartialCode S cutoff < 16 ^ cutoff :=
    kunzPartialCode_lt S hg hcutm
  refine ⟨hcut1, hcutm, hbound, ?_, ?_, ?_, ?_⟩
  · intro j hj1 hj2
    rw [xget_kunzPartialCode S hg hj2]
    have : ¬ j < cutoff := by omega
    simp [this]
  · intro j hj1 hjlt
    have hjm : j < S.mult := lt_of_lt_of_le hjlt hcutm
    rw [xget_kunzPartialCode S hg hjm]
    simp only [hjlt, ↓reduceIte]
    rw [kunzOf_eq S hjm]
    exact Nat.succ_le_of_lt
      (S.kunzCoord_pos_of_pos_residue ⟨j, hjm⟩ hj1)
  · intro a b ha hb hab hable
    have ham : a < S.mult := by omega
    have hbm : b < S.mult := by omega
    have habm : a + b < S.mult := hab
    rw [xget_kunzPartialCode S hg (by omega),
      xget_kunzPartialCode S hg ham,
      xget_kunzPartialCode S hg hbm]
    have hable' : a + b < cutoff := hable
    simp only [show a < cutoff by omega, show b < cutoff by omega,
      show a + b < cutoff by omega, ↓reduceIte]
    rw [kunzOf_eq S habm, kunzOf_eq S ham, kunzOf_eq S hbm]
    have h := S.kunz_ineq_add_lt ham hbm habm
    convert h using 2 <;> apply Fin.ext <;> rfl
  · intro a b ha hb hgt ha_cut hb_cut
    have ham : a < S.mult := by omega
    have hbm : b < S.mult := by omega
    have hkm : a + b - S.mult < S.mult := by omega
    rw [xget_kunzPartialCode S hg hkm,
      xget_kunzPartialCode S hg ham,
      xget_kunzPartialCode S hg hbm]
    simp only [ha_cut, hb_cut, show a + b - S.mult < cutoff by omega, ↓reduceIte]
    rw [kunzOf_eq S hkm, kunzOf_eq S ham, kunzOf_eq S hbm]
    have h := S.kunz_ineq_add_gt ham hbm hgt
    convert h using 2 <;> apply Fin.ext <;> try rfl


lemma checkAdd_kunzPartial (S : NS) (hg : S.genus ≤ 13)
    (i : Nat) (hi1 : 1 ≤ i) (him : i < S.mult) :
    checkAdd S.mult (kunzPartialCode S i) i (kunzOf S i) = true := by
  unfold checkAdd
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range]
  constructor
  · intro a0 ha0
    let a := a0 + 1
    have ha1 : 1 ≤ a := by omega
    have hai : a < i := by omega
    have ham : a < S.mult := by omega
    have hiam : i - a < S.mult := by omega
    have hia_pos : 1 ≤ i - a := by omega
    have hx1 : xget (kunzPartialCode S i) a = kunzOf S a := by
      rw [xget_kunzPartialCode S hg ham]; simp [hai]
    have hx2 : xget (kunzPartialCode S i) (i - a) = kunzOf S (i - a) := by
      rw [xget_kunzPartialCode S hg hiam]
      have : i - a < i := by omega
      simp only [this, ↓reduceIte]
    rw [hx1, hx2]
    apply decide_eq_true_eq.mpr
    rw [kunzOf_eq S him, kunzOf_eq S ham, kunzOf_eq S hiam]
    have hsum_eq : a + (i - a) = i := by omega
    have h := S.kunz_ineq_add_lt ham hiam (by simpa [hsum_eq] using him)
    have hfin1 : (⟨a + (i - a), by simpa [hsum_eq] using him⟩ : Fin S.mult) =
        ⟨i, him⟩ := by apply Fin.ext; omega
    have hfin2 : (⟨a, ham⟩ : Fin S.mult) = ⟨a, ham⟩ := rfl
    have hfin3 : (⟨i - a, hiam⟩ : Fin S.mult) = ⟨i - a, hiam⟩ := rfl
    rw [hfin1, hfin2, hfin3] at h
    exact h
  · intro j0 hj0
    let j := j0 + 1
    have hj1 : 1 ≤ j := by omega
    have hji : j ≤ i := by omega
    have hjm : j < S.mult := by omega
    by_cases hgt : S.mult < i + j
    · rw [if_pos hgt]
      have hkm_pos : 1 ≤ i + j - S.mult := by omega
      have hklt_i : i + j - S.mult < i := by omega
      have hkm : i + j - S.mult < S.mult := by omega
      have hxk : xget (kunzPartialCode S i) (i + j - S.mult) = kunzOf S (i + j - S.mult) := by
        rw [xget_kunzPartialCode S hg hkm]
        simp only [hklt_i, ↓reduceIte]
      have hxj : (if j = i then kunzOf S i else xget (kunzPartialCode S i) j) =
          kunzOf S j := by
        by_cases hjeq : j = i
        · rw [if_pos hjeq, hjeq]
        · have hjlt : j < i := by omega
          rw [if_neg hjeq, xget_kunzPartialCode S hg hjm]
          simp only [hjlt, ↓reduceIte]
      rw [hxk, hxj]
      apply decide_eq_true_eq.mpr
      rw [kunzOf_eq S hkm, kunzOf_eq S him, kunzOf_eq S hjm]
      have h := S.kunz_ineq_add_gt him hjm hgt
      have hfin1 : (⟨i + j - S.mult, hkm⟩ : Fin S.mult) =
          ⟨i + j - S.mult, hkm⟩ := rfl
      exact h
    · rw [if_neg hgt]


lemma kunzOf_pos (S : NS) {i : Nat} (hi1 : 1 ≤ i) (him : i < S.mult) :
    1 ≤ kunzOf S i := by
  rw [kunzOf_eq S him]
  exact Nat.succ_le_of_lt
    (S.kunzCoord_pos_of_pos_residue ⟨i, him⟩ (by
      change 0 < i
      omega))

lemma kunzPartialCode_top (S : NS) (hg : S.genus ≤ 13) :
    kunzPartialCode S S.mult = kunzCode S := by
  unfold kunzPartialCode kunzCode
  apply packFun_congr
  intro j hj
  simp [hj]

lemma mem_allPairs_kunz_aux (S : NS) (hg : S.genus ≤ 13) :
    ∀ (rem : Nat), rem < S.mult →
      ∀ (b : Nat),
        (∑ j ∈ Finset.Ico (S.mult - rem) S.mult, kunzOf S j) ≤ b →
          (S.mult, kunzCode S) ∈
            allPairs S.mult rem b (kunzPartialCode S (S.mult - rem)) := by
  intro rem
  induction rem with
  | zero =>
      intro hrem b hb
      have hcode : kunzPartialCode S (S.mult - 0) = kunzCode S := by
        rw [Nat.sub_zero]
        exact kunzPartialCode_top S hg
      simp only [allPairs, hcode, List.mem_singleton]
  | succ rem ih =>
      intro hrem b hb
      let i := S.mult - (rem + 1)
      have hi1 : 1 ≤ i := by omega
      have him : i < S.mult := by omega
      have hrem_lt : rem < S.mult := by omega
      have hcut : S.mult - (rem + 1) = i := rfl
      have hcut_next : S.mult - rem = i + 1 := by omega
      -- split the suffix sum
      have hsplit := sum_Ico_succ_left (f := kunzOf S) (i := i) (m := S.mult) him
      have hsum_i : kunzOf S i + ∑ j ∈ Finset.Ico (i + 1) S.mult, kunzOf S j ≤ b := by
        have := hb
        rw [hcut] at this
        rw [hsplit] at this
        exact this
      have hxi_pos : 1 ≤ kunzOf S i := kunzOf_pos S hi1 him
      have hxi_le : kunzOf S i ≤ b := by
        have hnonneg : 0 ≤ ∑ j ∈ Finset.Ico (i + 1) S.mult, kunzOf S j := Nat.zero_le _
        omega
      have hrest : (∑ j ∈ Finset.Ico (i + 1) S.mult, kunzOf S j) ≤ b - kunzOf S i := by
        omega
      have hv0lt : kunzOf S i - 1 < b := by omega
      have hchk := checkAdd_kunzPartial S hg i hi1 him
      have hstepcode : kunzPartialCode S i + kunzOf S i * 16 ^ i =
          kunzPartialCode S (i + 1) := (kunzPartialCode_succ S hg i hi1 him).symm
      have hgoal : (S.mult, kunzCode S) ∈
          allPairs S.mult (rem + 1) b (kunzPartialCode S i) := by
        unfold allPairs
        rw [List.mem_flatMap]
        refine ⟨kunzOf S i - 1, List.mem_range.mpr hv0lt, ?_⟩
        have hv_succ : kunzOf S i - 1 + 1 = kunzOf S i := by omega
        have hidx : S.mult - rem - 1 = i := by omega
        simp only [hidx, hv_succ, hchk, if_pos rfl]
        -- membership in recursive call
        have hrest' : (∑ j ∈ Finset.Ico (S.mult - rem) S.mult, kunzOf S j) ≤
            b - kunzOf S i := by simpa [hcut_next] using hrest
        have := ih hrem_lt (b - kunzOf S i) hrest'
        simpa [hstepcode, hcut_next] using this
      have hcodeeq : kunzPartialCode S (S.mult - (rem + 1)) = kunzPartialCode S i := by
        rw [hcut]
      rw [hcodeeq]
      exact hgoal

lemma mem_censusPairs_of_NS (S : NS) (hg : S.genus ≤ 13) :
    (S.mult, kunzCode S) ∈ censusPairs 13 := by
  have hm2 : 2 ≤ S.mult := S.mult_ge_two
  have hsum := genus_eq_sum_kunz_range S
  have hx0 : kunzOf S 0 = 0 := kunzOf_zero S
  have hlow : S.mult - 1 ≤ ∑ i ∈ Finset.range S.mult, kunzOf S i := by
    have hsub : Finset.Ico 1 S.mult ⊆ Finset.range S.mult := by
      intro x hx; rw [Finset.mem_Ico] at hx; rw [Finset.mem_range]; omega
    have hcard : (Finset.Ico 1 S.mult).card = S.mult - 1 := by
      rw [Nat.card_Ico]
    have hsumIco : S.mult - 1 = ∑ i ∈ Finset.Ico 1 S.mult, (1 : Nat) := by
      rw [Finset.sum_const, hcard, smul_eq_mul, mul_one]
    have hle : ∑ i ∈ Finset.Ico 1 S.mult, (1 : Nat) ≤
        ∑ i ∈ Finset.Ico 1 S.mult, kunzOf S i := by
      apply Finset.sum_le_sum
      intro i hi
      rcases Finset.mem_Ico.mp hi with ⟨hi1, him⟩
      exact kunzOf_pos S hi1 him
    have hle2 : ∑ i ∈ Finset.Ico 1 S.mult, kunzOf S i ≤
        ∑ i ∈ Finset.range S.mult, kunzOf S i := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro i hi _
      exact Nat.zero_le _
    omega
  have hm_le : S.mult ≤ 14 := by
    have : S.mult - 1 ≤ 13 := by omega
    omega
  have hm0lt : S.mult - 2 < 13 := by omega
  have hsum_sk : (∑ j ∈ Finset.Ico (S.mult - (S.mult - 1)) S.mult, kunzOf S j) ≤ 13 := by
    have hcut : S.mult - (S.mult - 1) = 1 := by omega
    rw [hcut]
    have hle2 : ∑ i ∈ Finset.Ico 1 S.mult, kunzOf S i ≤
        ∑ i ∈ Finset.range S.mult, kunzOf S i := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro x hx; rw [Finset.mem_Ico] at hx; rw [Finset.mem_range]; omega
      · intro _ _ _; exact Nat.zero_le _
    omega
  have hmem := mem_allPairs_kunz_aux S hg (S.mult - 1) (by omega) 13 hsum_sk
  have hcode0 : kunzPartialCode S (S.mult - (S.mult - 1)) = 0 := by
    apply kunzPartialCode_zero S hg
    omega
  rw [hcode0] at hmem
  unfold censusPairs
  rw [List.mem_flatMap]
  refine ⟨S.mult - 2, List.mem_range.mpr hm0lt, ?_⟩
  have hm_eq : S.mult - 2 + 2 = S.mult := by omega
  have hm1 : S.mult - 2 + 2 - 1 = S.mult - 1 := by omega
  simpa [hm_eq, hm1] using hmem


lemma mem_censusPairs_spec {p : Nat × Nat} (hp : p ∈ censusPairs 13) :
    ∃ m0 < 13, p.1 = m0 + 2 ∧ 2 ≤ p.1 ∧ PartialOK p.1 p.2 p.1 ∧
      xget p.2 0 = 0 ∧
      _root_.NumericalSemigroup.Paper30Census.sumL (decodeCode p.1 p.2) ≤ 13 := by
  unfold censusPairs at hp
  rw [List.mem_flatMap] at hp
  rcases hp with ⟨m0, hm0, hpall⟩
  have hm0lt : m0 < 13 := List.mem_range.mp hm0
  let m := m0 + 2
  have hm_ge : 2 ≤ m := by omega
  have hsound := allPairs_sound m 13 0 hm_ge (le_rfl) hpall
    (PartialOK_initial m (by omega)) (by simp [xget])
  rcases hsound with ⟨hp1, hOK, hx0, hsum⟩
  have hsum0 : sumDigits 0 1 = 0 := by
    unfold sumDigits
    simp
  rw [hsum0] at hsum
  have hsum' : _root_.NumericalSemigroup.Paper30Census.sumL
      (decodeCode p.1 p.2) ≤ 13 := by
    rw [hp1]
    simpa using hsum
  have hOK' : PartialOK p.1 p.2 p.1 := by
    rw [hp1]
    exact hOK
  exact ⟨m0, hm0lt, hp1, by omega, hOK', hx0, hsum'⟩

lemma pair_validKunz {p : Nat × Nat} (hp : p ∈ censusPairs 13) :
    _root_.NumericalSemigroup.Paper30Census.validKunz p.1 (decodeCode p.1 p.2) = true := by
  rcases mem_censusPairs_spec hp with ⟨_, _, _, hm2, hOK, _, hsum⟩
  exact validKunz_decode_of_OK p.1 p.2 hm2 hOK hsum

lemma pairIsKunz {p : Nat × Nat} (hp : p ∈ censusPairs 13) :
    _root_.NumericalSemigroup.Paper30Census.IsKunzList p.1 (decodeCode p.1 p.2) :=
  (_root_.NumericalSemigroup.Paper30Census.validKunz_eq_true_iff p.1
    (decodeCode p.1 p.2)).mp (pair_validKunz hp) |>.1

noncomputable def nsOfPair (p : Nat × Nat) (hp : p ∈ censusPairs 13) : NS :=
  _root_.NumericalSemigroup.Paper30Census.nsOfCode p.1 (decodeCode p.1 p.2) (pairIsKunz hp)

lemma nsOfPair_mult {p : Nat × Nat} (hp : p ∈ censusPairs 13) :
    (nsOfPair p hp).mult = p.1 :=
  _root_.NumericalSemigroup.Paper30Census.nsOfCode_mult p.1 (decodeCode p.1 p.2) (pairIsKunz hp)

lemma nsOfPair_genus {p : Nat × Nat} (hp : p ∈ censusPairs 13) :
    (nsOfPair p hp).genus =
      _root_.NumericalSemigroup.Paper30Census.sumL (decodeCode p.1 p.2) :=
  _root_.NumericalSemigroup.Paper30Census.nsOfCode_genus p.1 (decodeCode p.1 p.2) (pairIsKunz hp)

lemma nsOfPair_genus_le {p : Nat × Nat} (hp : p ∈ censusPairs 13) :
    (nsOfPair p hp).genus ≤ 13 := by
  rw [nsOfPair_genus]
  rcases mem_censusPairs_spec hp with ⟨_, _, _, _, _, _, hsum⟩
  exact hsum

lemma kunzCode_nsOfPair {p : Nat × Nat} (hp : p ∈ censusPairs 13) :
    kunzCode (nsOfPair p hp) = p.2 := by
  let S := nsOfPair p hp
  rcases mem_censusPairs_spec hp with ⟨_, _, hp1, hm2, hOK, hx0, hsum⟩
  have hgS : S.genus ≤ 13 := nsOfPair_genus_le hp
  have hmS : S.mult = p.1 := nsOfPair_mult hp
  have hboundS : kunzCode S < 16 ^ p.1 := by
    rw [← hmS]
    unfold kunzCode
    apply packFun_lt
    intro i
    exact kunzOf_lt_16_of_genus_le S hgS i
  have hboundp : p.2 < 16 ^ p.1 := by
    rcases hOK with ⟨_, _, hbd, _⟩
    exact hbd
  apply eq_of_xget (a := kunzCode S) (b := p.2) hboundS hboundp
  intro j hj
  by_cases hj0 : j = 0
  · subst j
    rw [xget_kunzCode S hgS (by rw [hmS]; omega), kunzOf_zero S, hx0]
  · have hj1 : 1 ≤ j := by omega
    have hjS : j < S.mult := by rw [hmS]; exact hj
    rw [xget_kunzCode S hgS hjS, kunzOf_eq S hjS]
    -- relate to codeK of S
    have hlen : j - 1 < S.mult - 1 := by omega
    have hcodeK := _root_.NumericalSemigroup.Paper30Census.nsOfCode_codeK p.1
      (decodeCode p.1 p.2) (pairIsKunz hp)
    have hS_eq : S = _root_.NumericalSemigroup.Paper30Census.nsOfCode p.1
        (decodeCode p.1 p.2) (pairIsKunz hp) := rfl
    -- rewrite mult/dt using codeK_nth
    have hk := _root_.NumericalSemigroup.Paper30Census.codeK_nth S (j - 1) hlen
    have hdecode := nthDef_decodeCode p.1 p.2 (j - 1) (by omega)
    have hcodeKeq : _root_.NumericalSemigroup.Paper30Census.codeK S =
        decodeCode p.1 p.2 := by
      unfold S nsOfPair
      exact _root_.NumericalSemigroup.Paper30Census.nsOfCode_codeK p.1
        (decodeCode p.1 p.2) (pairIsKunz hp)
    rw [hcodeKeq, hdecode] at hk
    have hjsub : j - 1 + 1 = j := by omega
    have hk2 : xget p.2 j = S.kunzCoord ⟨j, hjS⟩ := by
      simpa [hjsub] using hk
    exact hk2.symm

lemma statsFromKunz_pair_eq_ns {p : Nat × Nat} (hp : p ∈ censusPairs 13) :
    statsFromKunz p.1 p.2 =
      { m := (nsOfPair p hp).mult, c := (nsOfPair p hp).conductor,
        q := (nsOfPair p hp).q, rho := (nsOfPair p hp).rho,
        e := (nsOfPair p hp).embeddingDim, n := (nsOfPair p hp).Pleft.card,
        ell := (nsOfPair p hp).L.card, pq := (nsOfPair p hp).p (nsOfPair p hp).q,
        dq := (nsOfPair p hp).dq } := by
  let S := nsOfPair p hp
  have hgS : S.genus ≤ 13 := nsOfPair_genus_le hp
  have h := statsFromKunz_kunzCode S hgS
  have hm := nsOfPair_mult hp
  have hc := kunzCode_nsOfPair hp
  simpa [S, hm, hc] using h

end CensusData
end Paper30
end NumericalSemigroup
