import NumericalSemigroup.Paper20Core
import NumericalSemigroup.Paper15TypeICore
import NumericalSemigroup.Paper28KneserLevel

/-!
# Paper 20: statement findings and errata

* `lem:kdc` is **false as printed**: the all-divisor form is refuted by the
  kernel-checked witness `S = <4,6,17,19>` (`kneserFalseNS`).  The corrected
  form is stated via the Kneser minimum and proved from
  `Sumsets.cor_kneserlevel`.
* `lem:feasible` needs the side condition `c = s0 + 1 -> a,b ≤ q-2`; the
  bare three-value condition is refuted at `(q,a,b,c) = (4,1,3,1)`.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup

namespace NumericalSemigroup
namespace Paper20

noncomputable section

/-! ## Level–deficit dictionary -/

/-- For a nonzero residue below `m`, the cumulative level index `ℓ_i` is
`q - d_i`. -/
lemma ell_eq_q_sub_deficit (S : NS) {i : ℕ} (hi1 : 1 ≤ i) (him : i < S.mult) :
    Sumsets.ell S i = S.q - Paper9.deficit S i := by
  have hw : Sumsets.wRes S i = Paper9.aperyW S i := by
    rw [Sumsets.wRes_eq_aperyRep S him, Paper9.aperyW_of_lt him]
  have hk := Paper9.aperyW_eq_residue_add_mul_kunzK him
  have hdelta : (i + S.rho) / S.mult = Paper9.deltaBit S i := by
    unfold Paper9.deltaBit Paper9.rstar
    by_cases h : S.mult ≤ i + S.rho
    · have hgt : S.mult - 1 - S.rho < i := by omega
      have hnot : ¬ i ≤ S.mult - 1 - S.rho := by omega
      rw [if_neg hnot]
      have hlt : i + S.rho < 2 * S.mult := by
        have := S.rho_lt_mult
        omega
      have hltdiv : (i + S.rho) / S.mult < 2 := by
        rw [Nat.div_lt_iff_lt_mul S.mult_pos]
        omega
      have hpos : 1 ≤ (i + S.rho) / S.mult := by
        rw [Nat.le_div_iff_mul_le S.mult_pos]
        simpa using h
      omega
    · have hle : i ≤ S.mult - 1 - S.rho := by omega
      rw [if_pos hle]
      exact Nat.div_eq_of_lt (by omega)
  have hkb := Paper9.kunzK_le_bcoef hi1 him
  have hbq := Paper9.bcoef_eq_q_sub_deltaBit S i
  have hkdef : Paper9.kunzK S i + Paper9.deficit S i = Paper9.bcoef S i := by
    change Paper9.kunzK S i + (Paper9.bcoef S i - Paper9.kunzK S i) = Paper9.bcoef S i
    exact Nat.add_sub_of_le hkb
  have hsum : Paper9.kunzK S i + Paper9.deltaBit S i + Paper9.deficit S i = S.q := by
    have hq1 : 1 ≤ S.q := S.q_pos
    have hδ := Paper9.deltaBit_le_one S i
    -- reorder `k + δ + d = (k + d) + δ = b + δ`
    have hreord : Paper9.kunzK S i + Paper9.deltaBit S i + Paper9.deficit S i =
        (Paper9.kunzK S i + Paper9.deficit S i) + Paper9.deltaBit S i := by omega
    rw [hreord, hkdef, hbq]
    omega
  calc
    Sumsets.ell S i = (Paper9.aperyW S i + S.rho) / S.mult := by
      rw [Sumsets.ell, hw]
    _ = (i + S.mult * Paper9.kunzK S i + S.rho) / S.mult := by rw [hk]
    _ = ((i + S.rho) + Paper9.kunzK S i * S.mult) / S.mult := by
      congr 1; ring
    _ = (i + S.rho) / S.mult + Paper9.kunzK S i :=
      Nat.add_mul_div_right _ _ S.mult_pos
    _ = Paper9.kunzK S i + Paper9.deltaBit S i := by rw [hdelta]; omega
    _ = S.q - Paper9.deficit S i := by omega

/-- Paper 20's deficit form `L_r = {0} ∪ {i : d_i ≥ q-r}`. -/
def Ldef (S : NS) (r : ℕ) : Finset ℕ :=
  insert 0 ((Paper9.nonzeroResidues S).filter
    (fun i => S.q - r ≤ Paper9.deficit S i))

/-- `L_r` agrees with `Sumsets.Lcum S r`. -/
lemma Lcum_eq_Ldef (S : NS) (hq : 2 ≤ S.q) {r : ℕ} (hr : r ≤ S.q) :
    Sumsets.Lcum S r = Ldef S r := by
  classical
  ext x
  by_cases hx0 : x = 0
  · subst x
    simp [Sumsets.mem_Lcum, Ldef, S.mult_pos, Sumsets.ell_zero]
  · have hxpos : 0 < x := Nat.pos_of_ne_zero hx0
    constructor
    · intro hx
      have hx' := (Sumsets.mem_Lcum S r x).mp hx
      by_cases hxm : x < S.mult
      · have hr1 : 1 ≤ x := by omega
        have hd := ell_eq_q_sub_deficit S hr1 hxm
        have hdle : Paper9.deficit S x ≤ S.q - 1 :=
          Paper9.deficit_le_pred hr1 hxm hq
        apply Finset.mem_insert.mpr
        right
        apply Finset.mem_filter.mpr
        refine ⟨Paper9.mem_nonzeroResidues.mpr ⟨hr1, hxm⟩, ?_⟩
        omega
      · have hmem : x < S.mult := hx'.1
        omega
    · intro hx
      rcases Finset.mem_insert.mp hx with hzero | hfilt
      · omega
      · have hf := Finset.mem_filter.mp hfilt
        obtain ⟨hr1, hxm⟩ := Paper9.mem_nonzeroResidues.mp hf.1
        apply (Sumsets.mem_Lcum S r x).mpr
        refine ⟨hxm, ?_⟩
        have hd := ell_eq_q_sub_deficit S hr1 hxm
        have hdle : Paper9.deficit S x ≤ S.q - 1 :=
          Paper9.deficit_le_pred hr1 hxm hq
        omega

/-! ## The printed all-divisor Kneser lemma is false -/

/-- The printed `lem:kdc` with an arbitrary admissible divisor `d`. -/
def KDCPrinted : Prop :=
  ∀ (S : NS) (a b : ℕ),
    1 ≤ a → 1 ≤ b → a + b + 1 ≤ S.q - 1 →
    ∀ d : ℕ, d ∣ S.mult → d < S.mult →
      ¬ (S.mult / d) ∣ (S.mult - 1 - S.rho) →
      d * (((Ldef S a).card + d - 1) / d +
        ((Ldef S b).card + d - 1) / d - 1) ≤ (Ldef S (a + b + 1)).card

/-- **Erratum for `lem:kdc`**: the printed all-divisor inequality is false.
The witness is `S = <4,6,17,19>` with `a=b=1`, `r=3`, `d=1`. -/
theorem lem_kdc_printed_false : ¬ KDCPrinted := by
  intro h
  let S := Paper15.TypeI.kneserFalseNS
  have hq : S.q = 4 := Paper15.TypeI.kneserFalse_q
  have hm : S.mult = 4 := Paper15.TypeI.kneserFalse_mult
  have hr := Paper15.TypeI.kneserFalse_rho
  have hL1 : Sumsets.Lcum S 1 = {0, 2} := Paper15.TypeI.kneserFalse_L1
  have hL3 : Sumsets.Lcum S 3 = {0, 2} := Paper15.TypeI.kneserFalse_L3
  have hLdef1 : Ldef S 1 = {0, 2} := by
    rw [← Lcum_eq_Ldef S (by omega) (by omega)]
    exact hL1
  have hLdef3 : Ldef S 3 = {0, 2} := by
    rw [← Lcum_eq_Ldef S (by omega) (by omega)]
    exact hL3
  have hq2 : 2 ≤ S.q := by omega
  have hd := h S 1 1 le_rfl le_rfl (by omega) 1 (one_dvd _) (by omega)
    (by
      rw [hm, hr]
      norm_num)
  rw [hLdef1, hLdef3] at hd
  norm_num at hd

/-- Corrected `lem:kdc`: the Kneser minimum bound for cumulative level sets,
proved from `Sumsets.cor_kneserlevel` (Kneser's theorem in the stabilizer
form is the explicit hypothesis `KneserBoundNat`). -/
def KDCStatement : Prop :=
  ∀ (S : NS) (a b : ℕ),
    1 ≤ a → 1 ≤ b → a + b + 1 ≤ S.q - 1 →
    Sumsets.KneserBoundNat S.mult →
    Sumsets.mu S.mult (Sumsets.Lcum S a).card (Sumsets.Lcum S b).card ≤
      (Sumsets.Lcum S (a + b + 1)).card

/-- **Corrected `lem:kdc`**, proved from the Kneser lower bound
`Sumsets.cor_kneserlevel`. -/
theorem lem_kdc_corrected : KDCStatement := by
  intro S a b ha hb hab hK
  exact Sumsets.cor_kneserlevel S hK a b hab

/-! ## `lem:feasible` side-condition and counterexample -/

/-- The three-value condition alone is not sufficient: at
`(q,a,b,c)=(4,1,3,1)` it holds but admissibility fails. -/
theorem lem_feasible_printed_bare_condition_false :
    ¬ (∀ q a b c : ℕ, 2 ≤ q → a ≤ q - 1 → b ≤ q - 1 → c ≤ q - 1 →
      (((c : ℤ) = (a : ℤ) + (b : ℤ) - (q : ℤ) - 1 ∨
        (c : ℤ) = (a : ℤ) + (b : ℤ) - (q : ℤ) ∨
        (c : ℤ) = (a : ℤ) + (b : ℤ) - (q : ℤ) + 1) →
        Admissible q a b c)) := by
  intro h
  have h3 : (1 : ℤ) = (1 : ℤ) + (3 : ℤ) - (4 : ℤ) + 1 := by norm_num
  have hadm := h 4 1 3 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (Or.inr (Or.inr h3))
  have hnot : ¬ Admissible 4 1 3 1 := by
    intro ha
    have h' := (lem_feasible (q := 4) (a := 1) (b := 3) (c := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mp ha
    norm_num at h'
  exact hnot hadm

end

end Paper20
end NumericalSemigroup
