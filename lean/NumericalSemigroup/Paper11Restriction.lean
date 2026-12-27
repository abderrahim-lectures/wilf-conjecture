import NumericalSemigroup.Paper9Core
import NumericalSemigroup.Paper9SparseBridge

/-!
# Paper 11: restrictions on minimal-depth counterexamples

The arithmetic core of `prop:restriction` is proved first over the integers.
It is then applied to the conductor truncation of a minimal-depth Wilf
counterexample.  The depth-three input remains the explicit project predicate
`Paper7.RecQ3W0Nonneg`, exactly as in `Paper7.thm_topheavy`.
-/

open scoped BigOperators
open Finset

namespace NumericalSemigroup
namespace Paper11

noncomputable section

/-- Integer arithmetic in the proof of Paper 11, `prop:restriction`. -/
lemma restriction_arithmetic
    (q m e n p a H ell ellT : ℤ)
    (hq : 4 ≤ q) (_hmpos : 0 < m) (he : 0 < e) (hn : 1 ≤ n)
    (hp : 0 ≤ p) (ha : 1 ≤ a)
    (hm : m = H + a + p) (heq : e = n + p)
    (hdiff : e * H - m - a * ellT < 0)
    (hTell : ellT = ell - H) (hTlow : q - 1 ≤ ellT)
    (hWilf : e * ell < q * m) (hqe : q > e) :
    q * a > e * (n - 1) := by
  -- Positivity facts used in the three multiplication steps.
  have hq0 : 0 < q := by omega
  have hqe0 : 0 < q - e := by omega
  have ha0 : 0 < a := by omega
  -- The truncation inequality, after `ellT=ell-H`.
  have hpre : H * (e + a) < m + a * ell := by
    rw [hTell] at hdiff
    nlinarith [hdiff]
  -- Multiply by `e>0`, then use `e*ell<q*m` multiplied by `a>0`.
  have hpreE := mul_lt_mul_of_pos_left hpre he
  have hWilfA := mul_lt_mul_of_pos_left hWilf ha0
  have hfirst : e * H * (e + a) < m * (e + q * a) := by
    nlinarith [hpreE, hWilfA]
  -- Substitute `m=H+a+p` and rearrange the first inequality.
  have hsecond : m * (e * (e - 1) - a * (q - e)) <
      e * (e + a) * (p + a) := by
    rw [hm] at hfirst ⊢
    nlinarith [hfirst]
  -- The lower bound `ellT≥q-1` gives the third strict inequality.
  have hellow : H + (q - 1) ≤ ell := by linarith
  have hellowE := mul_le_mul_of_nonneg_left hellow (le_of_lt he)
  have hthird0 : e * (H + (q - 1)) < q * m := lt_of_le_of_lt hellowE hWilf
  have hthird : e * (q - 1 - p - a) < (q - e) * m := by
    rw [hm] at hthird0 ⊢
    nlinarith [hthird0]
  -- Use the paper's abbreviations for the two case splits.
  let den : ℤ := e * (e - 1) - a * (q - e)
  let u : ℤ := q - 1 - p - a
  have hsecond' : m * den < e * (e + a) * (p + a) := by
    exact hsecond
  have hthird' : e * u < (q - e) * m := by
    exact hthird
  -- Assume the asserted strict inequality fails.
  by_contra hnot
  have hassume : q * a ≤ e * (n - 1) := le_of_not_gt hnot
  by_cases hden : den ≤ 0
  · -- If `den≤0`, then `a(q-e)≥e(e-1)`, while `a(q-e)<qa`.
    have hden' : e * (e - 1) ≤ a * (q - e) := by
      dsimp [den] at hden
      nlinarith [hden]
    have hnle : e * (n - 1) ≤ e * (e - 1) := by
      apply mul_le_mul_of_nonneg_left _ (le_of_lt he)
      nlinarith [heq, hp]
    have hae : 0 < a * e := mul_pos ha0 he
    nlinarith [hden', hnle, hae, hassume]
  · have hdenpos : 0 < den := lt_of_not_ge hden
    by_cases hu : u ≤ 0
    · -- Here `a≥q-e+n-1`; multiplication by `q` gives a positive margin.
      have haLower : q - e + n - 1 ≤ a := by
        dsimp [u] at hu
        nlinarith [hu, heq]
      have haLowerQ := mul_le_mul_of_nonneg_left haLower (le_of_lt hq0)
      have hprod : 0 < (q - e) * (q + n - 1) := by
        apply mul_pos hqe0
        nlinarith [hn, hq0]
      nlinarith [haLowerQ, hprod, hassume]
    · have hupos : 0 < u := lt_of_not_ge hu
      -- Multiply the second inequality by `q-e>0` and the third by `den>0`.
      have hmulSecond := mul_lt_mul_of_pos_right hsecond' hqe0
      have hmulThird := mul_lt_mul_of_pos_right hthird' hdenpos
      have hchain : e * (u * den) <
          e * ((e + a) * (p + a) * (q - e)) := by
        nlinarith [hmulSecond, hmulThird]
      -- Cancel the positive common factor `e`.
      have huineq : u * den < (e + a) * (p + a) * (q - e) := by
        exact (mul_lt_mul_iff_of_pos_left he).mp hchain
      -- The polynomial identity converts this into a nonnegative quantity.
      have hpoly : u * den - (e + a) * (p + a) * (q - e) =
          (q - 1) * (e * (n - 1) - q * a) := by
        dsimp [u, den]
        rw [heq]
        ring
      have hnonneg : 0 ≤ (q - 1) * (e * (n - 1) - q * a) := by
        apply mul_nonneg (by omega)
        nlinarith [hassume]
      nlinarith [huineq, hpoly, hnonneg]


/-- Apéry elements lying below the conductor. -/
noncomputable def leftApery (S : NS) : Finset ℕ :=
  S.apery.filter (fun x => x < S.conductor)

/-- The below-conductor Apéry set is the union of levels `0,...,q-1`. -/
lemma leftApery_eq_biUnion (S : NS) :
    leftApery S = (Finset.range S.q).biUnion (fun j => S.Xlevel j) := by
  classical
  ext x
  constructor
  · intro hx
    have hx' := Finset.mem_filter.mp hx
    have hap : x ∈ S.apery := hx'.1
    have hxc : x < S.conductor := hx'.2
    let j := N2Assembly.levelOf S x
    have hlev : S.inLevel j x := N2Assembly.inLevel_levelOf hap
    have hj : j < S.q := by
      by_contra hnot
      have hjq : S.q ≤ j := by omega
      have hmul := Nat.mul_le_mul_right S.mult hjq
      have hlow := hlev.1
      have hc : S.conductor ≤ x := by
        rw [S.conductor_eq_q_mul_sub_rho]
        exact le_trans (Nat.sub_le_sub_right hmul S.rho) hlow
      omega
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj,
      (S.mem_Xlevel).2 ⟨hap, hlev⟩⟩
  · intro hx
    obtain ⟨j, hj, hxX⟩ := Finset.mem_biUnion.mp hx
    have hjlt : j < S.q := Finset.mem_range.mp hj
    have hx' := (S.mem_Xlevel).1 hxX
    apply Finset.mem_filter.mpr
    refine ⟨hx'.1, ?_⟩
    have hmul : (j + 1) * S.mult ≤ S.q * S.mult :=
      Nat.mul_le_mul_right S.mult (by omega)
    have hup := hx'.2.2
    have hc : (j + 1) * S.mult - S.rho ≤ S.conductor := by
      rw [S.conductor_eq_q_mul_sub_rho]
      exact Nat.sub_le_sub_right hmul S.rho
    omega

/-- The cardinality of the below-conductor Apéry set is `H`. -/
lemma leftApery_card (S : NS) :
    (leftApery S).card = Paper7.H S := by
  classical
  rw [leftApery_eq_biUnion S, Finset.card_biUnion]
  · unfold Paper7.H
    apply Finset.sum_congr rfl
    intro j hj
    have hjlt : j < S.q := Finset.mem_range.mp hj
    simp [NS.alpha, hjlt]
  · intro i hi j hj hij
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hxi hxj
    exact hij (Section5.inLevel_unique ((S.mem_Xlevel).1 hxi).2
      ((S.mem_Xlevel).1 hxj).2)

/-- Zero belongs to the below-conductor Apéry set. -/
lemma zero_mem_leftApery (S : NS) : 0 ∈ leftApery S := by
  exact Finset.mem_filter.mpr ⟨(S.mem_apery).2 S.isApery_zero, S.conductor_pos⟩


/-- Positive deficit at a nonzero residue is equivalent to its Apéry
representative lying below the conductor. -/
lemma deficit_pos_iff_aperyW_lt_conductor {S : NS} {r : ℕ}
    (hr1 : 1 ≤ r) (hrm : r < S.mult) :
    0 < Paper9.deficit S r ↔ Paper9.aperyW S r < S.conductor := by
  classical
  constructor
  · intro hd
    -- The residue fiber in `L` has cardinality `d_r`, hence is nonempty.
    have hcard : 0 < (S.L.filter (fun x => x % S.mult = r)).card := by
      rw [Paper9.L_count_residue_eq_deficit hr1 hrm]
      exact hd
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hcard
    have hx' := Finset.mem_filter.mp hx
    have hxL := (S.mem_L).1 hx'.1
    -- Minimality of the Apéry representative gives `w_r≤x<c`.
    have hwx : Paper9.aperyW S r ≤ x :=
      (Paper9.mem_iff_aperyW_le hrm hx'.2).1 hxL.1
    omega
  · intro hwc
    -- Conversely, `w_r` itself is an element of that residue fiber in `L`.
    have hwL : Paper9.aperyW S r ∈ S.L :=
      (S.mem_L).2 ⟨Paper9.aperyW_mem hrm, hwc⟩
    have hwmem : Paper9.aperyW S r ∈
        S.L.filter (fun x => x % S.mult = r) :=
      Finset.mem_filter.mpr ⟨hwL, Paper9.aperyW_mod hrm⟩
    have hcard : 0 < (S.L.filter (fun x => x % S.mult = r)).card :=
      Finset.card_pos.mpr ⟨Paper9.aperyW S r, hwmem⟩
    rwa [Paper9.L_count_residue_eq_deficit hr1 hrm] at hcard

/-- Residue representatives give a bijection between positive-deficit
residues and nonzero below-conductor Apéry elements. -/
lemma positiveDeficitResidues_card (S : NS) :
    (Paper9.positiveDeficitResidues S).card = ((leftApery S).erase 0).card := by
  classical
  apply Finset.card_nbij (fun r => Paper9.aperyW S r)
  · -- Map a positive-deficit residue to its nonzero Apéry representative.
    intro r hr
    have hr' := Paper9.mem_positiveDeficitResidues.mp hr
    have hwc := (deficit_pos_iff_aperyW_lt_conductor hr'.1 hr'.2.1).mp hr'.2.2
    have hwne : Paper9.aperyW S r ≠ 0 := by
      intro hw0
      have hmod := Paper9.aperyW_mod hr'.2.1
      rw [hw0, Nat.zero_mod] at hmod
      omega
    exact Finset.mem_erase.mpr ⟨hwne, Finset.mem_filter.mpr
      ⟨Paper9.aperyW_apery hr'.2.1, hwc⟩⟩
  · -- Equality of representatives forces equality of their residues modulo `m`.
    intro r1 hr1 r2 hr2 heq
    have hr1' := Paper9.mem_positiveDeficitResidues.mp hr1
    have hr2' := Paper9.mem_positiveDeficitResidues.mp hr2
    have hmod1 := Paper9.aperyW_mod hr1'.2.1
    have hmod2 := Paper9.aperyW_mod hr2'.2.1
    change Paper9.aperyW S r1 = Paper9.aperyW S r2 at heq
    rw [heq] at hmod1
    omega
  · -- Every nonzero below-conductor Apéry element is hit by its own residue.
    intro x hx
    have hx' := Finset.mem_erase.mp hx
    have hxleft := Finset.mem_filter.mp hx'.2
    let r := x % S.mult
    have hrm : r < S.mult := Nat.mod_lt x S.mult_pos
    have hrep : Paper9.aperyW S r = x :=
      Paper9.aperyW_mod_eq_of_mem_apery hxleft.1
    have hr1 : 1 ≤ r := by
      by_contra hnot
      have hr0 : r = 0 := by omega
      apply hx'.1
      calc
        x = Paper9.aperyW S r := hrep.symm
        _ = 0 := by rw [hr0, Paper9.aperyW_zero]
    have hd : 0 < Paper9.deficit S r :=
      (deficit_pos_iff_aperyW_lt_conductor hr1 hrm).2 (by
        rw [hrep]
        exact hxleft.2)
    exact ⟨r, Paper9.mem_positiveDeficitResidues.mpr ⟨hr1, hrm, hd⟩, hrep⟩

/-- Paper 11's identity `H=h+1`, with `h=#{r:d_r>0}`. -/
lemma H_eq_one_add_positiveDeficitResidues_card (S : NS) :
    Paper7.H S = (Paper9.positiveDeficitResidues S).card + 1 := by
  have hc := positiveDeficitResidues_card S
  have hz := zero_mem_leftApery S
  have he := Finset.card_erase_of_mem hz
  have hl := leftApery_card S
  have hpos := Paper7.one_le_H S S.q_pos
  omega

/-- The two cardinality identities at the start of `prop:restriction`. -/
lemma restriction_h_identities (S : NS) (hq : 2 ≤ S.q) :
    let h := (Paper9.positiveDeficitResidues S).card
    h = S.mult - 1 - S.p S.q - S.alpha S.q ∧ Paper7.H S = h + 1 := by
  intro h
  have hH := H_eq_one_add_positiveDeficitResidues_card S
  have hm := (Paper7.lem_rewrite S hq).1
  dsimp [h]
  constructor <;> omega


/-- The strict arithmetic consequence in `prop:restriction`, stated with the
project's explicit depth-three recalled input. -/
theorem restriction_q_alpha (h3 : Paper7.RecQ3W0Nonneg) (S : NS)
    (hmin : Paper7.IsMinimalCounterexample S) (hqe : S.embeddingDim < S.q) :
    (S.q : ℤ) * (S.alpha S.q : ℤ) >
      (S.embeddingDim : ℤ) * ((S.Pleft.card : ℤ) - 1) := by
  -- Minimal-depth counterexamples have depth at least four and `alpha_q≥1`.
  obtain ⟨hq, ha⟩ := Paper7.thm_topheavy h3 S hmin
  let T := GeneralTruncation.truncNS S hq
  have hTq : T.q = S.q - 1 := GeneralTruncation.truncNS_q S hq
  -- Depth minimality forces the conductor truncation to have `W(T)≥0`.
  have hTnonneg : 0 ≤ T.W := by
    by_contra hnot
    have hneg : T.W < 0 := lt_of_not_ge hnot
    have hle := hmin.2 T hneg
    rw [hTq] at hle
    omega
  -- Substitute the exact Wilf difference under truncation.
  have hdiff := Paper7.truncNS_W_sub S hq
  have hdiffneg : (S.embeddingDim : ℤ) * (Paper7.H S : ℤ) -
      (S.mult : ℤ) - (S.alpha S.q : ℤ) * (T.L.card : ℤ) < 0 := by
    have hW := hmin.1
    dsimp [T] at hdiff ⊢
    linarith [hdiff, hW, hTnonneg]
  -- The truncated length is `ell-H` and is at least `q-1`.
  have hLdiff := Paper7.truncNS_L_card_diff S hq
  have hTell : (T.L.card : ℤ) = (S.L.card : ℤ) - (Paper7.H S : ℤ) := by
    dsimp [T] at hLdiff ⊢
    linarith
  have hTlowNat : S.q - 1 ≤ T.L.card := by
    rw [show T.L.card = (S.q - 1) + Paper9.delta S hq from
      Paper9.L_trunc_card_eq S hq]
    omega
  have hTlow' : ((S.q - 1 : ℕ) : ℤ) ≤ (T.L.card : ℤ) := by
    exact_mod_cast hTlowNat
  have hTlow : (S.q : ℤ) - 1 ≤ (T.L.card : ℤ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ S.q)] at hTlow'
    norm_num at hTlow'
    linarith
  -- From `W(S)<0` and `c≤qm`, obtain `e*ell<q*m`.
  have hcNat : S.conductor ≤ S.q * S.mult := by
    have hc := S.conductor_add_rho
    omega
  have hcZ : (S.conductor : ℤ) ≤ (S.q : ℤ) * (S.mult : ℤ) := by
    exact_mod_cast hcNat
  have hWilf : (S.embeddingDim : ℤ) * (S.L.card : ℤ) <
      (S.q : ℤ) * (S.mult : ℤ) := by
    have hW := hmin.1
    unfold NS.W at hW
    nlinarith [hW, hcZ]
  -- Cast the two completion identities from `lem:rewrite`.
  have hmNat := (Paper7.lem_rewrite S (by omega : 2 ≤ S.q)).1
  have heqNat := (Paper7.lem_rewrite S (by omega : 2 ≤ S.q)).2.2.2
  have hm : (S.mult : ℤ) = (Paper7.H S : ℤ) +
      (S.alpha S.q : ℤ) + (S.p S.q : ℤ) := by exact_mod_cast hmNat
  have heq : (S.embeddingDim : ℤ) = (S.Pleft.card : ℤ) +
      (S.p S.q : ℤ) := by exact_mod_cast heqNat
  -- Apply the proved integer arithmetic core.
  exact restriction_arithmetic
    (S.q : ℤ) (S.mult : ℤ) (S.embeddingDim : ℤ) (S.Pleft.card : ℤ)
    (S.p S.q : ℤ) (S.alpha S.q : ℤ) (Paper7.H S : ℤ)
    (S.L.card : ℤ) (T.L.card : ℤ)
    (by exact_mod_cast hq) (by exact_mod_cast S.mult_pos)
    (by exact_mod_cast Paper31.one_le_embeddingDim S)
    (by exact_mod_cast Paper7.one_le_Pleft_card S (by omega : 2 ≤ S.q))
    (by positivity) (by exact_mod_cast ha) hm heq hdiffneg hTell hTlow hWilf
    (by exact_mod_cast hqe)

/-- **Paper 11, `prop:restriction`**.  The count `h` is represented exactly by
`Paper9.positiveDeficitResidues S`. -/
theorem prop_restriction (h3 : Paper7.RecQ3W0Nonneg) (S : NS)
    (hmin : Paper7.IsMinimalCounterexample S) :
    (Paper9.positiveDeficitResidues S).card =
        S.mult - 1 - S.p S.q - S.alpha S.q ∧
      Paper7.H S = (Paper9.positiveDeficitResidues S).card + 1 ∧
      (S.embeddingDim < S.q →
        (S.q : ℤ) * (S.alpha S.q : ℤ) >
          (S.embeddingDim : ℤ) * ((S.Pleft.card : ℤ) - 1)) := by
  have hq := (Paper7.thm_topheavy h3 S hmin).1
  have hh := restriction_h_identities S (by omega : 2 ≤ S.q)
  dsimp only at hh
  exact ⟨hh.1, hh.2, fun hqe => restriction_q_alpha h3 S hmin hqe⟩


end
end Paper11
end NumericalSemigroup
