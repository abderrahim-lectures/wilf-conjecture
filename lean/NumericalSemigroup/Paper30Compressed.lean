import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.LinearAlgebra.Dimension.RankNullity
import NumericalSemigroup.MonomialQuotient

/-!
# Paper 30: the compressed pure-power monomial model

This module proves Proposition `prop:compressed-model` of
`papers/wilf-monomial-apery.tex` at the level of actual polynomial ideals
`P₀ = K[Y₁,…,Y_s]`, `J = (Y₁,…,Y_s)^q` and `J₀ = ⟨Y_i^q⟩`.

The proof is direct: stars-and-bars counts use Mathlib's
`Finset.finsuppAntidiag` cardinality and `Nat.sum_range_add_choose`, and the
criterion `J² = J J₀ ↔ 2q > s(q−1)` is a monomial-box argument.
-/

open scoped BigOperators

namespace NumericalSemigroup
namespace Paper30

noncomputable section

/-! ## Stars-and-bars counts in `s` variables -/

/-- Number of monomials of total degree exactly `d` in `s` variables. -/
def monoDeg (s d : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin s)).finsuppAntidiag d).card

/-- Number of monomials of total degree `< q` in `s` variables. -/
def monoCount (s q : ℕ) : ℕ :=
  ∑ d ∈ Finset.range q, monoDeg s d

lemma monoDeg_eq_choose (s d : ℕ) :
    monoDeg s d = (s + d - 1).choose d := by
  unfold monoDeg
  rw [Finset.card_finsuppAntidiag_nat_eq_choose]
  simp

lemma monoCount_eq_choose (s q : ℕ) (hs : 1 ≤ s) (hq : 1 ≤ q) :
    monoCount s q = (s + q - 1).choose s := by
  unfold monoCount
  calc
    (∑ d ∈ Finset.range q, monoDeg s d)
        = ∑ d ∈ Finset.range q, (s + d - 1).choose d := by
          apply Finset.sum_congr rfl
          intro d _
          rw [monoDeg_eq_choose]
    _ = ∑ d ∈ Finset.range q, (d + (s - 1)).choose (s - 1) := by
          apply Finset.sum_congr rfl
          intro d _
          have h1 : s + d - 1 = d + (s - 1) := by omega
          have h2 : (d + (s - 1)).choose d = (d + (s - 1)).choose (s - 1) := by
            have h := Nat.choose_symm (n := d + (s - 1)) (k := d) (by omega)
            have hsub : d + (s - 1) - d = s - 1 := by omega
            rw [hsub] at h
            exact h.symm
          rw [h1, ← h2]
    _ = ∑ d ∈ Finset.range ((q - 1) + 1), (d + (s - 1)).choose (s - 1) := by
          rw [Nat.sub_add_cancel hq]
    _ = (q - 1 + (s - 1) + 1).choose ((s - 1) + 1) :=
          Nat.sum_range_add_choose (q - 1) (s - 1)
    _ = (s + q - 1).choose s := by
          have hmain : q - 1 + (s - 1) + 1 = s + q - 1 := by omega
          have hsecond : (s - 1) + 1 = s := Nat.sub_add_cancel hs
          rw [hmain, hsecond]

/-- The degree-`d` fibre of `Fin s →₀ ℕ` is the antidiagonal finset. -/
def degreeFiberEquiv (s d : ℕ) :
    {e : Fin s →₀ ℕ // Finsupp.degree e = d} ≃
      ↥((Finset.univ : Finset (Fin s)).finsuppAntidiag d) where
  toFun e := ⟨e.1, by
    rw [Finset.mem_finsuppAntidiag]
    refine ⟨?_, Finset.subset_univ _⟩
    rw [← Finsupp.degree_eq_sum]
    exact e.2⟩
  invFun e := ⟨e.1, by
    rw [Finsupp.degree_eq_sum]
    exact (Finset.mem_finsuppAntidiag.mp e.2).1⟩
  left_inv e := by rfl
  right_inv e := by rfl

noncomputable instance instFintypeDegreeEq (s d : ℕ) :
    Fintype {e : Fin s →₀ ℕ // Finsupp.degree e = d} :=
  Fintype.ofEquiv _ (degreeFiberEquiv s d).symm

lemma card_degree_eq (s d : ℕ) :
    Fintype.card {e : Fin s →₀ ℕ // Finsupp.degree e = d} = monoDeg s d := by
  rw [Fintype.card_congr (degreeFiberEquiv s d), Fintype.card_coe]
  rfl

/-- Exponent vectors of total degree `< n`. -/
def goodDeg (s n : ℕ) : Set (Fin s →₀ ℕ) :=
  {e | Finsupp.degree e < n}

lemma goodDeg_factor {s n : ℕ} : ∀ {a b : Fin s →₀ ℕ},
    a + b ∈ goodDeg s n → b ∈ goodDeg s n := by
  intro a b hab
  have h : Finsupp.degree (a + b) = Finsupp.degree a + Finsupp.degree b := map_add _ _ _
  change Finsupp.degree (a + b) < n at hab
  change Finsupp.degree b < n
  omega

lemma finite_goodDeg (s n : ℕ) : (goodDeg s n).Finite := by
  let S : Finset (Fin s →₀ ℕ) :=
    (Finset.range n).biUnion (fun d => (Finset.univ : Finset (Fin s)).finsuppAntidiag d)
  refine (Finset.finite_toSet S).subset ?_
  intro e he
  simp only [S, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_range]
  refine ⟨Finsupp.degree e, he, ?_⟩
  rw [Finset.mem_finsuppAntidiag]
  refine ⟨?_, Finset.subset_univ _⟩
  rw [← Finsupp.degree_eq_sum]

noncomputable instance instFintypeGoodDeg (s n : ℕ) :
    Fintype {e : Fin s →₀ ℕ // e ∈ goodDeg s n} :=
  (finite_goodDeg s n).fintype

lemma card_goodDeg (s n : ℕ) :
    Fintype.card {e : Fin s →₀ ℕ // e ∈ goodDeg s n} = monoCount s n := by
  classical
  let equiv : {e : Fin s →₀ ℕ // e ∈ goodDeg s n} ≃
      Σ d : Fin n, {e : Fin s →₀ ℕ // Finsupp.degree e = d.1} :=
    { toFun := fun e => ⟨⟨Finsupp.degree e.1, e.2⟩, ⟨e.1, rfl⟩⟩
      invFun := fun x => ⟨x.2.1, by
        change Finsupp.degree x.2.1 < n
        rw [x.2.2]
        exact x.1.2⟩
      left_inv := fun e => rfl
      right_inv := fun x => by
        rcases x with ⟨⟨d, hd⟩, ⟨e, he⟩⟩
        dsimp at he
        subst he
        rfl }
  rw [Fintype.card_congr equiv, Fintype.card_sigma]
  calc
    (∑ d : Fin n, Fintype.card {e : Fin s →₀ ℕ // Finsupp.degree e = d.1})
        = ∑ d : Fin n, monoDeg s d.1 := by
          apply Finset.sum_congr rfl
          intro d _
          exact card_degree_eq s d.1
    _ = ∑ d ∈ Finset.range n, monoDeg s d := by
          rw [Fin.sum_univ_eq_sum_range (fun d => monoDeg s d) n]
    _ = monoCount s n := rfl

/-! ## Monomial ideals and products -/

/-- A set of exponents is upward closed under addition. -/
def IsUpward {σ : Type} (E : Set (σ →₀ ℕ)) : Prop :=
  ∀ {a : σ →₀ ℕ}, a ∈ E → ∀ b, a + b ∈ E

/-- The monomial ideal generated by the exponent set `E`. -/
def monoIdeal (K : Type*) [Field K] {σ : Type} (E : Set (σ →₀ ℕ)) :
    Ideal (MvPolynomial σ K) :=
  Ideal.span ((fun e : σ →₀ ℕ => MvPolynomial.monomial e (1 : K)) '' E)

lemma monomial_mem_monoIdeal_iff {K : Type*} [Field K] {σ : Type}
    {E : Set (σ →₀ ℕ)} (hE : IsUpward E) (e : σ →₀ ℕ) :
    MvPolynomial.monomial e (1 : K) ∈ monoIdeal K E ↔ e ∈ E := by
  classical
  rw [monoIdeal, MvPolynomial.mem_ideal_span_monomial_image]
  constructor
  · intro h
    have hsupp : e ∈ (MvPolynomial.monomial e (1 : K) : MvPolynomial σ K).support := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial]
      simp
    rcases h e hsupp with ⟨g, hg, hgle⟩
    obtain ⟨c, hgc⟩ := le_iff_exists_add.mp hgle
    rw [hgc]
    exact hE hg c
  · intro he xi hxi
    refine ⟨e, he, ?_⟩
    have hxi' : xi = e := by
      by_contra hne
      have hc : (MvPolynomial.monomial e (1 : K)).coeff xi = 0 := by
        rw [MvPolynomial.coeff_monomial]
        simp [hne]
      exact (MvPolynomial.mem_support_iff.mp hxi) hc
    subst hxi'
    exact le_rfl

lemma monoIdeal_eq_iff_of_upward {K : Type*} [Field K] {σ : Type}
    {E F : Set (σ →₀ ℕ)} (hE : IsUpward E) (hF : IsUpward F) :
    monoIdeal K E = monoIdeal K F ↔ E = F := by
  constructor
  · intro h
    ext e
    rw [← monomial_mem_monoIdeal_iff (K := K) hE e,
      ← monomial_mem_monoIdeal_iff (K := K) hF e, h]
  · intro h
    rw [h]

/-- Exponent set of the product of two monomial ideals. -/
def expProd {σ : Type} (E F : Set (σ →₀ ℕ)) : Set (σ →₀ ℕ) :=
  {e | ∃ a ∈ E, ∃ b ∈ F, a + b = e}

lemma monoIdeal_mul {K : Type*} [Field K] {σ : Type}
    (E F : Set (σ →₀ ℕ)) :
    monoIdeal K E * monoIdeal K F = monoIdeal K (expProd E F) := by
  unfold monoIdeal expProd
  rw [Ideal.span_mul_span]
  congr 1
  ext e
  constructor
  · rintro ⟨x, ⟨a, ha, rfl⟩, y, ⟨b, hb, rfl⟩, hxy⟩
    refine ⟨a + b, ⟨a, ha, b, hb, rfl⟩, ?_⟩
    rw [← hxy]
    change MvPolynomial.monomial (a + b) (1 : K) =
      MvPolynomial.monomial a (1 : K) * MvPolynomial.monomial b (1 : K)
    rw [MvPolynomial.monomial_mul_monomial]
    simp
  · rintro ⟨e, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    refine ⟨MvPolynomial.monomial a (1 : K), ⟨a, ha, rfl⟩,
      MvPolynomial.monomial b (1 : K), ⟨b, hb, rfl⟩, ?_⟩
    change MvPolynomial.monomial a (1 : K) * MvPolynomial.monomial b (1 : K) =
      MvPolynomial.monomial (a + b) (1 : K)
    rw [MvPolynomial.monomial_mul_monomial]
    simp

/-! ## The compressed exponent sets and the box criterion -/

/-- Exponent set of `(Y₁,…,Y_s)^q`: total degree at least `q`. -/
def expPow (s q : ℕ) : Set (Fin s →₀ ℕ) :=
  {e | q ≤ Finsupp.degree e}

/-- Exponent set of `⟨Y₁^q,…,Y_s^q⟩`: some coordinate at least `q`. -/
def expBox (s q : ℕ) : Set (Fin s →₀ ℕ) :=
  {e | ∃ i, q ≤ e i}

lemma expPow_upward (s q : ℕ) : IsUpward (expPow s q) := by
  rintro a ha b
  change q ≤ Finsupp.degree (a + b)
  have h : Finsupp.degree (a + b) = Finsupp.degree a + Finsupp.degree b := map_add _ _ _
  have ha' : q ≤ Finsupp.degree a := ha
  omega

lemma expBox_upward (s q : ℕ) : IsUpward (expBox s q) := by
  rintro a ⟨i, hi⟩ b
  refine ⟨i, ?_⟩
  have h : (a + b) i = a i + b i := rfl
  omega

lemma expProd_upward {σ : Type} {E F : Set (σ →₀ ℕ)} (hF : IsUpward F) :
    IsUpward (expProd E F) := by
  rintro e ⟨a, ha, b, hb, rfl⟩ c
  refine ⟨a, ha, b + c, hF hb c, ?_⟩
  abel

/-- Box vector lemma: if `2q ≤ s(q-1)`, there is a degree-`2q` exponent
vector all of whose coordinates are at most `q-1`. -/
lemma exists_box_vec : ∀ (s q : ℕ), 2 * q ≤ s * (q - 1) →
    ∃ e : Fin s → ℕ, (∀ i, e i ≤ q - 1) ∧ ∑ i, e i = 2 * q := by
  intro s
  induction s with
  | zero =>
      intro q h
      refine ⟨fun i => Fin.elim0 i, ?_, ?_⟩
      · intro i; exact Fin.elim0 i
      · simp; omega
  | succ s ih =>
      intro q h
      by_cases hle : 2 * q ≤ s * (q - 1)
      · obtain ⟨e, hb, hs⟩ := ih q hle
        let e' : Fin (s + 1) → ℕ :=
          Fin.snoc (α := fun _ => ℕ) (fun i => e i) 0
        refine ⟨e', ?_, ?_⟩
        · intro i
          refine Fin.lastCases ?_ ?_ i
          · simp [e', Fin.snoc_last]
          · intro j
            simp [e', Fin.snoc_castSucc]
            exact hb j
        · rw [Fin.sum_univ_castSucc]
          have hcast : ∀ j : Fin s, e' j.castSucc = e j := by
            intro j; simp [e', Fin.snoc_castSucc]
          rw [Finset.sum_congr rfl (fun j _ => hcast j)]
          simp [e', Fin.snoc_last, hs]
      · have hlt : s * (q - 1) < 2 * q := Nat.lt_of_not_ge hle
        have hq : 0 < q := by
          by_contra h0
          have : q = 0 := by omega
          subst this
          simp at hlt
        have hrpos : 0 < 2 * q - s * (q - 1) := by omega
        have hrle : 2 * q - s * (q - 1) ≤ q - 1 := by
          have hsucc : (s + 1) * (q - 1) = s * (q - 1) + (q - 1) := by ring
          omega
        let r := 2 * q - s * (q - 1)
        let e' : Fin (s + 1) → ℕ :=
          Fin.snoc (α := fun _ => ℕ) (fun _ : Fin s => q - 1) r
        refine ⟨e', ?_, ?_⟩
        · intro i
          refine Fin.lastCases ?_ ?_ i
          · simp [e', Fin.snoc_last, r]; omega
          · intro j
            simp [e', Fin.snoc_castSucc]
        · rw [Fin.sum_univ_castSucc]
          have hcast : ∀ j : Fin s, e' j.castSucc = q - 1 := by
            intro j; simp [e', Fin.snoc_castSucc]
          rw [Finset.sum_congr rfl (fun j _ => hcast j)]
          simp [e', Fin.snoc_last, r]
          omega

lemma exists_box_vec_finsupp (s q : ℕ) (h : 2 * q ≤ s * (q - 1)) :
    ∃ e : Fin s →₀ ℕ, (∀ i, e i ≤ q - 1) ∧ Finsupp.degree e = 2 * q := by
  obtain ⟨f, hf, hsum⟩ := exists_box_vec s q h
  let e : Fin s →₀ ℕ :=
    (Finsupp.equivFunOnFinite (α := Fin s) (M := ℕ)).symm f
  have he : ∀ i, e i = f i := by
    intro i
    exact congrFun ((Finsupp.equivFunOnFinite (α := Fin s) (M := ℕ)).apply_symm_apply f) i
  refine ⟨e, ?_, ?_⟩
  · intro i
    rw [he i]
    exact hf i
  · rw [Finsupp.degree_eq_sum]
    simp_rw [he]
    exact hsum

/-- The exponent-set box criterion:
`expPow s (2q) = expPow s q + expBox s q` iff `2q > s(q-1)`. -/
theorem expPow_two_eq_expProd_iff (s q : ℕ) (_hs : 1 ≤ s) (hq : 1 ≤ q) :
    expPow s (2 * q) = expProd (expPow s q) (expBox s q) ↔
      2 * q > s * (q - 1) := by
  constructor
  · intro heq
    by_contra hnot
    have hle : 2 * q ≤ s * (q - 1) := by omega
    obtain ⟨e, hb, hdeg⟩ := exists_box_vec_finsupp s q hle
    have he : e ∈ expPow s (2 * q) := by
      change 2 * q ≤ Finsupp.degree e
      omega
    rw [heq] at he
    rcases he with ⟨a, ha, b, hbBox, hab⟩
    rcases hbBox with ⟨i, hi⟩
    have hei : e i = a i + b i := by
      have h := DFunLike.ext_iff.mp hab i
      simpa using h.symm
    have := hb i
    omega
  · intro hcond
    ext e
    constructor
    · intro he
      have hdeg : 2 * q ≤ Finsupp.degree e := he
      have hex : ∃ i : Fin s, q ≤ e i := by
        by_contra hnone
        have hnone' : ∀ i : Fin s, ¬ q ≤ e i := not_exists.mp hnone
        have hall : ∀ i : Fin s, e i ≤ q - 1 := by
          intro i
          have := hnone' i
          omega
        have hsumle : Finsupp.degree e ≤ ∑ _i : Fin s, (q - 1) := by
          rw [Finsupp.degree_eq_sum]
          exact Finset.sum_le_sum (fun i _ => hall i)
        have hsumconst : ∑ _i : Fin s, (q - 1) = s * (q - 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          simp
        omega
      rcases hex with ⟨i, hi⟩
      let b : Fin s →₀ ℕ := Finsupp.single i q
      have hb_le : b ≤ e := by
        rw [Finsupp.single_le_iff]
        simpa [b] using hi
      obtain ⟨a, ha_sum⟩ := le_iff_exists_add.mp hb_le
      refine ⟨a, ?_, b, ?_, ?_⟩
      · change q ≤ Finsupp.degree a
        have hde : Finsupp.degree e = Finsupp.degree b + Finsupp.degree a := by
          rw [ha_sum, map_add]
        have hdb : Finsupp.degree b = q := by simp [b]
        omega
      · refine ⟨i, ?_⟩
        simp [b]
      · rw [ha_sum, add_comm]
    · rintro ⟨a, ha, b, hbBox, rfl⟩
      change 2 * q ≤ Finsupp.degree (a + b)
      have h : Finsupp.degree (a + b) = Finsupp.degree a + Finsupp.degree b := map_add _ _ _
      have ha' : q ≤ Finsupp.degree a := ha
      rcases hbBox with ⟨i, hi⟩
      have hbdeg : q ≤ Finsupp.degree b := le_trans hi (Finsupp.le_degree i b)
      omega

/-! ## The polynomial ideals `J` and `J₀` -/

/-- `J = (Y₁,…,Y_s)^q` in `K[Y₁,…,Y_s]`. -/
def Jpow (K : Type*) [Field K] (s q : ℕ) : Ideal (MvPolynomial (Fin s) K) :=
  MvPolynomial.idealOfVars (Fin s) K ^ q

/-- `J₀ = ⟨Y₁^q,…,Y_s^q⟩`. -/
def Jzero (K : Type*) [Field K] (s q : ℕ) : Ideal (MvPolynomial (Fin s) K) :=
  Ideal.span (Set.range (fun i : Fin s =>
    (MvPolynomial.X i : MvPolynomial (Fin s) K) ^ q))

lemma Jpow_eq_monoIdeal (K : Type*) [Field K] (s q : ℕ) :
    Jpow K s q = monoIdeal K (expPow s q) := by
  ext p
  rw [Jpow, monoIdeal, MvPolynomial.mem_ideal_span_monomial_image,
    MvPolynomial.mem_pow_idealOfVars_iff]
  constructor
  · intro h x hx
    exact ⟨x, h x hx, le_rfl⟩
  · rintro h x hx
    rcases h x hx with ⟨g, hg, hgx⟩
    have hg' : q ≤ Finsupp.degree g := hg
    obtain ⟨c, hgc⟩ := le_iff_exists_add.mp hgx
    have hdeg : Finsupp.degree (g + c) = Finsupp.degree g + Finsupp.degree c :=
      map_add _ _ _
    rw [hgc]
    omega

lemma Jzero_eq_monoIdeal (K : Type*) [Field K] (s q : ℕ) :
    Jzero K s q = monoIdeal K (expBox s q) := by
  classical
  have hgen : Set.range (fun i : Fin s =>
      (MvPolynomial.X i : MvPolynomial (Fin s) K) ^ q) =
      (fun e : Fin s →₀ ℕ => MvPolynomial.monomial e (1 : K)) ''
        {e | ∃ i : Fin s, e = Finsupp.single i q} := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨Finsupp.single i q, ⟨i, rfl⟩,
        (MvPolynomial.X_pow_eq_monomial).symm⟩
    · rintro ⟨e, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, MvPolynomial.X_pow_eq_monomial⟩
  ext p
  rw [Jzero, hgen, monoIdeal, MvPolynomial.mem_ideal_span_monomial_image,
    MvPolynomial.mem_ideal_span_monomial_image]
  constructor
  · intro h x hx
    rcases h x hx with ⟨g, ⟨i, rfl⟩, hgle⟩
    rw [Finsupp.single_le_iff] at hgle
    refine ⟨Finsupp.single i q, ?_, Finsupp.single_le_iff.mpr hgle⟩
    exact ⟨i, by simp⟩
  · intro h x hx
    rcases h x hx with ⟨g, ⟨i, hgi⟩, hgle⟩
    refine ⟨Finsupp.single i q, ⟨i, rfl⟩, ?_⟩
    rw [Finsupp.single_le_iff]
    have hgx : g i ≤ x i := hgle i
    omega

/-- **`J² = J J₀` iff `2q > s(q−1)`** at the level of ideals in
`K[Y₁,…,Y_s]`. -/
theorem Jpow_sq_eq_iff (K : Type*) [Field K] (s q : ℕ) (hs : 1 ≤ s) (hq : 1 ≤ q) :
    (Jpow K s q) ^ 2 = Jpow K s q * Jzero K s q ↔ 2 * q > s * (q - 1) := by
  have hsq : (Jpow K s q) ^ 2 = Jpow K s (2 * q) := by
    unfold Jpow
    rw [sq, ← pow_add]
    congr 1
    omega
  rw [hsq, Jpow_eq_monoIdeal K s q, Jzero_eq_monoIdeal K s q, monoIdeal_mul,
    Jpow_eq_monoIdeal K s (2 * q)]
  rw [monoIdeal_eq_iff_of_upward (expPow_upward s (2 * q))
    (expProd_upward (expBox_upward s q))]
  exact expPow_two_eq_expProd_iff s q hs hq

/-! ## Polynomial lengths `ℓ(P₀/J)` and `ℓ(J/J²)` -/

/-- `K`-dimension of `R/I`. -/
def ellPoly {K : Type*} [Field K] {σ : Type*} (I : Ideal (MvPolynomial σ K)) : ℕ :=
  Module.finrank K (MvPolynomial σ K ⧸ I)

/-- The submodule `I² ⊆ I` (with its `K`-vector-space structure). -/
def squareSubmodule {K : Type*} [Field K] {σ : Type*}
    (I : Ideal (MvPolynomial σ K)) : Submodule K I :=
  Submodule.comap ((I.restrictScalars K).subtype)
    (((I * I : Ideal (MvPolynomial σ K)).restrictScalars K))

lemma mem_squareSubmodule_iff {K : Type*} [Field K] {σ : Type*}
    (I : Ideal (MvPolynomial σ K)) (x : I) :
    x ∈ squareSubmodule I ↔ (x : MvPolynomial σ K) ∈ I * I := Iff.rfl

/-- `K`-dimension of `I/I²`. -/
def ellII2 {K : Type*} [Field K] {σ : Type*}
    (I : Ideal (MvPolynomial σ K)) : ℕ :=
  Module.finrank K (I ⧸ squareSubmodule I)

lemma Jpow_eq_badIdeal (K : Type*) [Field K] (s n : ℕ) :
    Jpow K s n = MonomialQuotient.badIdeal (K := K) (goodDeg s n) := by
  rw [Jpow_eq_monoIdeal]
  unfold monoIdeal MonomialQuotient.badIdeal
  congr 1
  ext e
  simp [expPow, goodDeg, MvPolynomial.single_eq_monomial]

lemma finite_quot_Jpow (K : Type*) [Field K] (s n : ℕ) :
    Module.Finite K (MvPolynomial (Fin s) K ⧸ Jpow K s n) := by
  classical
  rw [Jpow_eq_badIdeal]
  let b := MonomialQuotient.quotientBasis (K := K) (M := Fin s →₀ ℕ)
    (goodDeg s n) (fun {a b} hab => goodDeg_factor hab)
  exact Module.Finite.of_basis b

/-- The length of `P₀/J = K[Y₁,…,Y_s]/(Y₁,…,Y_s)^q` is the number of
monomials of degree `< q`, i.e. `C(s+q−1, s)`. -/
theorem ellPoly_Jpow (K : Type*) [Field K] (s q : ℕ) (hs : 1 ≤ s) (hq : 1 ≤ q) :
    ellPoly (Jpow K s q) = (s + q - 1).choose s := by
  classical
  rw [ellPoly]
  have hJ := Jpow_eq_badIdeal K s q
  let b := MonomialQuotient.quotientBasis (K := K) (M := Fin s →₀ ℕ)
    (goodDeg s q) (fun {a b} hab => goodDeg_factor hab)
  have hfin : Module.Finite K (MvPolynomial (Fin s) K ⧸ Jpow K s q) :=
    finite_quot_Jpow K s q
  rw [hJ, Module.finrank_eq_card_basis b]
  rw [card_goodDeg s q, monoCount_eq_choose s q hs hq]

/-- General exact-sequence dimension formula for `I/I²`:
`ℓ(I/I²) = ℓ(R/I²) − ℓ(R/I)`. -/
lemma ellII2_eq_finrank_sub {K : Type*} [Field K] {σ : Type*}
    (I : Ideal (MvPolynomial σ K))
    [Module.Finite K (MvPolynomial σ K ⧸ I ^ 2)] :
    ellII2 I = Module.finrank K (MvPolynomial σ K ⧸ I ^ 2) -
      Module.finrank K (MvPolynomial σ K ⧸ I) := by
  classical
  let g : MvPolynomial σ K ⧸ I ^ 2 →ₗ[K] MvPolynomial σ K ⧸ I :=
    (Ideal.Quotient.factorₐ K (Ideal.pow_le_self two_ne_zero)).toLinearMap
  have hg_surj : Function.Surjective g := by
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨Ideal.Quotient.mk (I ^ 2) x, ?_⟩
    rfl
  let φ : I →ₗ[K] MvPolynomial σ K ⧸ I ^ 2 :=
    (Ideal.Quotient.mkₐ K (I ^ 2)).toLinearMap.comp
      (Submodule.subtype (I.restrictScalars K))
  have hφ_mem : ∀ x : I, φ x ∈ LinearMap.ker g := by
    intro x
    change g (Ideal.Quotient.mk (I ^ 2) (x : MvPolynomial σ K)) = 0
    change Ideal.Quotient.mk I (x : MvPolynomial σ K) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr x.2
  let ψ : I →ₗ[K] LinearMap.ker g :=
    LinearMap.codRestrict (LinearMap.ker g) φ hφ_mem
  have hψ_surj : Function.Surjective ψ := by
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hx : x ∈ I := by
      have h : Ideal.Quotient.mk I x = 0 := hy
      exact Ideal.Quotient.eq_zero_iff_mem.mp h
    refine ⟨⟨x, hx⟩, ?_⟩
    rfl
  have hker : LinearMap.ker ψ = squareSubmodule I := by
    ext x
    constructor
    · intro hx
      have hval : φ x = 0 := by
        have := congrArg Subtype.val hx
        simpa [ψ] using this
      change Ideal.Quotient.mk (I ^ 2) (x : MvPolynomial σ K) = 0 at hval
      have hv : (x : MvPolynomial σ K) ∈ I ^ 2 :=
        Ideal.Quotient.eq_zero_iff_mem.mp hval
      rw [pow_two] at hv
      exact (mem_squareSubmodule_iff I x).mpr hv
    · intro hx
      apply Subtype.ext
      change Ideal.Quotient.mk (I ^ 2) (x : MvPolynomial σ K) = 0
      have hx2 : (x : MvPolynomial σ K) ∈ I ^ 2 := by
        rw [pow_two]
        exact (mem_squareSubmodule_iff I x).mp hx
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hx2
  have hker_fin : Module.finrank K (LinearMap.ker g) = ellII2 I := by
    let e := LinearMap.quotKerEquivOfSurjective ψ hψ_surj
    rw [hker] at e
    exact (LinearEquiv.finrank_eq e).symm
  have hquot : Module.finrank K
      ((MvPolynomial σ K ⧸ I ^ 2) ⧸ LinearMap.ker g) =
      Module.finrank K (MvPolynomial σ K ⧸ I) := by
    rw [LinearEquiv.finrank_eq g.quotKerEquivRange]
    have htop : LinearMap.range g = ⊤ := LinearMap.range_eq_top.mpr hg_surj
    rw [htop]
    exact finrank_top K (MvPolynomial σ K ⧸ I)
  have hrn := Submodule.finrank_quotient_add_finrank (R := K)
    (M := MvPolynomial σ K ⧸ I ^ 2) (LinearMap.ker g)
  rw [hquot, hker_fin] at hrn
  omega

/-- The length of `J/J²` for `J = (Y₁,…,Y_s)^q` is
`C(s+2q−1, s) − C(s+q−1, s)`. -/
theorem ellII2_Jpow (K : Type*) [Field K] (s q : ℕ) (hs : 1 ≤ s) (hq : 1 ≤ q) :
    ellII2 (Jpow K s q) =
      (s + 2 * q - 1).choose s - (s + q - 1).choose s := by
  have hsq : (Jpow K s q) ^ 2 = Jpow K s (2 * q) := by
    unfold Jpow
    rw [sq, ← pow_add]
    congr 1
    omega
  have : Module.Finite K (MvPolynomial (Fin s) K ⧸ (Jpow K s q) ^ 2) := by
    rw [hsq]
    exact finite_quot_Jpow K s (2 * q)
  rw [ellII2_eq_finrank_sub (I := Jpow K s q)]
  change Module.finrank K (MvPolynomial (Fin s) K ⧸ (Jpow K s q) ^ 2) -
      Module.finrank K (MvPolynomial (Fin s) K ⧸ Jpow K s q) = _
  rw [hsq]
  have h2 : ellPoly (Jpow K s (2 * q)) = (s + 2 * q - 1).choose s :=
    ellPoly_Jpow K s (2 * q) (by omega) (by omega)
  have h1 : ellPoly (Jpow K s q) = (s + q - 1).choose s := ellPoly_Jpow K s q hs hq
  rw [← h2, ← h1]
  rfl

/-- Hockey-stick/box identity of Proposition `rec:s4-prop71` in the compressed
case: under `2q > s(q−1)`,
`C(s+2q−1,s) = s·C(s+q−1,s) + q^s`. -/
lemma choose_compressed_identity (s q : ℕ) (hs : 1 ≤ s) (hq : 1 ≤ q)
    (hcond : 2 * q > s * (q - 1)) :
    (s + 2 * q - 1).choose s = s * (s + q - 1).choose s + q ^ s := by
  by_cases hq1 : q = 1
  · subst hq1
    have hs' : s + 2 * 1 - 1 = s + 1 := by omega
    have hs'' : s + 1 - 1 = s := by omega
    rw [hs', show s + 1 * 1 - 1 = s by omega,
      Nat.choose_succ_self_right, Nat.choose_self]
    simp
  · by_cases hs1 : s = 1
    · subst hs1
      have hL : (1 + 2 * q - 1).choose 1 = 2 * q := by
        rw [show 1 + 2 * q - 1 = 2 * q by omega, Nat.choose_one_right]
      have hR : (1 + q - 1).choose 1 = q := by
        rw [show 1 + q - 1 = q by omega, Nat.choose_one_right]
      rw [hL, hR]
      simp
      ring
    · by_cases hs2 : s = 2
      · subst hs2
        have hL : (2 + 2 * q - 1).choose 2 = (2 * q + 1).choose 2 := by
          congr 1; omega
        have hR : (2 + q - 1).choose 2 = (q + 1).choose 2 := by
          congr 1; omega
        rw [hL, hR]
        have hquad : ∀ q' : ℕ, (2 * q' + 1).choose 2 =
            2 * (q' + 1).choose 2 + q' ^ 2 := by
          intro q'
          induction q' with
          | zero => norm_num
          | succ q' ih =>
              have hstep1 : (2 * (q' + 1) + 1).choose 2 =
                  (2 * q' + 1).choose 2 + (2 * q' + 1) + (2 * q' + 2) := by
                rw [show 2 * (q' + 1) + 1 = (2 * q' + 2) + 1 by omega]
                rw [Nat.choose_succ_succ (2 * q' + 2) 1]
                rw [Nat.choose_one_right]
                rw [show 2 * q' + 2 = (2 * q' + 1) + 1 by omega]
                rw [Nat.choose_succ_succ (2 * q' + 1) 1]
                rw [Nat.choose_one_right]
                norm_num
                omega
              have hstep2 : (q' + 1 + 1).choose 2 =
                  (q' + 1).choose 2 + (q' + 1) := by
                rw [show q' + 1 + 1 = (q' + 1) + 1 by omega]
                rw [Nat.choose_succ_succ (q' + 1) 1]
                rw [Nat.choose_one_right]
                simp only [Nat.succ_eq_add_one, Nat.reduceAdd]
                omega
              rw [hstep1, hstep2, ih]
              ring
        exact hquad q
      · have hs3 : 3 ≤ s := by omega
        have hq2 : 2 ≤ q := by omega
        have hqle : q ≤ 2 := by
          by_contra hqgt
          have hq3 : 3 ≤ q := by omega
          have hmul : 3 * (q - 1) ≤ s * (q - 1) :=
            Nat.mul_le_mul_right (q - 1) hs3
          have h3 : 2 * q ≤ 3 * (q - 1) := by omega
          have : 2 * q ≤ s * (q - 1) := le_trans h3 hmul
          omega
        have hqeq : q = 2 := by omega
        have hseq : s = 3 := by
          subst hqeq
          omega
        subst hqeq
        subst hseq
        decide

/-- **Proposition `prop:compressed-model`** (with `s ≥ 1, q ≥ 1`):
the two length formulas, the ideal criterion `J² = J J₀ ↔ 2q > s(q−1)`,
and the box identity when the criterion holds. -/
theorem prop_compressed_model (K : Type*) [Field K] (s q : ℕ)
    (hs : 1 ≤ s) (hq : 1 ≤ q) :
    ellPoly (Jpow K s q) = (s + q - 1).choose s ∧
    ellII2 (Jpow K s q) =
      (s + 2 * q - 1).choose s - (s + q - 1).choose s ∧
    ((Jpow K s q) ^ 2 = Jpow K s q * Jzero K s q ↔ 2 * q > s * (q - 1)) ∧
    (2 * q > s * (q - 1) →
      ellII2 (Jpow K s q) - s * ellPoly (Jpow K s q) =
        q ^ s - ellPoly (Jpow K s q)) := by
  refine ⟨ellPoly_Jpow K s q hs hq, ellII2_Jpow K s q hs hq,
    Jpow_sq_eq_iff K s q hs hq, ?_⟩
  intro hcond
  have hid := choose_compressed_identity s q hs hq hcond
  rw [ellII2_Jpow K s q hs hq, ellPoly_Jpow K s q hs hq]
  rw [hid]
  omega

end

end Paper30
end NumericalSemigroup
