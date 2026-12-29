import NumericalSemigroup.Paper15GeneralKReduction
/-!
# Paper 15: Golomb-span bound

The pair-sum hypothesis is stated on the full `Sym2` finset, so doubles are
included exactly as in `lem:golombspan`.
-/

namespace Paper15.Concentrated

/-- All unordered pair sums, including doubles, are distinct on `Δ`. -/
def DistinctPairSums (Δ : Finset ℕ) : Prop :=
  Set.InjOn GeneralK.pairSum (Δ.sym2 : Set (Sym2 ℕ))

/-- Strictly ordered pairs of indices in `Fin n`. -/
abbrev OrderedPairs (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

/-- A collision of positive differences gives a collision of unordered pair
sums.  Strict monotonicity rules out the swapped `Sym2` alternative. -/
lemma indices_eq_of_difference_eq {n : ℕ} {Δ : Finset ℕ}
    (hΔ : DistinctPairSums Δ) (f : Fin n → ℕ) (hf : StrictMono f)
    (hfmem : ∀ i, f i ∈ Δ) {i j k l : Fin n} (hij : i < j) (hkl : k < l)
    (hdiff : f j - f i = f l - f k) : i = k ∧ j = l := by
  have hfij : f i < f j := hf hij
  have hfkl : f k < f l := hf hkl
  have hsum : f j + f k = f l + f i := by omega
  have hp : Sym2.mk (f j) (f k) ∈ Δ.sym2 := by
    rw [Finset.mk_mem_sym2_iff]
    exact ⟨hfmem j, hfmem k⟩
  have hq : Sym2.mk (f l) (f i) ∈ Δ.sym2 := by
    rw [Finset.mk_mem_sym2_iff]
    exact ⟨hfmem l, hfmem i⟩
  have heq : Sym2.mk (f j) (f k) = Sym2.mk (f l) (f i) := by
    apply hΔ hp hq
    simpa [GeneralK.pairSum] using hsum
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨hjl, hki⟩ | ⟨hji, hkl'⟩
  · exact ⟨(hf.injective hki).symm, hf.injective hjl⟩
  · exfalso
    omega

/-- The positive difference attached to a strictly ordered pair, viewed as
an element of the ambient interval `[1, f(last) - f(0)]`. -/
def differenceIcc {t : ℕ} {Δ : Finset ℕ}
    (f : Fin (t + 1) → ℕ) (hf : StrictMono f) (hfmem : ∀ i, f i ∈ Δ)
    (p : OrderedPairs (t + 1)) :
    ↥(Finset.Icc 1 (f (Fin.last t) - f 0)) := by
  refine ⟨f p.1.2 - f p.1.1, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
  · have h := hf p.2
    omega
  · have h0 := hf.monotone (Fin.zero_le p.1.1)
    have hlast := hf.monotone (Fin.le_last p.1.2)
    omega

lemma differenceIcc_injective {t : ℕ} {Δ : Finset ℕ}
    (hΔ : DistinctPairSums Δ) (f : Fin (t + 1) → ℕ) (hf : StrictMono f)
    (hfmem : ∀ i, f i ∈ Δ) :
    Function.Injective (differenceIcc f hf hfmem) := by
  intro p q h
  have hd : f p.1.2 - f p.1.1 = f q.1.2 - f q.1.1 := congrArg Subtype.val h
  have hi := indices_eq_of_difference_eq hΔ f hf hfmem p.2 q.2 hd
  apply Subtype.ext
  exact Prod.ext hi.1 hi.2

/-- **Paper 15, `lem:golombspan`.** If all pair sums on `Δ` are distinct,
then any strictly increasing `(t+1)`-element future chain in `Δ` has span at
least `C(t+1,2)`. -/
theorem lem_golombspan {t : ℕ} {Δ : Finset ℕ}
    (hΔ : DistinctPairSums Δ) (f : Fin (t + 1) → ℕ) (hf : StrictMono f)
    (hfmem : ∀ i, f i ∈ Δ) :
    f 0 + Nat.choose (t + 1) 2 ≤ f (Fin.last t) := by
  have hcard := Fintype.card_le_of_injective (differenceIcc f hf hfmem)
    (differenceIcc_injective hΔ f hf hfmem)
  change (Fintype.card {p : Fin (t + 1) × Fin (t + 1) // p.1 < p.2}) ≤ _ at hcard
  rw [Fintype.card_subtype (fun p : Fin (t + 1) × Fin (t + 1) => p.1 < p.2),
    Fintype.card_product_filter_lt, Fintype.card_fin] at hcard
  rw [Fintype.card_coe, Nat.card_Icc] at hcard
  simp only [Nat.add_sub_cancel] at hcard
  have h0last : f 0 ≤ f (Fin.last t) := hf.monotone (Fin.le_last 0)
  omega

/-- The equivalent doubled-span inequality `2(f_t-f_0) ≥ t(t+1)` over `ℤ`. -/
theorem lem_golombspan_two_mul {t : ℕ} {Δ : Finset ℕ}
    (hΔ : DistinctPairSums Δ) (f : Fin (t + 1) → ℕ) (hf : StrictMono f)
    (hfmem : ∀ i, f i ∈ Δ) :
    ((t : ℤ) * ((t : ℤ) + 1)) ≤
      2 * ((f (Fin.last t) : ℤ) - (f 0 : ℤ)) := by
  have h := lem_golombspan hΔ f hf hfmem
  have hZ : (f 0 : ℤ) + (Nat.choose (t + 1) 2 : ℤ) ≤ (f (Fin.last t) : ℤ) := by
    exact_mod_cast h
  have hc : 2 * (Nat.choose (t + 1) 2 : ℤ) = (t : ℤ) * ((t : ℤ) + 1) := by
    exact_mod_cast (by
      simpa [Nat.mul_comm] using Nat.two_mul_choose_two (t + 1))
  linarith

end Paper15.Concentrated

#print axioms Paper15.Concentrated.lem_golombspan
#print axioms Paper15.Concentrated.lem_golombspan_two_mul
