import Mathlib

open scoped BigOperators

namespace NumericalSemigroup.Paper18StrongOffsets

def weightedOffsets (B : ℕ) (cs : List ℕ) : ℕ :=
  (cs.mapIdx fun i c => c * B ^ (i + 1)).sum

def encodedOffsetSum (K B : ℕ) (cs : List ℕ) : ℕ :=
  cs.sum * (1 + K * B ^ cs.length) + weightedOffsets B cs

def lowDigits (cs : List ℕ) : List ℕ := cs.sum :: cs.dropLast

def highPart (K : ℕ) (cs : List ℕ) : ℕ := cs.sum * K + cs.getLastD 0

lemma weightedOffsets_concat (B : ℕ) (cs : List ℕ) (a : ℕ) :
    weightedOffsets B (cs ++ [a]) = weightedOffsets B cs + a * B ^ (cs.length + 1) := by
  simp [weightedOffsets, List.mapIdx_concat, List.sum_append]

lemma weightedOffsets_eq_dropLast_add_getLast (B : ℕ) (cs : List ℕ) :
    weightedOffsets B cs = weightedOffsets B cs.dropLast +
      cs.getLastD 0 * B ^ cs.length := by
  induction cs using List.reverseRecOn with
  | nil => simp [weightedOffsets, List.getLastD]
  | append_singleton cs a ih =>
      rw [weightedOffsets_concat]
      simp

lemma ofDigits_lowDigits (B : ℕ) (cs : List ℕ) :
    Nat.ofDigits B (lowDigits cs) = cs.sum + weightedOffsets B cs.dropLast := by
  simp [lowDigits, weightedOffsets, Nat.ofDigits_eq_sum_mapIdx, List.mapIdx_cons]

lemma encodedOffsetSum_eq (K B : ℕ) (cs : List ℕ) :
    encodedOffsetSum K B cs = Nat.ofDigits B (lowDigits cs) +
      B ^ cs.length * highPart K cs := by
  simp only [encodedOffsetSum]
  rw [weightedOffsets_eq_dropLast_add_getLast B cs, ofDigits_lowDigits B cs]
  simp only [highPart]
  ring

end NumericalSemigroup.Paper18StrongOffsets

namespace NumericalSemigroup.Paper18StrongOffsets

lemma lowDigits_length {cs : List ℕ} (hc : cs ≠ []) :
    (lowDigits cs).length = cs.length := by
  simp only [lowDigits, List.length_cons, List.length_dropLast]
  have h := List.length_pos_iff_ne_nil.mpr hc
  omega

lemma lowDigits_lt {K B : ℕ} {cs : List ℕ} (hB : B = K + 1)
    (hsum : cs.sum ≤ K) (hcs : ∀ c ∈ cs, c ≤ K) :
    ∀ l ∈ lowDigits cs, l < B := by
  intro l hl
  simp only [lowDigits, List.mem_cons] at hl
  rcases hl with rfl | hl
  · omega
  · have h := hcs l (List.mem_of_mem_dropLast hl)
    omega

lemma eq_of_sum_eq_and_dropLast_eq {cs ds : List ℕ}
    (hcs : cs ≠ []) (hds : ds ≠ []) (hsum : cs.sum = ds.sum)
    (hdrop : cs.dropLast = ds.dropLast) : cs = ds := by
  induction cs using List.reverseRecOn generalizing ds with
  | nil => exact (hcs rfl).elim
  | append_singleton cs a ih =>
      cases ds using List.reverseRecOn with
      | nil => exact (hds rfl).elim
      | append_singleton ds b ihds =>
          simp only [List.dropLast_concat] at hdrop
          have hcd : cs = ds := hdrop
          subst ds
          simp only [List.sum_append, List.sum_cons, List.sum_nil] at hsum
          have hab : a = b := by omega
          subst b
          rfl

lemma encodedOffsetSum_injective {K B : ℕ} {cs ds : List ℕ}
    (hB : B = K + 1) (hK : 0 < K) (hcsne : cs ≠ []) (hdsne : ds ≠ [])
    (hlen : cs.length = ds.length) (hsumcs : cs.sum ≤ K) (hsumds : ds.sum ≤ K)
    (hcs : ∀ c ∈ cs, c ≤ K) (hds : ∀ d ∈ ds, d ≤ K)
    (h : encodedOffsetSum K B cs = encodedOffsetSum K B ds) : cs = ds := by
  have hB1 : 1 < B := by omega
  have hwcs := lowDigits_lt hB hsumcs hcs
  have hwds := lowDigits_lt hB hsumds hds
  have hlencs := lowDigits_length hcsne
  have hlends := lowDigits_length hdsne
  have hltcs : Nat.ofDigits B (lowDigits cs) < B ^ cs.length := by
    rw [← hlencs]
    exact Nat.ofDigits_lt_base_pow_length hB1 hwcs
  have hltds : Nat.ofDigits B (lowDigits ds) < B ^ cs.length := by
    rw [hlen, ← hlends]
    exact Nat.ofDigits_lt_base_pow_length hB1 hwds
  have hmod := congrArg (fun n : ℕ => n % B ^ cs.length) h
  rw [encodedOffsetSum_eq K B cs, encodedOffsetSum_eq K B ds] at hmod
  rw [← hlen] at hmod
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hltcs,
    Nat.mod_eq_of_lt hltds] at hmod
  have hlow : lowDigits cs = lowDigits ds :=
    Nat.ofDigits_inj_of_len_eq hB1 (hlencs.trans (hlen.trans hlends.symm)) hwcs hwds hmod
  change cs.sum :: cs.dropLast = ds.sum :: ds.dropLast at hlow
  injection hlow with hsum hdrop
  exact eq_of_sum_eq_and_dropLast_eq hcsne hdsne hsum hdrop

end NumericalSemigroup.Paper18StrongOffsets

namespace NumericalSemigroup.Paper18StrongOffsets

open scoped BigOperators

lemma weightedOffsets_ofFn (B h : ℕ) (c : Fin h → ℕ) :
    weightedOffsets B (List.ofFn c) = ∑ i : Fin h, c i * B ^ (i.val + 1) := by
  unfold weightedOffsets
  simp [List.mapIdx_eq_ofFn, List.sum_ofFn, Fin.eta]

def multiplicityList {h : ℕ} (s : Multiset (Fin h)) : List ℕ :=
  List.ofFn fun i => Multiset.count i s

lemma multiplicityList_length {h : ℕ} (s : Multiset (Fin h)) :
    (multiplicityList s).length = h := by
  simp [multiplicityList]

lemma multiplicityList_sum {h : ℕ} (s : Multiset (Fin h)) :
    (multiplicityList s).sum = s.card := by
  classical
  simpa [multiplicityList, List.sum_ofFn] using
    (Multiset.sum_count_eq_card (s := (Finset.univ : Finset (Fin h))) (m := s) (by simp))

lemma multiplicityList_count_le {h K : ℕ} {s : Multiset (Fin h)}
    (hs : s.card ≤ K) : ∀ c ∈ multiplicityList s, c ≤ K := by
  intro c hc
  rcases List.mem_ofFn.mp hc with ⟨i, rfl⟩
  exact (Multiset.count_le_card i s).trans hs

/-- The explicit offsets of Paper 18, indexed from `1` through `h`. -/
def strongOffset (K h i : ℕ) : ℕ :=
  1 + K * (K + 1) ^ h + (K + 1) ^ i

/-- The offset sum computed from multiplicity counts. -/
def countOffsetSum {h : ℕ} (K : ℕ) (s : Multiset (Fin h)) : ℕ :=
  ∑ i : Fin h, Multiset.count i s * strongOffset K h (i.val + 1)

lemma countOffsetSum_eq_encoded {h : ℕ} (K : ℕ) (s : Multiset (Fin h)) :
    countOffsetSum K s = encodedOffsetSum K (K + 1) (multiplicityList s) := by
  classical
  unfold countOffsetSum encodedOffsetSum
  conv_lhs =>
    enter [2, i]
    rw [strongOffset, mul_add]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  have hweighted := weightedOffsets_ofFn (K + 1) h (fun i => Multiset.count i s)
  rw [← hweighted, multiplicityList_length, multiplicityList_sum]
  have hcard : (∑ i : Fin h, Multiset.count i s) = s.card := by
    simpa using (Multiset.sum_count_eq_card
      (s := (Finset.univ : Finset (Fin h))) (m := s) (by simp))
  rw [hcard]
  rfl

lemma countOffsetSum_injective {h K : ℕ} (hK : 0 < K) (hh : 0 < h)
    {s t : Multiset (Fin h)} (hs : s.card ≤ K) (ht : t.card ≤ K)
    (heq : countOffsetSum K s = countOffsetSum K t) : s = t := by
  classical
  have henc : encodedOffsetSum K (K + 1) (multiplicityList s) =
      encodedOffsetSum K (K + 1) (multiplicityList t) := by
    rw [← countOffsetSum_eq_encoded, ← countOffsetSum_eq_encoded]
    exact heq
  have hlen : (multiplicityList s).length = (multiplicityList t).length := by
    rw [multiplicityList_length, multiplicityList_length]
  have hsne : multiplicityList s ≠ [] := by
    rw [← List.length_pos_iff_ne_nil, multiplicityList_length]
    exact hh
  have htne : multiplicityList t ≠ [] := by
    rw [← List.length_pos_iff_ne_nil, multiplicityList_length]
    exact hh
  have hsums : (multiplicityList s).sum ≤ K := by
    rw [multiplicityList_sum]
    exact hs
  have hsumt : (multiplicityList t).sum ≤ K := by
    rw [multiplicityList_sum]
    exact ht
  have hlists := encodedOffsetSum_injective (cs := multiplicityList s)
    (ds := multiplicityList t) rfl hK hsne htne hlen hsums hsumt
    (multiplicityList_count_le hs) (multiplicityList_count_le ht) henc
  apply Multiset.ext.mpr
  intro i
  have hf : (fun i : Fin h => Multiset.count i s) =
      (fun i : Fin h => Multiset.count i t) := List.ofFn_injective hlists
  exact congrFun hf i

end NumericalSemigroup.Paper18StrongOffsets

namespace NumericalSemigroup.Paper18StrongOffsets

/-- Indexed multiset sums determine the multiset for all cardinals at most `K`. -/
def SumDistinct {ι : Type*} (f : ι → ℕ) (K : ℕ) : Prop :=
  ∀ s t : Multiset ι, s.card ≤ K → t.card ≤ K →
    (s.map f).sum = (t.map f).sum → s = t

/-- Value multiset sums determine the multiset for multisets drawn from `range f`. -/
def ValueSumDistinct {ι : Type*} (f : ι → ℕ) (K : ℕ) : Prop :=
  ∀ s t : Multiset ℕ, (∀ x ∈ s, x ∈ Set.range f) →
    (∀ x ∈ t, x ∈ Set.range f) → s.card ≤ K → t.card ≤ K →
      s.sum = t.sum → s = t

def mappedOffsetSum {h : ℕ} (K : ℕ) (s : Multiset (Fin h)) : ℕ :=
  (s.map fun i => strongOffset K h (i.val + 1)).sum

lemma mappedOffsetSum_eq_countOffsetSum {h : ℕ} (K : ℕ) (s : Multiset (Fin h)) :
    mappedOffsetSum K s = countOffsetSum K s := by
  classical
  unfold mappedOffsetSum countOffsetSum
  rw [Finset.sum_multiset_map_count]
  refine (Finset.sum_subset (Finset.subset_univ _) ?_).trans ?_
  · intro i hi hnot
    have hi' : i ∉ s := by simpa using hnot
    simp [Multiset.count_eq_zero.mpr hi']
  · apply Finset.sum_congr rfl
    intro i hi
    simp

lemma strongOffset_sumDistinct {h K : ℕ} (hK : 0 < K) (hh : 0 < h) :
    SumDistinct (fun i : Fin h => strongOffset K h (i.val + 1)) K := by
  intro s t hs ht heq
  apply countOffsetSum_injective hK hh hs ht
  rw [← mappedOffsetSum_eq_countOffsetSum, ← mappedOffsetSum_eq_countOffsetSum]
  exact heq

lemma strongOffset_injective {K h : ℕ} (hK : 0 < K) :
    Function.Injective (fun i : Fin h => strongOffset K h (i.val + 1)) := by
  intro i j hij
  apply Fin.ext
  change 1 + K * (K + 1) ^ h + (K + 1) ^ (i.val + 1) =
    1 + K * (K + 1) ^ h + (K + 1) ^ (j.val + 1) at hij
  have hpow : (K + 1) ^ (i.val + 1) = (K + 1) ^ (j.val + 1) :=
    Nat.add_left_cancel hij
  have hexp := Nat.pow_right_injective (a := K + 1) (by omega) hpow
  omega

lemma valueSumDistinct_of_injective {ι : Type*} [Nonempty ι]
    (f : ι → ℕ) (K : ℕ) (hf : Function.Injective f)
    (h : SumDistinct f K) : ValueSumDistinct f K := by
  classical
  intro s t hsrange htrange hs ht heq
  let s' := s.map (Function.invFun f)
  let t' := t.map (Function.invFun f)
  have hmap_s : s'.map f = s := by
    dsimp [s']
    rw [Multiset.map_map]
    simpa using Multiset.map_congr (s := s) (t := s)
      (f := f ∘ Function.invFun f) (g := id) rfl
      (fun x hx => Function.invFun_eq (hsrange x hx))
  have hmap_t : t'.map f = t := by
    dsimp [t']
    rw [Multiset.map_map]
    simpa using Multiset.map_congr (s := t) (t := t)
      (f := f ∘ Function.invFun f) (g := id) rfl
      (fun x hx => Function.invFun_eq (htrange x hx))
  have hcard_s : s'.card ≤ K := by simpa [s'] using hs
  have hcard_t : t'.card ≤ K := by simpa [t'] using ht
  have hst : s' = t' := h s' t' hcard_s hcard_t (by rw [hmap_s, hmap_t]; exact heq)
  calc
    s = s'.map f := hmap_s.symm
    _ = t'.map f := by rw [hst]
    _ = t := hmap_t

/-- **Lemma `lem:strongoffset`**, for multisets of the explicit offset values. -/
lemma strongOffset_valueSumDistinct {h K : ℕ} (hK : 0 < K) (hh : 0 < h) :
    ValueSumDistinct (fun i : Fin h => strongOffset K h (i.val + 1)) K := by
  letI : Nonempty (Fin h) := Fin.pos_iff_nonempty.mp hh
  exact valueSumDistinct_of_injective _ K (strongOffset_injective hK)
    (strongOffset_sumDistinct hK hh)

end NumericalSemigroup.Paper18StrongOffsets

#print axioms NumericalSemigroup.Paper18StrongOffsets.strongOffset_sumDistinct
#print axioms NumericalSemigroup.Paper18StrongOffsets.strongOffset_injective
#print axioms NumericalSemigroup.Paper18StrongOffsets.strongOffset_valueSumDistinct
