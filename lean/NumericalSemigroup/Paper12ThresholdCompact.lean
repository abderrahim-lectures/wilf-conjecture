import NumericalSemigroup.Paper12ThresholdData

-- The bounded Diophantine case split below is intentionally kernel-checked.
set_option maxHeartbeats 1000000

namespace NumericalSemigroup.Paper12ThresholdData

/-- Bounded Diophantine core, with the degree and code differences isolated. -/
lemma threshold_linear_aux (dd dc k : ℤ)
    (hdd0 : -23 ≤ dd) (hdd23 : dd ≤ 23)
    (hdc0 : -191102976 < dc) (hdc : dc < 191102976)
    (hk : dd * 1643762763044 + 1000 * dc = k * 1461141688539) :
    dd = 0 ∧ dc = 0 := by
  -- Reduce the equation modulo `1000`, recorded without a `%` operation.
  obtain ⟨z, hz⟩ : ∃ z : ℤ, 44 * dd - 539 * k = 1000 * z := by
    -- Use `g₀ = 1000·1643762763+44` and `m = 1000·1461141688+539`.
    refine ⟨k * 1461141688 - dd * 1643762763 - dc, ?_⟩
    -- Expanding this witness gives precisely the input equation.
    linarith [hk]
  -- Multiply by `859`, the inverse of `539` modulo `1000`.
  obtain ⟨u, hu⟩ : ∃ u : ℤ, k = 796 * dd + 1000 * u := by
    -- This explicit witness is the inverse calculation, with no modular tactic.
    refine ⟨37 * dd - 463 * k - 859 * z, ?_⟩
    linarith [hz]
  -- The code bound and the original equation bound the quotient by `26`.
  have hk0 : -26 ≤ k := by omega
  have hk26 : k ≤ 26 := by omega
  -- The `47` degree cases now have tiny coefficients; only zero survives.
  interval_cases dd <;> omega

/-- Abstract linear-arithmetic core of the compact residue certificate. -/
lemma threshold_linear_core
    (d e c f k : ℤ)
    (hd0 : 0 ≤ d) (hd23 : d ≤ 23)
    (he0 : 0 ≤ e) (he23 : e ≤ 23)
    (hc0 : 0 ≤ c) (hc : c < 191102976)
    (hf0 : 0 ≤ f) (hf : f < 191102976)
    (hk : d * 1643762763044 + 1000 * c -
      (e * 1643762763044 + 1000 * f) = k * 1461141688539) :
    d * 1643762763044 + 1000 * c = e * 1643762763044 + 1000 * f := by
  have h := threshold_linear_aux (d - e) (c - f) k
    (by omega) (by omega) (by omega) (by omega) (by omega)
  omega

/-- Natural-number form: the displayed totals cannot collide modulo `m`. -/
lemma threshold_nat_collision
    (d e c f : ℕ)
    (hd23 : d ≤ 23) (he23 : e ≤ 23)
    (hc : c < 191102976) (hf : f < 191102976)
    (hmod : (d * 1643762763044 + 1000 * c) % 1461141688539 =
      (e * 1643762763044 + 1000 * f) % 1461141688539) :
    d * 1643762763044 + 1000 * c = e * 1643762763044 + 1000 * f := by
  -- Read the remainder equality as natural-number modular equality.
  have hmod' : Nat.ModEq 1461141688539
      (d * 1643762763044 + 1000 * c) (e * 1643762763044 + 1000 * f) := hmod
  -- Cast the congruence to an integer divisibility statement.
  obtain ⟨k, hk⟩ := hmod'.dvd
  -- Negate the quotient to match the orientation of `threshold_linear_core`.
  have hk' : (d : ℤ) * 1643762763044 + 1000 * (c : ℤ) -
      ((e : ℤ) * 1643762763044 + 1000 * (f : ℤ)) =
      (-k) * 1461141688539 := by
    -- `hk` has the same equation after pushing natural casts and negating.
    push_cast at hk
    linarith
  -- Apply the abstract integer collision lemma with the cast bounds.
  have h := threshold_linear_core
    (d : ℤ) (e : ℤ) (c : ℤ) (f : ℤ) (-k)
    (by positivity) (by exact_mod_cast hd23)
    (by positivity) (by exact_mod_cast he23)
    (by positivity) (by exact_mod_cast hc)
    (by positivity) (by exact_mod_cast hf) hk'
  -- Cast the resulting integer equality back to the natural totals.
  exact_mod_cast h

/-- The base-24 code formed by the six nonconstant generator increments. -/
def thresholdCode (w : Fin 7 → ℕ) : ℕ :=
  w 1 + 24 * w 2 + 576 * w 3 + 13824 * w 4 + 331776 * w 5 + 7962624 * w 6

/-- Expand a weighted total into its degree and its base-24 code. -/
lemma weightedTotal_eq_degree_code (r : ThresholdSumRecord) :
    weightedTotal r = degree r * 1643762763044 + 1000 * thresholdCode r.weights := by
  -- Expand both finite sums over `Fin 7` and evaluate the generator vector.
  norm_num [weightedTotal, degree, thresholdGammaVec, thresholdCode, Fin.sum_univ_succ]
  -- The expanded identity is purely ring arithmetic in the seven weights.
  ring

/-- Every individual weight is bounded by the total degree. -/
lemma weight_le_degree (r : ThresholdSumRecord) (i : Fin 7) : r.weights i ≤ degree r := by
  -- A single summand is at most the sum of the nonnegative finite family.
  exact Finset.single_le_sum (fun j _ => Nat.zero_le (r.weights j)) (Finset.mem_univ i)

/-- Six base-24 digits of size at most `23` have code strictly below `24^6`. -/
lemma thresholdCode_lt (r : ThresholdSumRecord) (hr : degree r ≤ 23) :
    thresholdCode r.weights < 191102976 := by
  -- Bound each digit by the degree hypothesis.
  have h1 := (weight_le_degree r 1).trans hr
  have h2 := (weight_le_degree r 2).trans hr
  have h3 := (weight_le_degree r 3).trans hr
  have h4 := (weight_le_degree r 4).trans hr
  have h5 := (weight_le_degree r 5).trans hr
  have h6 := (weight_le_degree r 6).trans hr
  -- Evaluate the geometric sum `1+24+⋯+24^5`; all products are scalar multiples.
  norm_num [thresholdCode]
  omega

/-- Equality of low-degree weighted totals separates into degree and code equality. -/
lemma degree_code_eq_of_weightedTotal_eq {r s : ThresholdSumRecord}
    (hr : degree r ≤ 23) (hs : degree s ≤ 23)
    (heq : weightedTotal r = weightedTotal s) :
    degree r = degree s ∧ thresholdCode r.weights = thresholdCode s.weights := by
  -- Work with the degree/code normal forms on both sides.
  rw [weightedTotal_eq_degree_code, weightedTotal_eq_degree_code] at heq
  -- Both codes are smaller than `24^6`, and `1000·24^6 < g₀`.
  have hcr := thresholdCode_lt r hr
  have hcs := thresholdCode_lt s hs
  -- If the degrees differed, the code difference would be too small to compensate.
  have hd : degree r = degree s := by omega
  -- Cancellation of the common degree term yields code equality.
  exact ⟨hd, by omega⟩

/-- Bounded base-24 codes determine their six nonconstant digits. -/
lemma thresholdCode_digits_eq {r s : ThresholdSumRecord}
    (hr : degree r ≤ 23) (hs : degree s ≤ 23)
    (heq : thresholdCode r.weights = thresholdCode s.weights) :
    r.weights 1 = s.weights 1 ∧ r.weights 2 = s.weights 2 ∧
      r.weights 3 = s.weights 3 ∧ r.weights 4 = s.weights 4 ∧
      r.weights 5 = s.weights 5 ∧ r.weights 6 = s.weights 6 := by
  -- Obtain the uniform digit bound from the degree bound on each record.
  have hr1 := (weight_le_degree r 1).trans hr
  have hr2 := (weight_le_degree r 2).trans hr
  have hr3 := (weight_le_degree r 3).trans hr
  have hr4 := (weight_le_degree r 4).trans hr
  have hr5 := (weight_le_degree r 5).trans hr
  have hr6 := (weight_le_degree r 6).trans hr
  have hs1 := (weight_le_degree s 1).trans hs
  have hs2 := (weight_le_degree s 2).trans hs
  have hs3 := (weight_le_degree s 3).trans hs
  have hs4 := (weight_le_degree s 4).trans hs
  have hs5 := (weight_le_degree s 5).trans hs
  have hs6 := (weight_le_degree s 6).trans hs
  -- Expand the codes; successive base-24 bounds identify every digit.
  norm_num [thresholdCode] at heq
  omega

/-- Low-degree weighted totals determine all seven weights. -/
lemma weights_eq_of_weightedTotal_eq {r s : ThresholdSumRecord}
    (hr : degree r ≤ 23) (hs : degree s ≤ 23)
    (heq : weightedTotal r = weightedTotal s) :
    r.weights = s.weights := by
  -- Separate the degree and code components of the total equality.
  obtain ⟨hd, hc⟩ := degree_code_eq_of_weightedTotal_eq hr hs heq
  -- Recover digits one through six from the base-24 code.
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := thresholdCode_digits_eq hr hs hc
  -- Digit zero follows from equality of the total degrees.
  have h0 : r.weights 0 = s.weights 0 := by
    norm_num [degree, Fin.sum_univ_succ] at hd
    omega
  -- Extensionality plus finite case analysis covers all seven coordinates.
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6

/-- With stored totals equal to their computed values, weighted totals determine
an entire low-degree `ThresholdSumRecord`. -/
lemma record_eq_of_weightedTotal_eq {r s : ThresholdSumRecord}
    (hr : degree r ≤ 23) (hs : degree s ≤ 23)
    (hrt : r.total = weightedTotal r) (hst : s.total = weightedTotal s)
    (heq : weightedTotal r = weightedTotal s) : r = s := by
  -- First obtain equality of the weight functions.
  have hw := weights_eq_of_weightedTotal_eq hr hs heq
  -- Destructure only at the end, so all preceding lemmas remain readable.
  cases r with
  | mk rw rt =>
    cases s with
    | mk sw st =>
      -- Projection reduction turns function equality into `rw = sw`.
      change rw = sw at hw
      subst sw
      -- The two stored totals agree because both equal the common weighted total.
      have ht : rt = st := by
        calc
          rt = weightedTotal ⟨rw, rt⟩ := hrt
          _ = weightedTotal ⟨rw, st⟩ := heq
          _ = st := hst.symm
      -- Equal weights and totals give equality of the structure.
      subst st
      rfl

/-- Equal residues of low-degree weighted totals imply equal integer totals. -/
lemma weightedTotal_eq_of_mod_eq {r s : ThresholdSumRecord}
    (hr : degree r ≤ 23) (hs : degree s ≤ 23)
    (hmod : weightedTotal r % 1461141688539 = weightedTotal s % 1461141688539) :
    weightedTotal r = weightedTotal s := by
  -- Rewrite both totals using their degree/code normal forms.
  rw [weightedTotal_eq_degree_code, weightedTotal_eq_degree_code] at hmod ⊢
  -- Invoke the compact natural-number collision certificate.
  exact threshold_nat_collision _ _ _ _ hr hs
    (thresholdCode_lt r hr) (thresholdCode_lt s hs) hmod

/-- Modulo `m`, a list of low-degree totals has no new collisions. -/
lemma nodup_weightedTotal_mod_of_nodup (l : List ThresholdSumRecord)
    (hdeg : ∀ r ∈ l, degree r ≤ 23)
    (htot : (l.map weightedTotal).Nodup) :
    (l.map (fun r => weightedTotal r % 1461141688539)).Nodup := by
  -- Name the outer modulus map explicitly as a function composition.
  change (l.map ((fun a : ℕ => a % 1461141688539) ∘ weightedTotal)).Nodup
  -- Express the residue list as the modulus map applied to the total list.
  rw [← List.map_map]
  -- It suffices to prove injectivity on elements occurring in that list.
  apply htot.map_on
  intro a ha b hb hab
  -- Recover the records giving the two occurring totals.
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ha
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hb
  -- The preceding collision lemma gives exactly the required total equality.
  exact weightedTotal_eq_of_mod_eq (hdeg r hr) (hdeg s hs) hab

/-- The exact residue-`Nodup` clause of `ThresholdFiniteRecordOK`, derived from
its other arithmetic clauses rather than from a large modulo computation. -/
lemma nodup_record_residues_of_other_clauses {d : ThresholdFiniteRecord}
    (hm : d.mult = 1461141688539)
    (hweights : ∀ r ∈ d.sums, degree r ≤ 23 ∧ r.total = weightedTotal r)
    (htot : (d.sums.map (fun r => r.total)).Nodup) :
    (d.sums.map (fun r => r.total % d.mult)).Nodup := by
  -- Replace the abstract record modulus by the displayed multiplicity.
  rw [hm]
  -- Convert duplicate-freeness of stored totals to computed weighted totals.
  have htot' : (d.sums.map weightedTotal).Nodup := by
    have heq : d.sums.map weightedTotal = d.sums.map (fun r => r.total) := by
      apply List.map_congr_left
      intro r hr
      exact (hweights r hr).2.symm
    rw [heq]
    exact htot
  -- Rewrite the stored totals in the target in the same way.
  have heqmod : d.sums.map (fun r => r.total % 1461141688539) =
      d.sums.map (fun r => weightedTotal r % 1461141688539) := by
    apply List.map_congr_left
    intro r hr
    rw [(hweights r hr).2]
  rw [heqmod]
  -- Apply the compact list-level theorem with the stored degree bounds.
  exact nodup_weightedTotal_mod_of_nodup d.sums
    (fun r hr => (hweights r hr).1) htot'

/-- Distinct low-degree records with correct stored totals have distinct totals. -/
lemma nodup_weightedTotal_of_nodup_records (l : List ThresholdSumRecord)
    (hdeg : ∀ r ∈ l, degree r ≤ 23)
    (hweights : ∀ r ∈ l, r.total = weightedTotal r)
    (hl : l.Nodup) : (l.map weightedTotal).Nodup := by
  -- Prove injectivity on records occurring in the list.
  apply hl.map_on
  intro r hr s hs heq
  -- Record-level injectivity was proved by the degree/code argument.
  exact record_eq_of_weightedTotal_eq (hdeg r hr) (hdeg s hs)
    (hweights r hr) (hweights s hs) heq

/-- The integer-total `Nodup` clause follows from distinctness of the records. -/
lemma nodup_record_totals_of_records_nodup {d : ThresholdFiniteRecord}
    (hweights : ∀ r ∈ d.sums, degree r ≤ 23 ∧ r.total = weightedTotal r)
    (hd : d.sums.Nodup) : (d.sums.map (fun r => r.total)).Nodup := by
  -- First obtain duplicate-freeness of the computed weighted totals.
  have h := nodup_weightedTotal_of_nodup_records d.sums
    (fun r hr => (hweights r hr).1) (fun r hr => (hweights r hr).2) hd
  -- Transport it along the pointwise equality of stored and computed totals.
  have heq : d.sums.map (fun r => r.total) = d.sums.map weightedTotal := by
    apply List.map_congr_left
    intro r hr
    exact (hweights r hr).2
  rw [heq]
  exact h

/-- Both collision clauses of `ThresholdFiniteRecordOK` reduce to record
distinctness and the ordinary degree/total correctness clause. -/
lemma nodup_record_clauses_of_records_nodup {d : ThresholdFiniteRecord}
    (hm : d.mult = 1461141688539)
    (hweights : ∀ r ∈ d.sums, degree r ≤ 23 ∧ r.total = weightedTotal r)
    (hd : d.sums.Nodup) :
    (d.sums.map (fun r => r.total)).Nodup ∧
      (d.sums.map (fun r => r.total % d.mult)).Nodup := by
  -- Prove integer-total distinctness using base-24 record injectivity.
  have htot := nodup_record_totals_of_records_nodup hweights hd
  -- Residue distinctness then follows from the compact modular certificate.
  exact ⟨htot, nodup_record_residues_of_other_clauses hm hweights htot⟩

/-- Under the other raw-record clauses, record distinctness is exactly
equivalent to the conjunction of the integer-total and residue `Nodup` clauses. -/
lemma record_nodup_iff_nodup_clauses {d : ThresholdFiniteRecord}
    (hm : d.mult = 1461141688539)
    (hweights : ∀ r ∈ d.sums, degree r ≤ 23 ∧ r.total = weightedTotal r) :
    d.sums.Nodup ↔
      (d.sums.map (fun r => r.total)).Nodup ∧
        (d.sums.map (fun r => r.total % d.mult)).Nodup := by
  constructor
  · -- The forward direction is the compact certificate proved above.
    exact nodup_record_clauses_of_records_nodup hm hweights
  · -- The reverse direction needs only the integer-total map.
    rintro ⟨htot, _⟩
    exact List.Nodup.of_map (fun r : ThresholdSumRecord => r.total) htot

end NumericalSemigroup.Paper12ThresholdData

#print axioms NumericalSemigroup.Paper12ThresholdData.threshold_linear_aux
#print axioms NumericalSemigroup.Paper12ThresholdData.threshold_linear_core
#print axioms NumericalSemigroup.Paper12ThresholdData.threshold_nat_collision
#print axioms NumericalSemigroup.Paper12ThresholdData.weightedTotal_eq_degree_code
#print axioms NumericalSemigroup.Paper12ThresholdData.thresholdCode_lt
#print axioms NumericalSemigroup.Paper12ThresholdData.degree_code_eq_of_weightedTotal_eq
#print axioms NumericalSemigroup.Paper12ThresholdData.thresholdCode_digits_eq
#print axioms NumericalSemigroup.Paper12ThresholdData.weights_eq_of_weightedTotal_eq
#print axioms NumericalSemigroup.Paper12ThresholdData.record_eq_of_weightedTotal_eq
#print axioms NumericalSemigroup.Paper12ThresholdData.weightedTotal_eq_of_mod_eq
#print axioms NumericalSemigroup.Paper12ThresholdData.nodup_weightedTotal_mod_of_nodup
#print axioms NumericalSemigroup.Paper12ThresholdData.nodup_record_residues_of_other_clauses
#print axioms NumericalSemigroup.Paper12ThresholdData.nodup_weightedTotal_of_nodup_records
#print axioms NumericalSemigroup.Paper12ThresholdData.nodup_record_totals_of_records_nodup
#print axioms NumericalSemigroup.Paper12ThresholdData.nodup_record_clauses_of_records_nodup
#print axioms NumericalSemigroup.Paper12ThresholdData.record_nodup_iff_nodup_clauses
