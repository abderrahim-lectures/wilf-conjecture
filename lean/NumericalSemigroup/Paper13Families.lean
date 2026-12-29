import NumericalSemigroup.Paper13Core

/-!
# Paper 13, Section 3: the two infinite failure families (`thm:families`)

For every `q ≥ 26` the two explicit deficit partitions
`λ₁ = (q-2, 3,3,3, 2^5, 1^5)` (with `m = 20`, `Δ = q+22`) and
`λ₂ = (q-2, 3,3,3,3, 2^5, 1^5)` (with `m = 21`, `Δ = q+25`) have exact
per-partition matching numbers `13` and `14`, both strictly above the
corresponding floor `⌊mΔ/(q+Δ)⌋` (which is at most `12`, respectively `13`;
equality with `12` holds only for `q ≤ 44` and with `13` only for `q ≤ 40`).
The admissibility classification of the small pairs is proved uniformly for
all `q ≥ 26`; the explicit feasible flows of sizes `13` and `14` are
constructed below.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup

namespace NumericalSemigroup
namespace Paper13

noncomputable section

/-! ## Admissibility classification for the family partitions -/

/-- Each Boolean side/carry bit of `SparseAdmissible` is `0` or `1`. -/
lemma bit_le_one (b : Bool) : Paper9.bit b ≤ 1 := by
  cases b <;> simp [Paper9.bit]

/-- Integer nonnegativity of a side/carry bit. -/
lemma bit_nonneg_int (b : Bool) : (0 : ℤ) ≤ (Paper9.bit b : ℤ) := by
  exact_mod_cast Nat.zero_le (Paper9.bit b)

/-- Integer upper bound of a side/carry bit. -/
lemma bit_le_one_int (b : Bool) : (Paper9.bit b : ℤ) ≤ 1 := by
  exact_mod_cast bit_le_one b

/-- No pair of two small parts `a,b ∈ {1,2,3}` is admissible to a target
`c ∈ {0,1,2,3,q-2}` when `q ≥ 26`. -/
lemma not_sparseAdmissible_small_small {q a b c : ℕ} {same : Bool}
    (hq : 26 ≤ q)
    (ha : a = 1 ∨ a = 2 ∨ a = 3)
    (hb : b = 1 ∨ b = 2 ∨ b = 3)
    (hc : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = q - 2) :
    ¬ Paper9.SparseAdmissible q a b c same := by
  intro h
  rcases h with ⟨da, db, dc, eps, hid, _hda, _hdb, _hdc, _himp0, _himp1, _hsame⟩
  have hqa : (26 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
  have ha3n : a ≤ 3 := by rcases ha with rfl | rfl | rfl <;> norm_num
  have hb3n : b ≤ 3 := by rcases hb with rfl | rfl | rfl <;> norm_num
  have ha3 : (a : ℤ) ≤ 3 := by exact_mod_cast ha3n
  have hb3 : (b : ℤ) ≤ 3 := by exact_mod_cast hb3n
  have hc0 : (0 : ℤ) ≤ (c : ℤ) := by exact_mod_cast Nat.zero_le c
  have hda0 := bit_nonneg_int da
  have hdb0 := bit_nonneg_int db
  have hdc0 := bit_nonneg_int dc
  have heps0 := bit_nonneg_int eps
  have hda1 := bit_le_one_int da
  have hdb1 := bit_le_one_int db
  have hdc1 := bit_le_one_int dc
  have heps1 := bit_le_one_int eps
  clear _hda _hdb _hdc _himp0 _himp1 _hsame
  linarith

/-- The self-pair `(q-2, q-2; c)` with same-occurrence flag `true` is not
admissible to any target `c ∈ {0,1,2,3,q-2}` for `q ≥ 26`. -/
lemma not_sparseAdmissible_big_self {q c : ℕ} (hq : 26 ≤ q)
    (hc : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = q - 2) :
    ¬ Paper9.SparseAdmissible q (q - 2) (q - 2) c true := by
  intro h
  rcases h with ⟨da, db, dc, eps, hid, _hda, _hdb, _hdc, himp0, _himp1, hsame⟩
  have hsame' : da = db := by simpa using hsame
  have hq2cast : ((q - 2 : ℕ) : ℤ) = (q : ℤ) - 2 :=
    Nat.cast_sub (by omega : 2 ≤ q)
  rw [hq2cast] at hid
  have hda0 := bit_nonneg_int da
  have hdb0 := bit_nonneg_int db
  have hdc0 := bit_nonneg_int dc
  have heps0 := bit_nonneg_int eps
  have hda1 := bit_le_one_int da
  have hdb1 := bit_le_one_int db
  have hdc1 := bit_le_one_int dc
  have heps1 := bit_le_one_int eps
  -- `c` lies in `[q-6, q-2]`, hence among the allowed targets only `q-2` remains.
  have hc_low : ((q : ℤ) - 6) ≤ (c : ℤ) := by linarith
  have hc_high : (c : ℤ) ≤ (q : ℤ) - 2 := by linarith
  have hc_nat_low : q - 6 ≤ c := by
    have hq6 : ((q - 6 : ℕ) : ℤ) = (q : ℤ) - 6 :=
      Nat.cast_sub (by omega : 6 ≤ q)
    have hc_low' : ((q - 6 : ℕ) : ℤ) ≤ (c : ℤ) := by rwa [hq6]
    exact_mod_cast hc_low' 
  have hceq : c = q - 2 := by
    rcases hc with rfl | rfl | rfl | rfl | hlast
    · omega
    · omega
    · omega
    · omega
    · exact hlast
  have hccast : (c : ℤ) = (q : ℤ) - 2 := by rw [hceq]; exact hq2cast
  rw [hccast] at hid
  -- From `(q-2)+(q-2)-(q-2) = q + eps + dc - da - db`:
  have hbit_eq : (Paper9.bit eps : ℤ) + (Paper9.bit dc : ℤ) -
      (Paper9.bit da : ℤ) - (Paper9.bit db : ℤ) = -2 := by linarith
  have hbe : (Paper9.bit eps : ℤ) = 0 := by linarith
  have hbd : (Paper9.bit dc : ℤ) = 0 := by linarith
  have hba : (Paper9.bit da : ℤ) = 1 := by linarith
  have hbb : (Paper9.bit db : ℤ) = 1 := by linarith
  have hbe_nat : Paper9.bit eps = 0 := by exact_mod_cast hbe
  have hbd_nat : Paper9.bit dc = 0 := by exact_mod_cast hbd
  have hba_nat : Paper9.bit da = 1 := by exact_mod_cast hba
  have hbb_nat : Paper9.bit db = 1 := by exact_mod_cast hbb
  have hsum : 1 ≤ Paper9.bit da + Paper9.bit db := by omega
  have hdc1' : Paper9.bit dc = 1 := himp0 hbe_nat hsum
  omega

/-- The cross pair `(q-2, b; b-1)` is admissible for `b ∈ {1,2,3}` and
`q ≥ 26` (with side bits `ε = 0` and `δ_{q-2} = δ_b = δ_{b-1} = 1`). -/
lemma sparseAdmissible_cross (q b : ℕ) (hq : 26 ≤ q)
    (hb : b = 1 ∨ b = 2 ∨ b = 3) :
    Paper9.SparseAdmissible q (q - 2) b (b - 1) false := by
  have hb1 : 1 ≤ b := by omega
  have hq2 : 2 ≤ q := by omega
  have hbc1 : 1 ≤ b - 1 + 1 := by omega
  refine ⟨true, true, true, false, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- deficit identity with `ε = 0`, all three bits `1`
    have hqcast : ((q - 2 : ℕ) : ℤ) = (q : ℤ) - 2 :=
      Nat.cast_sub (by omega : 2 ≤ q)
    have hbcast : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 :=
      Nat.cast_sub hb1
    rw [hqcast, hbcast]
    simp [Paper9.bit]
    ring
  · -- `a = q-2 ≠ q-1`
    intro h
    omega
  · -- `b ≠ q-1`
    intro h
    omega
  · -- `b-1 ≠ q-1`
    intro h
    omega
  · -- order constraint for `ε = 0`
    intro _ hsum
    simp [Paper9.bit]
  · -- order constraint for `ε = 1` is vacuous
    intro h
    simp [Paper9.bit] at h
  · -- `sameOccurrence = false`
    simp

end

end Paper13
end NumericalSemigroup

namespace NumericalSemigroup
namespace Paper13

noncomputable section

/-! ## The explicit family partitions -/

/-- The small-part multiset of `λ₁`: `3^3 2^5 1^5` (13 parts, sum 24). -/
def famSmall1 : List ℕ := [3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]

/-- The small-part multiset of `λ₂`: `3^4 2^5 1^5` (14 parts, sum 27). -/
def famSmall2 : List ℕ := [3, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]

/-- `λ₁(q) = (q-2, 3^3, 2^5, 1^5)`. -/
def famLambda1 (q : ℕ) : List ℕ := (q - 2) :: famSmall1

/-- `λ₂(q) = (q-2, 3^4, 2^5, 1^5)`. -/
def famLambda2 (q : ℕ) : List ℕ := (q - 2) :: famSmall2

lemma famSmall1_small : ∀ x ∈ famSmall1, x = 1 ∨ x = 2 ∨ x = 3 := by
  decide

lemma famSmall2_small : ∀ x ∈ famSmall2, x = 1 ∨ x = 2 ∨ x = 3 := by
  decide

lemma famSmall1_length : famSmall1.length = 13 := rfl
lemma famSmall2_length : famSmall2.length = 14 := rfl
lemma famSmall1_count1 : famSmall1.count 1 = 5 := by decide
lemma famSmall1_count2 : famSmall1.count 2 = 5 := by decide
lemma famSmall1_count3 : famSmall1.count 3 = 3 := by decide
lemma famSmall2_count1 : famSmall2.count 1 = 5 := by decide
lemma famSmall2_count2 : famSmall2.count 2 = 5 := by decide
lemma famSmall2_count3 : famSmall2.count 3 = 4 := by decide

/-- Number of parts of a list equals the sum of the multiplicities of
`1,2,3` when all entries are in `{1,2,3}`. -/
lemma length_eq_count123 {small : List ℕ}
    (h : ∀ x ∈ small, x = 1 ∨ x = 2 ∨ x = 3) :
    small.length = small.count 1 + small.count 2 + small.count 3 := by
  induction small with
  | nil => simp
  | cons a t ih =>
      have ht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
      rcases h a List.mem_cons_self with rfl | rfl | rfl <;>
        simp [List.count_cons_self] <;> omega

/-! ## `Pany` upper bound for the family shape -/

/-- Membership in the target set of a deficit partition. -/
lemma mem_sparseTargets_iff {lam : List ℕ} {c : ℕ} :
    c ∈ Paper9.sparseTargets lam ↔ c = 0 ∨ c ∈ lam := by
  unfold Paper9.sparseTargets
  simp [List.mem_toFinset]

/-- For a list `(q-2) :: small` whose small parts lie in `{1,2,3}` and
`q ≥ 26`, every admissible pair occurrence is a cross pair `(q-2,b)`, so
`Pany ≤ small.length`. -/
lemma Pany_le_length_of_large_small {q : ℕ} (hq : 26 ≤ q) (small : List ℕ)
    (hsmall : ∀ x ∈ small, x = 1 ∨ x = 2 ∨ x = 3) :
    Paper9.Pany q ((q - 2) :: small) ≤ small.length := by
  classical
  let lam : List ℕ := (q - 2) :: small
  let p : Paper9.SparseGroup → Bool := fun g =>
    (0 :: lam).any (fun c => Paper9.sparseAdmissible q g.1 g.2.1 c g.2.2)
  have hPany : Paper9.Pany q lam =
      (Paper9.pairOccurrences lam).countP p := by
    unfold Paper9.Pany
    rfl
  -- Target membership forces `c = 0`, `c = q-2`, or `c ∈ small`.
  have htarget_case : ∀ c ∈ (0 :: lam),
      c = 0 ∨ c = q - 2 ∨ c ∈ small ∨ c = 1 ∨ c = 2 ∨ c = 3 := by
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc1
    · exact Or.inl rfl
    · have hc2 : c = q - 2 ∨ c ∈ small := by
        have h := List.mem_cons.mp hc1
        rcases h with h0 | hsm
        · exact Or.inl h0
        · exact Or.inr hsm
      rcases hc2 with hq' | hsm
      · exact Or.inr (Or.inl hq')
      · rcases hsmall c hsm with h1 | h2 | h3
        · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h3))))
  have htarget_allowed : ∀ c ∈ (0 :: lam),
      c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = q - 2 := by
    intro c hc
    rcases htarget_case c hc with h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · rcases hsmall c h with h1 | h2 | h3
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h2))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  -- The big self-pair is not admissible to any target.
  have hp_bigself_false : p ((q - 2, q - 2, true) : Paper9.SparseGroup) = false := by
    apply Bool.eq_false_iff.mpr
    intro hp
    unfold p at hp
    rw [List.any_eq_true] at hp
    rcases hp with ⟨c, hc, hadm⟩
    have hc' := htarget_allowed c hc
    have hadm' := (Paper9.sparseAdmissible_eq_true_iff _ _ _ _ _).mp hadm
    exact not_sparseAdmissible_big_self hq hc' hadm'
  -- Every pair of small entries is inadmissible to every target.
  have hp_smallpair : ∀ g ∈ Paper9.pairOccurrences small, p g = false := by
    intro g hg
    apply Bool.eq_false_iff.mpr
    intro hp
    unfold p at hp
    rw [List.any_eq_true] at hp
    rcases hp with ⟨c, hc, hadm⟩
    have hgmem := Paper9.labels_mem_of_mem_pairOccurrences hg
    have hga := hsmall g.1 hgmem.1
    have hgb := hsmall g.2.1 hgmem.2
    have hc' := htarget_allowed c hc
    have hadm' := (Paper9.sparseAdmissible_eq_true_iff _ _ _ _ _).mp hadm
    exact not_sparseAdmissible_small_small hq hga hgb hc' hadm'
  have htail : List.filter p (Paper9.pairOccurrences small) = [] := by
    rw [List.filter_eq_nil_iff]
    intro g hg
    exact Bool.eq_false_iff.mp (hp_smallpair g hg)
  have hstep : Paper9.pairOccurrences lam =
      ((q - 2, q - 2, true) :: small.map (fun b => ((q - 2, b, false) : Paper9.SparseGroup))) ++
        Paper9.pairOccurrences small := by
    unfold lam
    rfl
  have hpref : List.filter p
      ((q - 2, q - 2, true) ::
        small.map (fun b => ((q - 2, b, false) : Paper9.SparseGroup))) =
      List.filter p (small.map (fun b => ((q - 2, b, false) : Paper9.SparseGroup))) := by
    simp [List.filter_cons, hp_bigself_false]
  have hfilterlen : (List.filter p (Paper9.pairOccurrences lam)).length ≤ small.length := by
    rw [hstep, List.filter_append, hpref, htail]
    simp only [List.length_append, List.length_nil, Nat.add_zero]
    calc
      (List.filter p (small.map (fun b => ((q - 2, b, false) : Paper9.SparseGroup)))).length
          ≤ (small.map (fun b => ((q - 2, b, false) : Paper9.SparseGroup))).length :=
            List.length_filter_le _ _
      _ = small.length := by simp
  rw [hPany, List.countP_eq_length_filter]
  exact hfilterlen

end

end Paper13
end NumericalSemigroup

namespace NumericalSemigroup
namespace Paper13

noncomputable section

/-! ## The explicit flow of value `small.length` -/

/-- The cross source group `(q-2, b, false)`. -/
def famG (q b : ℕ) : Paper9.SparseGroup := (q - 2, b, false)

lemma famG_ne_12 (q : ℕ) : famG q 1 ≠ famG q 2 := by simp [famG]
lemma famG_ne_13 (q : ℕ) : famG q 1 ≠ famG q 3 := by simp [famG]
lemma famG_ne_23 (q : ℕ) : famG q 2 ≠ famG q 3 := by simp [famG]

/-- The explicit matching flow for the family partitions: it sends the
`b = 1, 2, 3` cross groups to targets `0, 1, 2` with capacities equal to the
multiplicities of `1, 2, 3` in `small`. -/
def famFlow (q c1 c2 c3 : ℕ) (g : Paper9.SparseGroup) (c : ℕ) : ℕ :=
  if g = famG q 1 then (if c = 0 then c1 else 0)
  else if g = famG q 2 then (if c = 1 then c2 else 0)
  else if g = famG q 3 then (if c = 2 then c3 else 0)
  else 0

@[simp] lemma famFlow_g1 (q c1 c2 c3 c : ℕ) :
    famFlow q c1 c2 c3 (famG q 1) c = if c = 0 then c1 else 0 := by
  simp [famFlow, famG]

@[simp] lemma famFlow_g2 (q c1 c2 c3 c : ℕ) :
    famFlow q c1 c2 c3 (famG q 2) c = if c = 1 then c2 else 0 := by
  simp [famFlow, famG]

@[simp] lemma famFlow_g3 (q c1 c2 c3 c : ℕ) :
    famFlow q c1 c2 c3 (famG q 3) c = if c = 2 then c3 else 0 := by
  simp [famFlow, famG]

lemma famFlow_eq_zero_of_ne (q c1 c2 c3 : ℕ) {g : Paper9.SparseGroup} {c : ℕ}
    (h1 : g ≠ famG q 1) (h2 : g ≠ famG q 2) (h3 : g ≠ famG q 3) :
    famFlow q c1 c2 c3 g c = 0 := by
  simp [famFlow, h1, h2, h3]

/-- Count of one cross group in the mapped cross list. -/
lemma count_cross_map (q b : ℕ) (small : List ℕ) :
    List.count (famG q b)
      (small.map (fun x => famG q x)) = small.count b := by
  rw [List.count_eq_countP, List.count_eq_countP, List.countP_map]
  apply List.countP_congr
  intro x _
  simp [famG]

/-- Count of a cross group in `pairOccurrences ((q-2) :: small)`. -/
lemma count_cross_group (q b : ℕ) (small : List ℕ) (hq : 26 ≤ q)
    (hsmall : ∀ x ∈ small, x = 1 ∨ x = 2 ∨ x = 3) :
    List.count (famG q b) (Paper9.pairOccurrences ((q - 2) :: small)) =
      small.count b := by
  have hstep : Paper9.pairOccurrences ((q - 2) :: small) =
      ((q - 2, q - 2, true) : Paper9.SparseGroup) ::
          (small.map (fun x => famG q x)) ++ Paper9.pairOccurrences small := by
    simp [Paper9.pairOccurrences, famG]
  rw [hstep, List.count_append]
  have htail : List.count (famG q b) (Paper9.pairOccurrences small) = 0 := by
    rw [List.count_eq_zero]
    intro hmem
    have hlab := Paper9.labels_mem_of_mem_pairOccurrences hmem
    have hqmem : q - 2 ∈ small := by
      simpa [famG] using hlab.1
    rcases hsmall (q - 2) hqmem with h | h | h <;> omega
  rw [htail, Nat.add_zero]
  have hcons : List.count (famG q b)
      (((q - 2, q - 2, true) : Paper9.SparseGroup) ::
          (small.map (fun x => famG q x))) =
      List.count (famG q b) (small.map (fun x => famG q x)) := by
    apply List.count_cons_of_ne
    simp [famG]
  rw [hcons]
  exact count_cross_map q b small

/-- The grouped source capacity of a cross group equals the multiplicity of
its label in `small`. -/
lemma sourceGroupCap_cross (q b : ℕ) (small : List ℕ) (hq : 26 ≤ q)
    (hsmall : ∀ x ∈ small, x = 1 ∨ x = 2 ∨ x = 3) :
    Paper9.sourceGroupCap ((q - 2) :: small) (famG q b) = small.count b := by
  unfold Paper9.sourceGroupCap
  exact count_cross_group q b small hq hsmall

/-- A cross group with a label present in `small` belongs to `sourceGroups`. -/
lemma cross_group_mem_sourceGroups {q b : ℕ} {small : List ℕ}
    (hb : b ∈ small) :
    famG q b ∈ Paper9.sourceGroups ((q - 2) :: small) := by
  unfold Paper9.sourceGroups
  rw [List.mem_toFinset]
  have hstep : Paper9.pairOccurrences ((q - 2) :: small) =
      ((q - 2, q - 2, true) : Paper9.SparseGroup) ::
          (small.map (fun x => famG q x)) ++ Paper9.pairOccurrences small := by
    simp [Paper9.pairOccurrences, famG]
  rw [hstep]
  apply List.mem_append.mpr
  left
  apply List.mem_cons_of_mem
  exact List.mem_map.mpr ⟨b, hb, rfl⟩

/-- Target membership from small-list membership. -/
lemma mem_sparseTargets_of_mem_small {q x : ℕ} {small : List ℕ} (hx : x ∈ small) :
    x ∈ Paper9.sparseTargets ((q - 2) :: small) :=
  mem_sparseTargets_iff.mpr (Or.inr (List.mem_cons_of_mem (q - 2) hx))


lemma famFlow_target0 (q c1 c2 c3 : ℕ) (g : Paper9.SparseGroup) :
    famFlow q c1 c2 c3 g 0 = if g = famG q 1 then c1 else 0 := by
  by_cases h1 : g = famG q 1
  · subst g; simp [famFlow_g1]
  · rw [if_neg h1]
    by_cases h2 : g = famG q 2
    · subst g; simp [famFlow_g2]
    · by_cases h3 : g = famG q 3
      · subst g; simp [famFlow_g3]
      · exact famFlow_eq_zero_of_ne q c1 c2 c3 h1 h2 h3

lemma famFlow_target1 (q c1 c2 c3 : ℕ) (g : Paper9.SparseGroup) :
    famFlow q c1 c2 c3 g 1 = if g = famG q 2 then c2 else 0 := by
  by_cases h1 : g = famG q 1
  · subst g; simp [famFlow_g1, famG_ne_12 q]
  · by_cases h2 : g = famG q 2
    · subst g; simp [famFlow_g2]
    · rw [if_neg h2]
      by_cases h3 : g = famG q 3
      · subst g; simp [famFlow_g3]
      · exact famFlow_eq_zero_of_ne q c1 c2 c3 h1 h2 h3

lemma famFlow_target2 (q c1 c2 c3 : ℕ) (g : Paper9.SparseGroup) :
    famFlow q c1 c2 c3 g 2 = if g = famG q 3 then c3 else 0 := by
  by_cases h1 : g = famG q 1
  · subst g; simp [famFlow_g1, famG_ne_13 q]
  · by_cases h2 : g = famG q 2
    · subst g; simp [famFlow_g2, famG_ne_23 q]
    · by_cases h3 : g = famG q 3
      · subst g; simp [famFlow_g3]
      · rw [if_neg h3]
        exact famFlow_eq_zero_of_ne q c1 c2 c3 h1 h2 h3

lemma famFlow_other_target (q c1 c2 c3 : ℕ) (g : Paper9.SparseGroup) {c : ℕ}
    (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hc2 : c ≠ 2) :
    famFlow q c1 c2 c3 g c = 0 := by
  by_cases h1 : g = famG q 1
  · subst g; simp [famFlow_g1, hc0]
  · by_cases h2 : g = famG q 2
    · subst g; simp [famFlow_g2, hc1]
    · by_cases h3 : g = famG q 3
      · subst g; simp [famFlow_g3, hc2]
      · exact famFlow_eq_zero_of_ne q c1 c2 c3 h1 h2 h3

/-- The explicit flow `famFlow` is a valid grouped sparse flow. -/
lemma famFlow_isSparseFlow (q m : ℕ) (small : List ℕ) (hq : 26 ≤ q)
    (hsmall : ∀ x ∈ small, x = 1 ∨ x = 2 ∨ x = 3)
    (hzero : small.count 1 ≤ m - 1 - (1 + small.length))
    (hcount12 : small.count 2 ≤ small.count 1)
    (hcount23 : small.count 3 ≤ small.count 2)
    (h1pos : 0 < small.count 1) (h2pos : 0 < small.count 2)
    (h3pos : 0 < small.count 3) :
    Paper9.IsSparseFlow q m ((q - 2) :: small)
      (famFlow q (small.count 1) (small.count 2) (small.count 3)) := by
  classical
  let lam : List ℕ := (q - 2) :: small
  let c1 := small.count 1
  let c2 := small.count 2
  let c3 := small.count 3
  have hb1 : 1 ∈ small := List.count_pos_iff.mp h1pos
  have hb2 : 2 ∈ small := List.count_pos_iff.mp h2pos
  have hb3 : 3 ∈ small := List.count_pos_iff.mp h3pos
  have hg1mem : famG q 1 ∈ Paper9.sourceGroups lam :=
    cross_group_mem_sourceGroups hb1
  have hg2mem : famG q 2 ∈ Paper9.sourceGroups lam :=
    cross_group_mem_sourceGroups hb2
  have hg3mem : famG q 3 ∈ Paper9.sourceGroups lam :=
    cross_group_mem_sourceGroups hb3
  refine ⟨?_, ?_, ?_⟩
  · -- support condition
    intro g c hnot
    by_contra hf
    have hfne : famFlow q c1 c2 c3 g c ≠ 0 := hf
    by_cases hc0 : c = 0
    · subst c
      rw [famFlow_target0] at hfne
      by_cases hg1 : g = famG q 1
      · subst hg1
        have hadm : Paper9.SparseAdmissible q (famG q 1).1 (famG q 1).2.1 0
            (famG q 1).2.2 := by
          simpa [famG] using sparseAdmissible_cross q 1 hq (Or.inl rfl)
        have hcm : (0 : ℕ) ∈ Paper9.sparseTargets lam :=
          mem_sparseTargets_iff.mpr (Or.inl rfl)
        rcases hnot with hn | hn | hn
        · exact hn hg1mem
        · exact hn hcm
        · exact hn hadm
      · rw [if_neg hg1] at hfne
        exact hfne rfl
    · by_cases hc1 : c = 1
      · subst c
        rw [famFlow_target1] at hfne
        by_cases hg2 : g = famG q 2
        · subst hg2
          have hadm : Paper9.SparseAdmissible q (famG q 2).1 (famG q 2).2.1 1
              (famG q 2).2.2 := by
            simpa [famG] using sparseAdmissible_cross q 2 hq (Or.inr (Or.inl rfl))
          have hcm : (1 : ℕ) ∈ Paper9.sparseTargets lam :=
            mem_sparseTargets_of_mem_small hb1
          rcases hnot with hn | hn | hn
          · exact hn hg2mem
          · exact hn hcm
          · exact hn hadm
        · rw [if_neg hg2] at hfne
          exact hfne rfl
      · by_cases hc2 : c = 2
        · subst c
          rw [famFlow_target2] at hfne
          by_cases hg3 : g = famG q 3
          · subst hg3
            have hadm : Paper9.SparseAdmissible q (famG q 3).1 (famG q 3).2.1 2
                (famG q 3).2.2 := by
              simpa [famG] using sparseAdmissible_cross q 3 hq
                (Or.inr (Or.inr rfl))
            have hcm : (2 : ℕ) ∈ Paper9.sparseTargets lam :=
              mem_sparseTargets_of_mem_small hb2
            rcases hnot with hn | hn | hn
            · exact hn hg3mem
            · exact hn hcm
            · exact hn hadm
          · rw [if_neg hg3] at hfne
            exact hfne rfl
        · rw [famFlow_other_target q c1 c2 c3 g hc0 hc1 hc2] at hfne
          exact hfne rfl
  · -- row constraints
    intro g _
    by_cases hg1 : g = famG q 1
    · subst g
      rw [Finset.sum_congr rfl (fun c _ => famFlow_g1 q c1 c2 c3 c)]
      rw [Finset.sum_ite_eq']
      have h0mem : (0 : ℕ) ∈ Paper9.sparseTargets lam :=
        mem_sparseTargets_iff.mpr (Or.inl rfl)
      rw [if_pos h0mem, sourceGroupCap_cross q 1 small hq hsmall]
    · by_cases hg2 : g = famG q 2
      · subst g
        rw [Finset.sum_congr rfl (fun c _ => famFlow_g2 q c1 c2 c3 c)]
        rw [Finset.sum_ite_eq']
        have hle : (if (1 : ℕ) ∈ Paper9.sparseTargets lam then c2 else 0) ≤ c2 := by
          split_ifs <;> simp
        rw [sourceGroupCap_cross q 2 small hq hsmall]
        exact hle
      · by_cases hg3 : g = famG q 3
        · subst g
          rw [Finset.sum_congr rfl (fun c _ => famFlow_g3 q c1 c2 c3 c)]
          rw [Finset.sum_ite_eq']
          have hle : (if (2 : ℕ) ∈ Paper9.sparseTargets lam then c3 else 0) ≤ c3 := by
            split_ifs <;> simp
          rw [sourceGroupCap_cross q 3 small hq hsmall]
          exact hle
        · have hrow0 : (∑ c ∈ Paper9.sparseTargets lam,
              famFlow q c1 c2 c3 g c) = 0 := by
            apply Finset.sum_eq_zero
            intro c _
            exact famFlow_eq_zero_of_ne q c1 c2 c3 hg1 hg2 hg3
          rw [hrow0]
          exact Nat.zero_le _
  · -- column constraints
    intro c _
    by_cases hc0 : c = 0
    · subst c
      have hpoint : ∀ g, famFlow q c1 c2 c3 g 0 =
          if g = famG q 1 then c1 else 0 := fun g => famFlow_target0 q c1 c2 c3 g
      rw [Finset.sum_congr rfl (fun g _ => hpoint g), Finset.sum_ite_eq']
      have hle : (if famG q 1 ∈ Paper9.sourceGroups lam then c1 else 0) ≤ c1 := by
        split_ifs <;> simp
      have hcap : Paper9.sparseTargetCap m lam 0 = m - 1 - (1 + small.length) := by
        simp [Paper9.sparseTargetCap, lam, Nat.add_comm]
      rw [hcap]
      exact le_trans hle hzero
    · by_cases hc1 : c = 1
      · subst c
        have hpoint : ∀ g, famFlow q c1 c2 c3 g 1 =
            if g = famG q 2 then c2 else 0 := fun g => famFlow_target1 q c1 c2 c3 g
        rw [Finset.sum_congr rfl (fun g _ => hpoint g), Finset.sum_ite_eq']
        have hle : (if famG q 2 ∈ Paper9.sourceGroups lam then c2 else 0) ≤ c2 := by
          split_ifs <;> simp
        have hcap : Paper9.sparseTargetCap m lam 1 = c1 := by
          have hq1 : (1 : ℕ) ≠ q - 2 := by omega
          have hne0 : (1 : ℕ) ≠ 0 := by norm_num
          simp [Paper9.sparseTargetCap, lam, c1, hne0, List.count_cons_of_ne (Ne.symm hq1)]
        rw [hcap]
        exact le_trans hle hcount12
      · by_cases hc2 : c = 2
        · subst c
          have hpoint : ∀ g, famFlow q c1 c2 c3 g 2 =
              if g = famG q 3 then c3 else 0 := fun g => famFlow_target2 q c1 c2 c3 g
          rw [Finset.sum_congr rfl (fun g _ => hpoint g), Finset.sum_ite_eq']
          have hle : (if famG q 3 ∈ Paper9.sourceGroups lam then c3 else 0) ≤ c3 := by
            split_ifs <;> simp
          have hcap : Paper9.sparseTargetCap m lam 2 = c2 := by
            have hq2 : (2 : ℕ) ≠ q - 2 := by omega
            have hne0 : (2 : ℕ) ≠ 0 := by norm_num
            simp [Paper9.sparseTargetCap, lam, c2, hne0,
              List.count_cons_of_ne (Ne.symm hq2)]
          rw [hcap]
          exact le_trans hle hcount23
        · have hsum0 : (∑ g ∈ Paper9.sourceGroups lam,
              famFlow q c1 c2 c3 g c) = 0 := by
            apply Finset.sum_eq_zero
            intro g _
            exact famFlow_other_target q c1 c2 c3 g hc0 hc1 hc2
          rw [hsum0]
          exact Nat.zero_le _

/-- Value of the explicit family flow: it equals `small.length`. -/
lemma famFlow_value (q : ℕ) (small : List ℕ)
    (hsmall : ∀ x ∈ small, x = 1 ∨ x = 2 ∨ x = 3)
    (h1pos : 0 < small.count 1) (h2pos : 0 < small.count 2)
    (h3pos : 0 < small.count 3) :
    Paper9.sparseFlowValue ((q - 2) :: small)
      (famFlow q (small.count 1) (small.count 2) (small.count 3)) =
      small.length := by
  classical
  let lam : List ℕ := (q - 2) :: small
  let c1 := small.count 1
  let c2 := small.count 2
  let c3 := small.count 3
  have hb1 : 1 ∈ small := List.count_pos_iff.mp h1pos
  have hb2 : 2 ∈ small := List.count_pos_iff.mp h2pos
  have hb3 : 3 ∈ small := List.count_pos_iff.mp h3pos
  have hg1mem : famG q 1 ∈ Paper9.sourceGroups lam :=
    cross_group_mem_sourceGroups hb1
  have hg2mem : famG q 2 ∈ Paper9.sourceGroups lam :=
    cross_group_mem_sourceGroups hb2
  have hg3mem : famG q 3 ∈ Paper9.sourceGroups lam :=
    cross_group_mem_sourceGroups hb3
  have hrow1 : (∑ c ∈ Paper9.sparseTargets lam,
      famFlow q c1 c2 c3 (famG q 1) c) = c1 := by
    rw [Finset.sum_congr rfl (fun c _ => famFlow_g1 q c1 c2 c3 c)]
    rw [Finset.sum_ite_eq']
    have h0 : (0 : ℕ) ∈ Paper9.sparseTargets lam :=
      mem_sparseTargets_iff.mpr (Or.inl rfl)
    rw [if_pos h0]
  have hrow2 : (∑ c ∈ Paper9.sparseTargets lam,
      famFlow q c1 c2 c3 (famG q 2) c) = c2 := by
    rw [Finset.sum_congr rfl (fun c _ => famFlow_g2 q c1 c2 c3 c)]
    rw [Finset.sum_ite_eq']
    have h1 : (1 : ℕ) ∈ Paper9.sparseTargets lam :=
      mem_sparseTargets_of_mem_small hb1
    rw [if_pos h1]
  have hrow3 : (∑ c ∈ Paper9.sparseTargets lam,
      famFlow q c1 c2 c3 (famG q 3) c) = c3 := by
    rw [Finset.sum_congr rfl (fun c _ => famFlow_g3 q c1 c2 c3 c)]
    rw [Finset.sum_ite_eq']
    have h2 : (2 : ℕ) ∈ Paper9.sparseTargets lam :=
      mem_sparseTargets_of_mem_small hb2
    rw [if_pos h2]
  have hrow_other : ∀ g, g ≠ famG q 1 → g ≠ famG q 2 → g ≠ famG q 3 →
      (∑ c ∈ Paper9.sparseTargets lam, famFlow q c1 c2 c3 g c) = 0 := by
    intro g h1 h2 h3
    apply Finset.sum_eq_zero
    intro c _
    exact famFlow_eq_zero_of_ne q c1 c2 c3 h1 h2 h3
  -- The row sums are supported on the three cross groups.
  let S3 : Finset Paper9.SparseGroup := {famG q 1, famG q 2, famG q 3}
  have hS3sub : S3 ⊆ Paper9.sourceGroups lam := by
    intro g hg
    simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl
    · exact hg1mem
    · exact hg2mem
    · exact hg3mem
  have hzero_out : ∀ g ∈ Paper9.sourceGroups lam, g ∉ S3 →
      (∑ c ∈ Paper9.sparseTargets lam, famFlow q c1 c2 c3 g c) = 0 := by
    intro g _ hgn
    have h1 : g ≠ famG q 1 := by
      intro h; apply hgn; subst g; simp [S3]
    have h2 : g ≠ famG q 2 := by
      intro h; apply hgn; subst g; simp [S3]
    have h3 : g ≠ famG q 3 := by
      intro h; apply hgn; subst g; simp [S3]
    exact hrow_other g h1 h2 h3
  have hsum_eq : (∑ g ∈ Paper9.sourceGroups lam,
      ∑ c ∈ Paper9.sparseTargets lam, famFlow q c1 c2 c3 g c) =
      ∑ g ∈ S3, ∑ c ∈ Paper9.sparseTargets lam, famFlow q c1 c2 c3 g c :=
    (Finset.sum_subset hS3sub hzero_out).symm
  have hsum3 : (∑ g ∈ S3,
      ∑ c ∈ Paper9.sparseTargets lam, famFlow q c1 c2 c3 g c) =
      c1 + c2 + c3 := by
    have hnot1 : famG q 1 ∉ ({famG q 2, famG q 3} : Finset Paper9.SparseGroup) := by
      simp [famG_ne_12 q, famG_ne_13 q]
    have hnot2 : famG q 2 ∉ ({famG q 3} : Finset Paper9.SparseGroup) := by
      simp [famG_ne_23 q]
    change (∑ g ∈ insert (famG q 1) (insert (famG q 2) ({famG q 3} : Finset _)),
      ∑ c ∈ Paper9.sparseTargets lam, famFlow q c1 c2 c3 g c) = c1 + c2 + c3
    rw [Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_singleton]
    rw [hrow1, hrow2, hrow3]
    omega
  rw [Paper9.sparseFlowValue]
  change (∑ g ∈ Paper9.sourceGroups lam,
      ∑ c ∈ Paper9.sparseTargets lam, famFlow q c1 c2 c3 g c) = small.length
  rw [hsum_eq, hsum3]
  have hlen := length_eq_count123 hsmall
  simpa [c1, c2, c3] using hlen.symm

/-! ## Partition data of `λ₁` and `λ₂` -/

lemma famLambda1_isDeficitPartition (q : ℕ) (hq : 26 ≤ q) :
    Paper9.IsDeficitPartition q (q + 22) (famLambda1 q) := by
  constructor
  · have hs : (famLambda1 q).sum = q + 22 := by
      simp [famLambda1, famSmall1]
      omega
    exact hs
  · intro a ha
    simp only [famLambda1, List.mem_cons] at ha
    rcases ha with rfl | ha
    · constructor <;> omega
    · have ha' : a = 3 ∨ a = 2 ∨ a = 1 := by
        simpa [famSmall1] using ha
      rcases ha' with rfl | rfl | rfl <;> constructor <;> omega

lemma famLambda2_isDeficitPartition (q : ℕ) (hq : 26 ≤ q) :
    Paper9.IsDeficitPartition q (q + 25) (famLambda2 q) := by
  constructor
  · have hs : (famLambda2 q).sum = q + 25 := by
      simp [famLambda2, famSmall2]
      omega
    exact hs
  · intro a ha
    simp only [famLambda2, List.mem_cons] at ha
    rcases ha with rfl | ha
    · constructor <;> omega
    · have ha' : a = 3 ∨ a = 2 ∨ a = 1 := by
        simpa [famSmall2] using ha
      rcases ha' with rfl | rfl | rfl <;> constructor <;> omega

lemma famLambda1_length_le : (famLambda1 q).length ≤ 20 - 2 := by
  simp [famLambda1, famSmall1]

lemma famLambda2_length_le : (famLambda2 q).length ≤ 21 - 2 := by
  simp [famLambda2, famSmall2]

lemma fam_floor1 (q : ℕ) (hq : 26 ≤ q) :
    20 * (q + 22) / (q + (q + 22)) ≤ 12 := by
  have hden : 0 < q + (q + 22) := by omega
  have hlt : 20 * (q + 22) < 13 * (q + (q + 22)) := by nlinarith
  have hdiv : 20 * (q + 22) / (q + (q + 22)) < 13 :=
    (Nat.div_lt_iff_lt_mul hden).2 hlt
  omega

lemma fam_floor2 (q : ℕ) (hq : 26 ≤ q) :
    21 * (q + 25) / (q + (q + 25)) ≤ 13 := by
  have hden : 0 < q + (q + 25) := by omega
  have hlt : 21 * (q + 25) < 14 * (q + (q + 25)) := by nlinarith
  have hdiv : 21 * (q + 25) / (q + (q + 25)) < 14 :=
    (Nat.div_lt_iff_lt_mul hden).2 hlt
  omega

/-- **Theorem `thm:families`.**  For every `q ≥ 26`, the two explicit
partitions `λ₁` and `λ₂` have exact value-level matching numbers `13` and
`14` and are failure partitions of `(q, q+22, 20)` and `(q, q+25, 21)`.
The two inequality clauses display the floor comparisons. -/
theorem thm_families (q : ℕ) (hq : 26 ≤ q) :
    SparseMatchingEq q 20 (famLambda1 q) 13 ∧
    SparseMatchingEq q 21 (famLambda2 q) 14 ∧
    IsFailurePartition q 20 (q + 22) (famLambda1 q) ∧
    IsFailurePartition q 21 (q + 25) (famLambda2 q) ∧
    13 > 20 * (q + 22) / (q + (q + 22)) ∧
    14 > 21 * (q + 25) / (q + (q + 25)) := by
  classical
  -- Family 1 flow and upper bound
  have h1pos : 0 < famSmall1.count 1 := by decide
  have h2pos : 0 < famSmall1.count 2 := by decide
  have h3pos : 0 < famSmall1.count 3 := by decide
  have h1flow : Paper9.IsSparseFlow q 20 (famLambda1 q)
      (famFlow q (famSmall1.count 1) (famSmall1.count 2) (famSmall1.count 3)) := by
    have h := famFlow_isSparseFlow q 20 famSmall1 hq famSmall1_small
      (by decide) (by decide) (by decide) h1pos h2pos h3pos
    simpa [famLambda1] using h
  have h1val : Paper9.sparseFlowValue (famLambda1 q)
      (famFlow q (famSmall1.count 1) (famSmall1.count 2) (famSmall1.count 3)) = 13 := by
    have h := famFlow_value q famSmall1 famSmall1_small h1pos h2pos h3pos
    have hlen : famSmall1.length = 13 := famSmall1_length
    rw [hlen] at h
    simpa [famLambda1] using h
  have h1le : Paper9.SparseMatchingLe q 20 (famLambda1 q) 13 := by
    apply sparseMatchingLe_of_Pany_le
    have h := Pany_le_length_of_large_small hq famSmall1 famSmall1_small
    have hlen : famSmall1.length = 13 := famSmall1_length
    rw [hlen] at h
    simpa [famLambda1] using h
  have h1match : SparseMatchingEq q 20 (famLambda1 q) 13 :=
    ⟨h1le, famFlow q (famSmall1.count 1) (famSmall1.count 2) (famSmall1.count 3),
      h1flow, h1val⟩
  -- Family 2 flow and upper bound
  have g1pos : 0 < famSmall2.count 1 := by decide
  have g2pos : 0 < famSmall2.count 2 := by decide
  have g3pos : 0 < famSmall2.count 3 := by decide
  have h2flow : Paper9.IsSparseFlow q 21 (famLambda2 q)
      (famFlow q (famSmall2.count 1) (famSmall2.count 2) (famSmall2.count 3)) := by
    have h := famFlow_isSparseFlow q 21 famSmall2 hq famSmall2_small
      (by decide) (by decide) (by decide) g1pos g2pos g3pos
    simpa [famLambda2] using h
  have h2val : Paper9.sparseFlowValue (famLambda2 q)
      (famFlow q (famSmall2.count 1) (famSmall2.count 2) (famSmall2.count 3)) = 14 := by
    have h := famFlow_value q famSmall2 famSmall2_small g1pos g2pos g3pos
    have hlen : famSmall2.length = 14 := famSmall2_length
    rw [hlen] at h
    simpa [famLambda2] using h
  have h2le : Paper9.SparseMatchingLe q 21 (famLambda2 q) 14 := by
    apply sparseMatchingLe_of_Pany_le
    have h := Pany_le_length_of_large_small hq famSmall2 famSmall2_small
    have hlen : famSmall2.length = 14 := famSmall2_length
    rw [hlen] at h
    simpa [famLambda2] using h
  have h2match : SparseMatchingEq q 21 (famLambda2 q) 14 :=
    ⟨h2le, famFlow q (famSmall2.count 1) (famSmall2.count 2) (famSmall2.count 3),
      h2flow, h2val⟩
  -- Floor comparisons
  have hfloor1 := fam_floor1 q hq
  have hfloor2 := fam_floor2 q hq
  have h13gt : 13 > 20 * (q + 22) / (q + (q + 22)) := by omega
  have h14gt : 14 > 21 * (q + 25) / (q + (q + 25)) := by omega
  -- Failure status
  have hfail1 : IsFailurePartition q 20 (q + 22) (famLambda1 q) := by
    refine ⟨famLambda1_isDeficitPartition q hq, famLambda1_length_le, ?_⟩
    intro hbound
    have hflowle := hbound _ h1flow
    rw [h1val] at hflowle
    omega
  have hfail2 : IsFailurePartition q 21 (q + 25) (famLambda2 q) := by
    refine ⟨famLambda2_isDeficitPartition q hq, famLambda2_length_le, ?_⟩
    intro hbound
    have hflowle := hbound _ h2flow
    rw [h2val] at hflowle
    omega
  exact ⟨h1match, h2match, hfail1, hfail2, h13gt, h14gt⟩

end

end Paper13
end NumericalSemigroup
