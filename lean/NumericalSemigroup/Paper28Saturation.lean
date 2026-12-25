import NumericalSemigroup.AperyCertificate

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-!
# Paper 28, Proposition `prop:saturation`

`S = ⟨61,86,87⟩ ∪ [549,∞)` is the realizable extremal of depth `9` used in
Paper 28 to show that all pairwise Kneser/Pollard bounds on the lower Apéry
level residue sets are saturated.  We formalize the statement with a
kernel-checked Apéry table certificate (`NumericalSemigroup.AperyCertificate`)
and exact finite checks (`decide`, kernel evaluation).

The finite residue computations are stated on canonical lists of residues in
`[0,61)`; `levelRes` is the list of residues `r < 61` whose Apéry element
`w_r` lies in the level interval `I_j`.  For `j < q`, this is exactly the
residue set `A_j^res` of the exact Apéry level `X_j` (`alpha_lower` and
`Xlevel_card_eq_levelRes_length` connect the list to the `NS` API).
-/

namespace Paper28
namespace Saturation

open NumericalSemigroup
open NumericalSemigroup.AperyCertificate

attribute [local instance] Classical.propDecidable

/-! ## The semigroup `S = ⟨61,86,87⟩ ∪ [549,∞)` and its Apéry table -/

def wL : List ℕ :=
  [0, 550, 551, 430, 431, 432, 433, 434, 435, 558, 559, 560, 561, 562,
   258, 259, 260, 261, 567, 568, 569, 570, 571, 572, 573, 86, 87, 576,
   516, 517, 518, 519, 520, 521, 522, 584, 585, 586, 587, 344, 345, 346,
   347, 348, 593, 594, 595, 596, 597, 598, 172, 173, 174, 602, 603, 604,
   605, 606, 607, 608, 609]

def repsL : List (List ℕ) :=
  [[], [], [], [86, 86, 86, 86, 86], [86, 86, 86, 86, 87],
   [86, 86, 86, 87, 87], [86, 86, 87, 87, 87], [86, 87, 87, 87, 87],
   [87, 87, 87, 87, 87], [], [], [], [], [], [86, 86, 86], [86, 86, 87],
   [86, 87, 87], [87, 87, 87], [], [], [], [], [], [], [], [86], [87], [],
   [86, 86, 86, 86, 86, 86], [86, 86, 86, 86, 86, 87],
   [86, 86, 86, 86, 87, 87], [86, 86, 86, 87, 87, 87],
   [86, 86, 87, 87, 87, 87], [86, 87, 87, 87, 87, 87],
   [87, 87, 87, 87, 87, 87], [], [], [], [], [86, 86, 86, 86],
   [86, 86, 86, 87], [86, 86, 87, 87], [86, 87, 87, 87], [87, 87, 87, 87],
   [], [], [], [], [], [], [86, 86], [86, 87], [87, 87],
   [86, 86, 86, 86, 86, 86, 86], [86, 86, 86, 86, 86, 86, 87],
   [86, 86, 86, 86, 86, 87, 87], [86, 86, 86, 86, 87, 87, 87],
   [86, 86, 86, 87, 87, 87, 87], [86, 86, 87, 87, 87, 87, 87],
   [86, 87, 87, 87, 87, 87, 87], [87, 87, 87, 87, 87, 87, 87]]

/-- The numerical semigroup `⟨61,86,87⟩ ∪ [549,∞)`, constructed by the
generic generated-semigroup constructor of `AperyCertificate`. -/
def S61 : NS :=
  ofGenerators 61 (by norm_num) (by norm_num) [61, 86, 87]
    (by decide) (by decide) 549 (by norm_num) (by norm_num)

/-- The Apéry table function extracted from `wL`. -/
def w61 : ℕ → ℕ := fun r => wL.getD r 0

/-- `wL` passes the kernel-checkable Apéry certificate. -/
lemma checkS61 : checkApery 61 [61, 86, 87] 549 wL repsL = true := by
  decide

/-- `w61` is the Apéry table of `S61`. -/
theorem aperyTable61 : IsAperyTable S61 w61 :=
  checkApery_sound 61 (by norm_num) (by norm_num) [61, 86, 87]
    (by decide) (by decide) 549 (by norm_num) (by norm_num)
    wL repsL checkS61

lemma mult61 : S61.mult = 61 :=
  mult_ofGenerators 61 (by norm_num) (by norm_num) [61, 86, 87]
    (by decide) (by decide) 549 (by norm_num) (by norm_num)

lemma conductor61 : S61.conductor = 549 := by
  have hsup' : Finset.sup (Finset.range 61) w61 = 609 := by
    change Finset.sup (Finset.range 61) (fun r => wL.getD r 0) = 609
    decide
  rw [conductor_eq_table_sup aperyTable61, mult61]
  change Finset.sup (Finset.range 61) w61 - 61 + 1 = 549
  rw [hsup']

lemma q61 : S61.q = 9 := by
  unfold NS.q
  rw [conductor61, mult61]

lemma rho61 : S61.rho = 0 := by
  unfold NS.rho
  rw [q61, mult61, conductor61]

lemma L_card61 : S61.L.card = 105 := by
  rw [L_card_eq_table aperyTable61]
  have hsum : (∑ r ∈ Finset.range 61,
      (549 + 61 - 1 - wL.getD r 0) / 61) = 105 := by
    decide
  simpa [w61, mult61, conductor61] using hsum

/-! ## Lower primitives `n = 3` and top-level `p_9 = 25`, `d_9 = 36` -/

/-- Computable primitivity test using an Apéry table. -/
def primCheck (m : ℕ) (wL : List ℕ) (x : ℕ) : Bool :=
  decide (0 < x) && decide (wL.getD (x % m) 0 ≤ x) &&
    (List.range x).all (fun y =>
      decide (¬ (0 < y ∧ wL.getD (y % m) 0 ≤ y ∧
        wL.getD ((x - y) % m) 0 ≤ x - y)))

lemma primCheck_iff (S : NS) (w : ℕ → ℕ) (ht : IsAperyTable S w)
    (m : ℕ) (hm : S.mult = m) (wL : List ℕ)
    (hw : ∀ r, w r = wL.getD r 0) (x : ℕ) :
    primCheck m wL x = true ↔ S.IsPrimitive x := by
  rw [isPrimitive_iff_table ht x]
  unfold primCheck
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨⟨hpos, hle⟩, hall⟩
    refine ⟨hpos, ?_, ?_⟩
    · have hle' : w (x % S.mult) ≤ x := by
        rw [hm, hw]
        exact hle
      exact hle'
    · intro y hypos hylt hconj
      have hmem := List.mem_range.mpr hylt
      have h1 : w (y % S.mult) ≤ y := hconj.1
      have h2 : w ((x - y) % S.mult) ≤ x - y := hconj.2
      rw [hm, hw] at h1 h2
      exact (hall y hmem) ⟨hypos, h1, h2⟩
  · rintro ⟨hpos, hle, hno⟩
    refine ⟨⟨hpos, ?_⟩, ?_⟩
    · have hle' := hle
      rw [hm, hw] at hle'
      exact hle'
    · intro y hmem
      intro hconj
      have hylt := List.mem_range.mp hmem
      have h1 : w (y % S.mult) ≤ y := by rw [hm, hw]; exact hconj.2.1
      have h2 : w ((x - y) % S.mult) ≤ x - y := by rw [hm, hw]; exact hconj.2.2
      exact hno y hconj.1 hylt ⟨h1, h2⟩

/-- `S.Pleft` computed from the Apéry table. -/
lemma Pleft_eq_filter (S : NS) (w : ℕ → ℕ) (ht : IsAperyTable S w)
    (m : ℕ) (hm : S.mult = m) (wL : List ℕ)
    (hw : ∀ r, w r = wL.getD r 0) :
    S.Pleft = (((List.range S.conductor).filter (primCheck m wL)).toFinset) := by
  classical
  ext x
  rw [NS.mem_Pleft, NS.mem_primitives]
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨hprim, hlt⟩
    exact ⟨hlt, (primCheck_iff S w ht m hm wL hw x).2 hprim⟩
  · rintro ⟨hlt, hck⟩
    exact ⟨(primCheck_iff S w ht m hm wL hw x).1 hck, hlt⟩

lemma Pleft_card61 : S61.Pleft.card = 3 := by
  have hP := Pleft_eq_filter S61 w61 aperyTable61 61 mult61 wL (fun r => rfl)
  rw [hP, conductor61]
  rw [List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  decide

/-- `x ∈ [c,c+m)` is the same as `x = c+i` with `i<m`. -/
lemma mem_shiftRange {c m x : ℕ} :
    x ∈ ((List.range m).map (fun i => c + i)) ↔ c ≤ x ∧ x < c + m := by
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · rintro ⟨hge, hlt⟩
    exact ⟨x - c, by omega, by omega⟩

/-- `Plevel q` computed from the Apéry table. -/
lemma Plevel_q_eq_filter (S : NS) (w : ℕ → ℕ) (ht : IsAperyTable S w)
    (m : ℕ) (hm : S.mult = m) (wL : List ℕ)
    (hw : ∀ r, w r = wL.getD r 0) :
    S.Plevel S.q =
      ((((List.range m).map (fun i => S.conductor + i)).filter
        (primCheck m wL)).toFinset) := by
  classical
  ext x
  rw [NS.mem_Plevel]
  simp only [List.mem_toFinset, List.mem_filter, mem_shiftRange]
  constructor
  · rintro ⟨hxS, hlev, hprim⟩
    have hq := (S.inLevel_q_iff).1 hlev
    have hq2 := hq
    rw [hm] at hq2
    refine ⟨⟨hq2.1, hq2.2⟩, ?_⟩
    exact (primCheck_iff S w ht m hm wL hw x).2 ((NS.mem_primitives).1 hprim)
  · rintro ⟨⟨hge, hlt⟩, hck⟩
    have hlt' : x < S.conductor + S.mult := by rw [hm]; exact hlt
    have hxS : x ∈ S := S.mem_of_conductor_le hge
    have hlev : S.inLevel S.q x := (S.inLevel_q_iff).2 ⟨hge, hlt'⟩
    exact ⟨hxS, hlev, (NS.mem_primitives).2
      ((primCheck_iff S w ht m hm wL hw x).1 hck)⟩

lemma p_q61 : S61.p S61.q = 25 := by
  unfold NS.p
  have hP := Plevel_q_eq_filter S61 w61 aperyTable61 61 mult61 wL (fun r => rfl)
  rw [hP, conductor61]
  have hnod : (((List.range 61).map (fun i => 549 + i)).filter
      (primCheck 61 wL)).Nodup := by
    decide
  rw [List.toFinset_card_of_nodup hnod]
  decide

lemma dq61 : S61.dq = 36 := by
  have h := S61.p_q_add_dq
  rw [p_q61, mult61] at h
  omega

lemma W0_61 : S61.W0 = -9 := by
  unfold NS.W0
  rw [Pleft_card61, L_card61, q61, dq61, rho61]
  norm_num

/-! ## Exact lower level residue sets and their cardinalities -/

/-- Canonical sorted list of residues `r < m` whose Apéry element `w_r` lies
in the exact Apéry level `I_j`. -/
def levelRes (m rho j : ℕ) (wL : List ℕ) : List ℕ :=
  (List.range m).filter (fun r =>
    decide (j * m - rho ≤ wL.getD r 0 ∧ wL.getD r 0 < (j + 1) * m - rho))

lemma levelRes_eq_Xlevel_card (j : ℕ) :
    (S61.Xlevel j).card = (levelRes 61 0 j wL).length := by
  rw [Xlevel_card_eq_table aperyTable61, mult61]
  have hf : (Finset.range 61).filter (fun r => S61.inLevel j (w61 r)) =
      (levelRes 61 0 j wL).toFinset := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset,
      List.mem_filter, List.mem_range, levelRes]
    constructor
    · rintro ⟨hr, hlev⟩
      refine ⟨hr, ?_⟩
      rw [decide_eq_true_eq]
      simpa [w61, mult61, rho61, NS.inLevel] using hlev
    · rintro ⟨hr, hck⟩
      refine ⟨hr, ?_⟩
      have hck' := of_decide_eq_true hck
      simpa [w61, mult61, rho61, NS.inLevel] using hck'
  rw [hf]
  exact List.toFinset_card_of_nodup (by
    unfold levelRes
    exact List.nodup_range.filter _)

/-- The six nonempty lower exact levels are `1,2,4,5,7,8`; their residue
sets are the six arithmetic progressions listed in the certificate. -/
lemma alpha_lower :
    (S61.Xlevel 1).card = 2 ∧ (S61.Xlevel 2).card = 3 ∧
    (S61.Xlevel 3).card = 0 ∧ (S61.Xlevel 4).card = 4 ∧
    (S61.Xlevel 5).card = 5 ∧ (S61.Xlevel 6).card = 0 ∧
    (S61.Xlevel 7).card = 6 ∧ (S61.Xlevel 8).card = 7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [levelRes_eq_Xlevel_card] <;> decide)

lemma levelRes_explicit :
    levelRes 61 0 1 wL = [25, 26] ∧
    levelRes 61 0 2 wL = [50, 51, 52] ∧
    levelRes 61 0 4 wL = [14, 15, 16, 17] ∧
    levelRes 61 0 5 wL = [39, 40, 41, 42, 43] ∧
    levelRes 61 0 7 wL = [3, 4, 5, 6, 7, 8] ∧
    levelRes 61 0 8 wL = [28, 29, 30, 31, 32, 33, 34] := by
  decide

/-! ## Kneser extremal formula `μ(m,a,b)` and Pollard rows -/

def ceilDiv (a h : ℕ) : ℕ := (a + h - 1) / h

/-- The extremal Kneser sumset size
`μ(m,a,b) = min_{h|m} h(ceil(a/h)+ceil(b/h)-1)`, capped at `m`. -/
def mu (m a b : ℕ) : ℕ :=
  (List.range (m + 1)).foldl (fun acc h =>
    if h ≠ 0 ∧ m % h = 0 then
      min acc (h * (ceilDiv a h + ceilDiv b h - 1))
    else acc) m

/-- Cardinality of the residue sumset `A+B ⊆ ℤ/mℤ` for canonical lists
`A,B ⊆ [0,m)`. -/
def sumCard (m : ℕ) (A B : List ℕ) : ℕ :=
  ((List.range m).filter (fun x =>
    A.any (fun a => B.any (fun b => (a + b) % m == x)))).length

/-- Representation count `r_{A+B}(x)` of a residue `x` modulo `m`. -/
def repCount (m : ℕ) (A B : List ℕ) (x : ℕ) : ℕ :=
  (A.flatMap (fun a => B.map (fun b => (a + b) % m))).count x

/-- Left side of the two-summand Pollard inequality. -/
def pollardLHS (m : ℕ) (A B : List ℕ) (t : ℕ) : ℕ :=
  (List.range m).foldl (fun s x => s + min (repCount m A B x) t) 0

/-- The two-summand Pollard bound `t min(m, |A|+|B|-t)`. -/
def pollardRHS (m : ℕ) (A B : List ℕ) (t : ℕ) : ℕ :=
  t * min m (A.length + B.length - t)

/-- The six nonempty lower exact levels `{1,2,4,5,7,8}`. -/
def lowerLevels : List ℕ := [1, 2, 4, 5, 7, 8]

/-- Unordered pairs of nonempty lower exact levels. -/
def exactPairs : List (ℕ × ℕ) :=
  lowerLevels.flatMap (fun i =>
    (lowerLevels.filter (fun j => i ≤ j)).map (fun j => (i, j)))

/-- All `77` two-summand Pollard rows `(i,j,t)` with `i≤j` lower exact
levels and `1 ≤ t ≤ min(α_i, α_j)`. -/
def pollardRows : List (ℕ × ℕ × ℕ) :=
  exactPairs.flatMap (fun p =>
    let A := levelRes 61 0 p.1 wL
    let B := levelRes 61 0 p.2 wL
    (List.range (min A.length B.length)).map
      (fun t0 => (p.1, p.2, t0 + 1)))

/-- Cumulative lower residue set `L_r = {r ∈ ℤ/61ℤ : level(w_r) ≤ r}`. -/
def cumRes (m : ℕ) (wL : List ℕ) (r : ℕ) : List ℕ :=
  (List.range m).filter (fun i => decide (wL.getD i 0 < (r + 1) * m))

/-- The `12` unordered cumulative pairs `(a,b)` with `1≤a≤b` and
`a+b+1≤8`. -/
def cumPairs : List (ℕ × ℕ) :=
  (List.range 8).flatMap (fun a0 =>
    let a := a0 + 1
    (List.range 8).filterMap (fun b0 =>
      let b := b0 + 1
      if a ≤ b ∧ a + b + 1 ≤ 8 then some (a, b) else none))

lemma exactPairs_length : exactPairs.length = 21 := by decide
lemma pollardRows_length : pollardRows.length = 77 := by decide
lemma cumPairs_length : cumPairs.length = 12 := by decide

/-- Statement that all 21 exact-level Kneser bounds are equalities. -/
def ExactKneserTight : Prop :=
  ∀ p ∈ exactPairs,
    sumCard 61 (levelRes 61 0 p.1 wL) (levelRes 61 0 p.2 wL) =
      mu 61 (levelRes 61 0 p.1 wL).length
        (levelRes 61 0 p.2 wL).length

/-- All 21 exact-level Kneser bounds are equalities. -/
lemma exact_kneser_tight : ExactKneserTight := by
  have h : exactPairs.all (fun p : ℕ × ℕ =>
      sumCard 61 (levelRes 61 0 p.1 wL) (levelRes 61 0 p.2 wL) ==
        mu 61 (levelRes 61 0 p.1 wL).length
          (levelRes 61 0 p.2 wL).length) = true := by
    decide
  intro p hp
  exact beq_iff_eq.mp (List.all_eq_true.mp h p hp)

/-- Statement that all 77 two-summand Pollard rows are equalities. -/
def PollardAllEqual : Prop :=
  ∀ row ∈ pollardRows,
    pollardLHS 61 (levelRes 61 0 row.1 wL)
        (levelRes 61 0 row.2.1 wL) row.2.2 =
      pollardRHS 61 (levelRes 61 0 row.1 wL)
        (levelRes 61 0 row.2.1 wL) row.2.2

/-- All 77 two-summand Pollard rows are equalities. -/
lemma pollard_all_equal : PollardAllEqual := by
  have h : pollardRows.all (fun row : ℕ × ℕ × ℕ =>
      pollardLHS 61 (levelRes 61 0 row.1 wL)
          (levelRes 61 0 row.2.1 wL) row.2.2 ==
        pollardRHS 61 (levelRes 61 0 row.1 wL)
          (levelRes 61 0 row.2.1 wL) row.2.2) = true := by
    decide
  intro row hr
  exact beq_iff_eq.mp (List.all_eq_true.mp h row hr)

/-- Statement that all 12 cumulative Kneser pairs have slack at least one. -/
def CumulativeSlack : Prop :=
  ∀ p ∈ cumPairs,
    mu 61 (cumRes 61 wL p.1).length (cumRes 61 wL p.2).length + 1 ≤
      sumCard 61 (cumRes 61 wL p.1) (cumRes 61 wL p.2)

/-- All 12 cumulative Kneser pairs have slack at least one. -/
lemma cumulative_slack : CumulativeSlack := by
  have h : cumPairs.all (fun p : ℕ × ℕ =>
      decide (mu 61 (cumRes 61 wL p.1).length (cumRes 61 wL p.2).length + 1 ≤
        sumCard 61 (cumRes 61 wL p.1) (cumRes 61 wL p.2))) = true := by
    decide
  intro p hp
  exact of_decide_eq_true (List.all_eq_true.mp h p hp)

/-! ## Proposition `prop:saturation` -/

/-- **Proposition `prop:saturation`** (Paper 28).  For
`S = ⟨61,86,87⟩ ∪ [549,∞)`: `m=61`, `c=549`, `q=9`, `ρ=0`, `n=3`,
`|L|=105`, `d_9=36`, `W_0=-9`; all 21 unordered pairs of nonempty lower
exact levels satisfy `|A_i^res + A_j^res| = μ(61,α_i,α_j)`; all 77
two-summand Pollard rows are equalities; and all 12 cumulative Kneser pairs
have slack at least one. -/
theorem prop_saturation :
    S61.mult = 61 ∧ S61.conductor = 549 ∧ S61.q = 9 ∧ S61.rho = 0 ∧
    S61.Pleft.card = 3 ∧ S61.L.card = 105 ∧ S61.dq = 36 ∧
    S61.W0 = -9 ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ 8 →
      ((S61.Xlevel j).card = 0 ↔ j = 3 ∨ j = 6)) ∧
    (levelRes 61 0 1 wL = [25, 26] ∧
      levelRes 61 0 2 wL = [50, 51, 52] ∧
      levelRes 61 0 4 wL = [14, 15, 16, 17] ∧
      levelRes 61 0 5 wL = [39, 40, 41, 42, 43] ∧
      levelRes 61 0 7 wL = [3, 4, 5, 6, 7, 8] ∧
      levelRes 61 0 8 wL = [28, 29, 30, 31, 32, 33, 34]) ∧
    exactPairs.length = 21 ∧ ExactKneserTight ∧
    pollardRows.length = 77 ∧ PollardAllEqual ∧
    cumPairs.length = 12 ∧ CumulativeSlack := by
  refine ⟨mult61, conductor61, q61, rho61, Pleft_card61, L_card61, dq61,
    W0_61, ?_, levelRes_explicit, exactPairs_length, exact_kneser_tight,
    pollardRows_length, pollard_all_equal, cumPairs_length, cumulative_slack⟩
  intro j hj1 hj8
  rw [levelRes_eq_Xlevel_card]
  interval_cases j <;> decide

end Saturation
end Paper28
