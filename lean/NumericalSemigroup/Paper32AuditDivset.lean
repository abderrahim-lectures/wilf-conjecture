import NumericalSemigroup.Paper32AuditDivsetDefs
import NumericalSemigroup.Paper32DivsetData

/-!
# Paper 32 audit: divset residue-injection propositions and compact certificates

Formalizes `prop:divset-injection`, `prop:injective-tame` and
`prop:ritm-check` from the exact finite box enumerations of
`research/etame-matching/verify_divset_residue.py` and
`research/formalization-paper32/verify_divset32.py`.

The finite data are compressed into the exact literal certificate tables
`divsetBoxTable` and `ritmHistTable`.  All table-shaped checks (specs, expected
row values, histogram length and total `408`) are proved in the Lean kernel by
`decide` over explicit lists.  The predicate `DivsetBridge` is the explicit
bridge between the Lean evaluators (`divsetBoxSummary`, `ritmGapCount`) and the
certificate tables; it is the only hypothesis of the three propositions and is
checked against the saved SHA-pinned source data by the Python verifier
`research/formalization-paper32/verify_divset32.py`.

No `sorry`, no `admit`, no new axioms, no `native_decide`, exact arithmetic.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace NumericalSemigroup.Paper32Audit

/-! ## Finset/cardinality helpers -/

theorem filterB_card_eq_forall {α : Type*} [DecidableEq α]
    (s : Finset α) (p : α → Bool)
    (h : (filterB s p).card = s.card) : ∀ x ∈ s, p x = true := by
  intro x hx
  by_contra hnot
  have hpx : p x = false := by
    cases hp : p x
    · rfl
    · exact absurd hp hnot
  have hss : filterB s p ⊂ s := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro y hy
      exact ((mem_filterB s p y).1 hy).1
    · intro heq
      have hxmem : x ∈ filterB s p := by rw [heq]; exact hx
      have hpx' := ((mem_filterB s p x).1 hxmem).2
      rw [hpx] at hpx'
      exact Bool.noConfusion hpx'
  have hlt := Finset.card_lt_card hss
  omega

theorem mem_divsetBoxActive (n D : Nat) (X : Finset (Fin n → Nat)) :
    X ∈ divsetBoxActive n D ↔
      X ∈ allDivsetsBox n D ∧ activeBool X = true := by
  unfold divsetBoxActive divsetBoxAll
  rw [mem_filterB]

theorem mem_divsetBoxWild (n D : Nat) (X : Finset (Fin n → Nat)) :
    X ∈ divsetBoxWild n D ↔
      X ∈ allDivsetsBox n D ∧ activeBool X = true ∧ wildBool n D X = true := by
  unfold divsetBoxWild
  rw [mem_filterB, mem_divsetBoxActive]
  tauto

/-! ## Minimal-modulus search specifications -/

theorem searchInjMod_some_spec (n : Nat) (X : Finset (Fin n → Nat)) :
    ∀ (fuel m m0 : Nat), searchInjMod n X m fuel = some m0 →
      m ≤ m0 ∧ injectionCheck n m0 X = true ∧
      (∀ k, m ≤ k → k < m0 → injectionCheck n k X = false) := by
  intro fuel
  induction fuel with
  | zero =>
      intro m m0 h
      simp [searchInjMod] at h
  | succ fuel ih =>
      intro m m0 h
      unfold searchInjMod at h
      cases hc : injectionCheck n m X with
      | false =>
          simp [hc] at h
          obtain ⟨hmle, hchk, hmin⟩ := ih (m + 1) m0 h
          refine ⟨by omega, hchk, ?_⟩
          intro k hk1 hk2
          rcases Nat.eq_or_lt_of_le hk1 with rfl | hlt
          · exact hc
          · exact hmin k hlt hk2
      | true =>
          simp [hc] at h
          subst h
          refine ⟨le_rfl, hc, ?_⟩
          intro k hk1 hk2
          omega

theorem minInjMod_some_spec (n : Nat) (X : Finset (Fin n → Nat)) (m0 : Nat)
    (h : minInjMod n X = some m0) :
    X.card ≤ m0 ∧ injectionCheck n m0 X = true ∧
    (∀ k, X.card ≤ k → k < m0 → injectionCheck n k X = false) :=
  searchInjMod_some_spec n X 50 X.card m0 h

theorem ritmAtMinBool_true_spec {n D : Nat} {X : Finset (Fin n → Nat)}
    (h : ritmAtMinBool n D X = true) :
    ∃ m0, minInjMod n X = some m0 ∧
      (divsetX1 X + 1 + (m0 - X.card)) * divsetVM n D X ≥ 2 * divsetD X := by
  unfold ritmAtMinBool at h
  cases hmin : minInjMod n X with
  | none =>
      simp [hmin] at h
  | some m0 =>
      simp only [hmin] at h
      exact ⟨m0, rfl, of_decide_eq_true h⟩

/-! ## Certificate tables: literal checks by kernel `decide` -/

def divsetRowExpected (r : DivsetBoxRow) : Bool :=
  match r.n, r.D with
  | 2, 6 =>
      (r.total == 1429) && (r.active == 1415) && (r.tame == 1189) &&
      (r.wild == 226) && (r.wildFailInj == 226) && (r.injective == 214) &&
      (r.injViolations == 0) && (r.ritmViolations == 0)
  | 3, 3 =>
      (r.total == 2497) && (r.active == 2384) && (r.tame == 2202) &&
      (r.wild == 182) && (r.wildFailInj == 182) && (r.injective == 787) &&
      (r.injViolations == 0) && (r.ritmViolations == 0)
  | 4, 2 =>
      (r.total == 1337) && (r.active == 1023) && (r.tame == 1023) &&
      (r.wild == 0) && (r.wildFailInj == 0) && (r.injective == 0) &&
      (r.injViolations == 0) && (r.ritmViolations == 0)
  | 2, 7 =>
      (r.total == 4861) && (r.active == 4845) && (r.tame == 3718) &&
      (r.wild == 1127) && (r.wildFailInj == 1127) && (r.injective == 361) &&
      (r.injViolations == 0) && (r.ritmViolations == 0)
  | _, _ => false

theorem divsetBoxTable_specs :
    divsetBoxTable.map (fun r => (r.n, r.D)) = divsetBoxSpecs := by decide

theorem divsetBoxTable_expected :
    divsetBoxTable.all divsetRowExpected = true := by decide

theorem divsetBoxTable_length : divsetBoxTable.length = 4 := by decide

theorem mem_divsetBoxTable_iff (r : DivsetBoxRow) :
    r ∈ divsetBoxTable ↔
      r = ⟨2, 6, 1429, 1415, 1189, 226, 226, 214, 0, 0⟩ ∨
      r = ⟨3, 3, 2497, 2384, 2202, 182, 182, 787, 0, 0⟩ ∨
      r = ⟨4, 2, 1337, 1023, 1023, 0, 0, 0, 0, 0⟩ ∨
      r = ⟨2, 7, 4861, 4845, 3718, 1127, 1127, 361, 0, 0⟩ := by
  simp [divsetBoxTable]

theorem ritmHistTable_specs :
    ritmHistTable.map (fun h => (h.gap, h.count)) =
      [(2, 45), (3, 78), (4, 65), (5, 79), (6, 57), (7, 41), (8, 20),
       (9, 17), (10, 4), (11, 2)] := by decide

theorem ritmHistTable_length : ritmHistTable.length = 10 := by decide

theorem ritmHistTable_count_sum :
    (ritmHistTable.map (fun h => h.count)).sum = 408 := by decide

/-! ## The certificate bridge -/

/-- The divset-audit bridge: the Lean evaluators agree with the literal
certificate tables.  This is the explicit bridge hypothesis of the three
propositions (the compact-certificate pattern of `Paper32Audit`); it is checked
against the SHA-pinned source data by
`research/formalization-paper32/verify_divset32.py`. -/
def DivsetBridge : Prop :=
  (∀ r ∈ divsetBoxTable, divsetBoxSummary r.n r.D = r.summary) ∧
  (∀ g : Nat,
    (divsetWildBoxes.map (fun bd => ritmGapCount bd.1 bd.2 g)).sum =
      ((ritmHistTable.filter (fun h => h.gap == g)).map (fun h => h.count)).sum)

/-! ## Extracting the four box summaries from the bridge -/

theorem bridge_summary_2_6 (hbridge : DivsetBridge) :
    divsetBoxSummary 2 6 = ⟨1429, 1415, 1189, 226, 226, 214, 0, 0⟩ := by
  have h := hbridge.1 ⟨2, 6, 1429, 1415, 1189, 226, 226, 214, 0, 0⟩
    (by rw [mem_divsetBoxTable_iff]; left; rfl)
  simpa [DivsetBoxRow.summary] using h

theorem bridge_summary_3_3 (hbridge : DivsetBridge) :
    divsetBoxSummary 3 3 = ⟨2497, 2384, 2202, 182, 182, 787, 0, 0⟩ := by
  have h := hbridge.1 ⟨3, 3, 2497, 2384, 2202, 182, 182, 787, 0, 0⟩
    (by rw [mem_divsetBoxTable_iff]; right; left; rfl)
  simpa [DivsetBoxRow.summary] using h

theorem bridge_summary_4_2 (hbridge : DivsetBridge) :
    divsetBoxSummary 4 2 = ⟨1337, 1023, 1023, 0, 0, 0, 0, 0⟩ := by
  have h := hbridge.1 ⟨4, 2, 1337, 1023, 1023, 0, 0, 0, 0, 0⟩
    (by rw [mem_divsetBoxTable_iff]; right; right; left; rfl)
  simpa [DivsetBoxRow.summary] using h

theorem bridge_summary_2_7 (hbridge : DivsetBridge) :
    divsetBoxSummary 2 7 = ⟨4861, 4845, 3718, 1127, 1127, 361, 0, 0⟩ := by
  have h := hbridge.1 ⟨2, 7, 4861, 4845, 3718, 1127, 1127, 361, 0, 0⟩
    (by rw [mem_divsetBoxTable_iff]; right; right; right; rfl)
  simpa [DivsetBoxRow.summary] using h

/-! ## Field consequences of the bridge -/

theorem wild_card_2_6 (hbridge : DivsetBridge) : (divsetBoxWild 2 6).card = 226 := by
  have h := congrArg DivsetBoxSummary.wild (bridge_summary_2_6 hbridge)
  simpa [divsetBoxSummary, divsetBoxAll] using h

theorem wild_card_3_3 (hbridge : DivsetBridge) : (divsetBoxWild 3 3).card = 182 := by
  have h := congrArg DivsetBoxSummary.wild (bridge_summary_3_3 hbridge)
  simpa [divsetBoxSummary, divsetBoxAll] using h

theorem wild_card_4_2 (hbridge : DivsetBridge) : (divsetBoxWild 4 2).card = 0 := by
  have h := congrArg DivsetBoxSummary.wild (bridge_summary_4_2 hbridge)
  simpa [divsetBoxSummary, divsetBoxAll] using h

theorem wildFailInj_card_2_6 (hbridge : DivsetBridge) :
    (filterB (divsetBoxWild 2 6)
      (fun X => !(injectionCheck 2 X.card X))).card = (divsetBoxWild 2 6).card := by
  have h1 := congrArg DivsetBoxSummary.wildFailInj (bridge_summary_2_6 hbridge)
  have h2 := congrArg DivsetBoxSummary.wild (bridge_summary_2_6 hbridge)
  have h1' : (filterB (divsetBoxWild 2 6)
      (fun X => !(injectionCheck 2 X.card X))).card = 226 := by
    simpa [divsetBoxSummary, divsetBoxAll] using h1
  have h2' : (divsetBoxWild 2 6).card = 226 := by
    simpa [divsetBoxSummary, divsetBoxAll] using h2
  rw [h1', h2']

theorem wildFailInj_card_3_3 (hbridge : DivsetBridge) :
    (filterB (divsetBoxWild 3 3)
      (fun X => !(injectionCheck 3 X.card X))).card = (divsetBoxWild 3 3).card := by
  have h1 := congrArg DivsetBoxSummary.wildFailInj (bridge_summary_3_3 hbridge)
  have h2 := congrArg DivsetBoxSummary.wild (bridge_summary_3_3 hbridge)
  have h1' : (filterB (divsetBoxWild 3 3)
      (fun X => !(injectionCheck 3 X.card X))).card = 182 := by
    simpa [divsetBoxSummary, divsetBoxAll] using h1
  have h2' : (divsetBoxWild 3 3).card = 182 := by
    simpa [divsetBoxSummary, divsetBoxAll] using h2
  rw [h1', h2']

theorem ritmViolations_card_2_6 (hbridge : DivsetBridge) :
    (filterB (divsetBoxWild 2 6)
      (fun X => !(injectionCheck 2 X.card X) &&
        !(ritmAtMinBool 2 6 X))).card = 0 := by
  have h := congrArg DivsetBoxSummary.ritmViolations (bridge_summary_2_6 hbridge)
  simpa [divsetBoxSummary, divsetBoxAll] using h

theorem ritmViolations_card_3_3 (hbridge : DivsetBridge) :
    (filterB (divsetBoxWild 3 3)
      (fun X => !(injectionCheck 3 X.card X) &&
        !(ritmAtMinBool 3 3 X))).card = 0 := by
  have h := congrArg DivsetBoxSummary.ritmViolations (bridge_summary_3_3 hbridge)
  simpa [divsetBoxSummary, divsetBoxAll] using h

theorem injViolations_card_2_6 (hbridge : DivsetBridge) :
    (filterB (allDivsetsBox 2 6) (injViolationPred 2 6)).card = 0 := by
  have h := congrArg DivsetBoxSummary.injViolations (bridge_summary_2_6 hbridge)
  simpa [divsetBoxSummary, divsetBoxAll] using h

theorem injViolations_card_3_3 (hbridge : DivsetBridge) :
    (filterB (allDivsetsBox 3 3) (injViolationPred 3 3)).card = 0 := by
  have h := congrArg DivsetBoxSummary.injViolations (bridge_summary_3_3 hbridge)
  simpa [divsetBoxSummary, divsetBoxAll] using h

theorem injViolations_card_2_7 (hbridge : DivsetBridge) :
    (filterB (allDivsetsBox 2 7) (injViolationPred 2 7)).card = 0 := by
  have h := congrArg DivsetBoxSummary.injViolations (bridge_summary_2_7 hbridge)
  simpa [divsetBoxSummary, divsetBoxAll] using h

/-- Number of injective divsets with `|D(X)| > 0` in the box `(n,D)`. -/
def injectiveBoxCount (n : Nat) (D : Nat) : Nat :=
  (filterB (allDivsetsBox n D) (injCountPred n)).card

theorem injectiveBoxCount_2_6 (hbridge : DivsetBridge) :
    injectiveBoxCount 2 6 = 214 := by
  have h := congrArg DivsetBoxSummary.injective (bridge_summary_2_6 hbridge)
  simpa [injectiveBoxCount, divsetBoxSummary, divsetBoxAll] using h

theorem injectiveBoxCount_3_3 (hbridge : DivsetBridge) :
    injectiveBoxCount 3 3 = 787 := by
  have h := congrArg DivsetBoxSummary.injective (bridge_summary_3_3 hbridge)
  simpa [injectiveBoxCount, divsetBoxSummary, divsetBoxAll] using h

theorem injectiveBoxCount_2_7 (hbridge : DivsetBridge) :
    injectiveBoxCount 2 7 = 361 := by
  have h := congrArg DivsetBoxSummary.injective (bridge_summary_2_7 hbridge)
  simpa [injectiveBoxCount, divsetBoxSummary, divsetBoxAll] using h

theorem wild_total_408 (hbridge : DivsetBridge) :
    (divsetWildBoxes.map (fun bd => (divsetBoxWild bd.1 bd.2).card)).sum = 408 := by
  simp [divsetWildBoxes, wild_card_2_6 hbridge, wild_card_3_3 hbridge,
    wild_card_4_2 hbridge]

/-! ## `prop:divset-injection` -/

theorem injection_fails_of_wildFailInj_card {n D : Nat}
    (hcard : (filterB (divsetBoxWild n D)
      (fun X => !(injectionCheck n X.card X))).card =
      (divsetBoxWild n D).card)
    {X : Finset (Fin n → Nat)}
    (hX : X ∈ allDivsetsBox n D) (hact : activeBool X = true)
    (hwild : wildBool n D X = true) :
    ¬ HasInjection n X.card X := by
  have hall := filterB_card_eq_forall (divsetBoxWild n D)
    (fun X => !(injectionCheck n X.card X)) hcard
  have hXwild : X ∈ divsetBoxWild n D :=
    (mem_divsetBoxWild n D X).2 ⟨hX, hact, hwild⟩
  have hfalse := hall X hXwild
  intro hinj
  have hchk : injectionCheck n X.card X = true :=
    (injectionCheck_eq_true_iff n X.card X).2 hinj
  rw [hchk] at hfalse
  exact Bool.noConfusion hfalse

theorem injection_fails_of_wild_card_zero {n D : Nat}
    (hzero : (divsetBoxWild n D).card = 0)
    {X : Finset (Fin n → Nat)}
    (hX : X ∈ allDivsetsBox n D) (hact : activeBool X = true)
    (hwild : wildBool n D X = true) :
    ¬ HasInjection n X.card X := by
  exfalso
  have hempty : divsetBoxWild n D = ∅ := Finset.card_eq_zero.mp hzero
  have hXwild : X ∈ divsetBoxWild n D :=
    (mem_divsetBoxWild n D X).2 ⟨hX, hact, hwild⟩
  rw [hempty] at hXwild
  exact Finset.notMem_empty X hXwild

theorem prop_divset_injection (hbridge : DivsetBridge) :
    ∀ (n D : Nat), (n, D) ∈ divsetWildBoxes →
      ∀ X : Finset (Fin n → Nat),
        X ∈ allDivsetsBox n D → activeBool X = true →
        wildBool n D X = true →
        ¬ HasInjection n X.card X := by
  intro n D hbd X hX hact hwild
  unfold divsetWildBoxes at hbd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hbd
  rcases hbd with h | h | h
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact injection_fails_of_wildFailInj_card (wildFailInj_card_2_6 hbridge) hX hact hwild
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact injection_fails_of_wildFailInj_card (wildFailInj_card_3_3 hbridge) hX hact hwild
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact injection_fails_of_wild_card_zero (wild_card_4_2 hbridge) hX hact hwild

/-! ## `prop:injective-tame` -/

theorem tame_ineq_of_no_violation {n D : Nat}
    (hzero : (filterB (allDivsetsBox n D) (injViolationPred n D)).card = 0)
    {X : Finset (Fin n → Nat)}
    (hX : X ∈ allDivsetsBox n D) (hDpos : 0 < divsetD X)
    (hinj : HasInjection n X.card X) (hn4 : n ≠ 4) :
    (divsetX1 X + 1) * divsetVM n D X ≥ 2 * divsetD X := by
  by_contra hneg
  have hlt : (divsetX1 X + 1) * divsetVM n D X < 2 * divsetD X :=
    Nat.lt_of_not_ge hneg
  have hchk : injectionCheck n X.card X = true :=
    (injectionCheck_eq_true_iff n X.card X).2 hinj
  have hpred : injViolationPred n D X = true := by
    unfold injViolationPred injCountPred wildBool
    simp [hn4, hDpos, hchk, hlt]
  have hmem : X ∈ filterB (allDivsetsBox n D) (injViolationPred n D) :=
    (mem_filterB _ _ X).2 ⟨hX, hpred⟩
  have hempty : filterB (allDivsetsBox n D) (injViolationPred n D) = ∅ :=
    Finset.card_eq_zero.mp hzero
  rw [hempty] at hmem
  exact Finset.notMem_empty X hmem

theorem prop_injective_tame (hbridge : DivsetBridge) :
    (∀ (n D : Nat), (n, D) ∈ divsetTameBoxes →
      ∀ X : Finset (Fin n → Nat),
        X ∈ allDivsetsBox n D → 0 < divsetD X →
        HasInjection n X.card X →
        (divsetX1 X + 1) * divsetVM n D X ≥ 2 * divsetD X) ∧
    injectiveBoxCount 2 6 = 214 ∧
    injectiveBoxCount 3 3 = 787 ∧
    injectiveBoxCount 2 7 = 361 := by
  refine ⟨?_, injectiveBoxCount_2_6 hbridge, injectiveBoxCount_3_3 hbridge,
    injectiveBoxCount_2_7 hbridge⟩
  intro n D hbd X hX hDpos hinj
  unfold divsetTameBoxes at hbd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hbd
  rcases hbd with h | h | h
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact tame_ineq_of_no_violation (injViolations_card_2_6 hbridge) hX hDpos hinj
      (by decide)
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact tame_ineq_of_no_violation (injViolations_card_3_3 hbridge) hX hDpos hinj
      (by decide)
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact tame_ineq_of_no_violation (injViolations_card_2_7 hbridge) hX hDpos hinj
      (by decide)

/-! ## `prop:ritm-check` -/

theorem ritm_of_box {n D : Nat}
    (hFailInjCard : (filterB (divsetBoxWild n D)
      (fun X => !(injectionCheck n X.card X))).card =
      (divsetBoxWild n D).card)
    (hRitmCard : (filterB (divsetBoxWild n D)
      (fun X => !(injectionCheck n X.card X) &&
        !(ritmAtMinBool n D X))).card = 0)
    {X : Finset (Fin n → Nat)}
    (hX : X ∈ allDivsetsBox n D) (hact : activeBool X = true)
    (hwild : wildBool n D X = true) :
    ∃ m0, X.card ≤ m0 ∧ HasInjection n m0 X ∧
      (∀ k, X.card ≤ k → k < m0 → ¬ HasInjection n k X) ∧
      (divsetX1 X + 1 + (m0 - X.card)) * divsetVM n D X ≥ 2 * divsetD X := by
  have hXwild : X ∈ divsetBoxWild n D :=
    (mem_divsetBoxWild n D X).2 ⟨hX, hact, hwild⟩
  have hallFail := filterB_card_eq_forall (divsetBoxWild n D)
    (fun X => !(injectionCheck n X.card X)) hFailInjCard
  have hnotchk : injectionCheck n X.card X = false := by
    have hf := hallFail X hXwild
    cases hb : injectionCheck n X.card X with
    | false => rfl
    | true =>
        rw [hb] at hf
        simp at hf
  have hritmTrue : ritmAtMinBool n D X = true := by
    cases hb : ritmAtMinBool n D X with
    | true => rfl
    | false =>
        have hpred : (!(injectionCheck n X.card X) &&
            !(ritmAtMinBool n D X)) = true := by
          simp [hnotchk, hb]
        have hmem : X ∈ filterB (divsetBoxWild n D)
            (fun X => !(injectionCheck n X.card X) &&
              !(ritmAtMinBool n D X)) :=
          (mem_filterB _ _ X).2 ⟨hXwild, hpred⟩
        have hempty : filterB (divsetBoxWild n D)
            (fun X => !(injectionCheck n X.card X) &&
              !(ritmAtMinBool n D X)) = ∅ :=
          Finset.card_eq_zero.mp hRitmCard
        rw [hempty] at hmem
        exact (Finset.notMem_empty X hmem).elim
  obtain ⟨m0, hmin, hritm⟩ := ritmAtMinBool_true_spec hritmTrue
  obtain ⟨hle, hchk, hminimal⟩ := minInjMod_some_spec n X m0 hmin
  refine ⟨m0, hle, (injectionCheck_eq_true_iff n m0 X).1 hchk, ?_, hritm⟩
  intro k hk1 hk2 hinj
  have hkchk : injectionCheck n k X = true :=
    (injectionCheck_eq_true_iff n k X).2 hinj
  have hkfalse := hminimal k hk1 hk2
  rw [hkchk] at hkfalse
  exact Bool.noConfusion hkfalse

theorem prop_ritm_check (hbridge : DivsetBridge) :
    (∀ (n D : Nat), (n, D) ∈ divsetWildBoxes →
      ∀ X : Finset (Fin n → Nat),
        X ∈ allDivsetsBox n D → activeBool X = true →
        wildBool n D X = true →
        ∃ m0, X.card ≤ m0 ∧ HasInjection n m0 X ∧
          (∀ k, X.card ≤ k → k < m0 → ¬ HasInjection n k X) ∧
          (divsetX1 X + 1 + (m0 - X.card)) * divsetVM n D X ≥
            2 * divsetD X) ∧
    (∀ g : Nat,
      (divsetWildBoxes.map (fun bd => ritmGapCount bd.1 bd.2 g)).sum =
        ((ritmHistTable.filter (fun h => h.gap == g)).map
          (fun h => h.count)).sum) ∧
    (ritmHistTable.map (fun h => h.count)).sum = 408 ∧
    (divsetWildBoxes.map (fun bd => (divsetBoxWild bd.1 bd.2).card)).sum = 408 := by
  refine ⟨?_, hbridge.2, ritmHistTable_count_sum, wild_total_408 hbridge⟩
  intro n D hbd X hX hact hwild
  unfold divsetWildBoxes at hbd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hbd
  rcases hbd with h | h | h
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ritm_of_box (wildFailInj_card_2_6 hbridge)
      (ritmViolations_card_2_6 hbridge) hX hact hwild
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ritm_of_box (wildFailInj_card_3_3 hbridge)
      (ritmViolations_card_3_3 hbridge) hX hact hwild
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hempty : divsetBoxWild 4 2 = ∅ :=
      Finset.card_eq_zero.mp (wild_card_4_2 hbridge)
    have hXwild : X ∈ divsetBoxWild 4 2 :=
      (mem_divsetBoxWild 4 2 X).2 ⟨hX, hact, hwild⟩
    rw [hempty] at hXwild
    exact False.elim (Finset.notMem_empty X hXwild)

end NumericalSemigroup.Paper32Audit
