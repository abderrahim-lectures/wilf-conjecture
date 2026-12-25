import NumericalSemigroup.Paper30CensusTally

/-!
# Paper 30: exact census walls and the restricted `q = 2` scan
(Proposition `prop:census-walls`)

The genus `<= 13` wall counts `2023, 8, 332, 129` are obtained from the packed
Kunz census of `Paper30CensusData`.  The per-multiplicity tallies are checked by
kernel `decide` separately (to keep kernel reduction small), then combined.

The restricted `q = 2` Kunz scan (`k_{m-1} = 2`, nonempty `A subseteq {1,...,m-2}`)
is formalized directly by bitmask rows; all `2036` rows for `m <= 12` pass, and
at `m = 13` the first `52` rows pass while row `53` (mask `53`, `A = {1,3,5,6}`)
is the first failure.  Thus `2089` rows are tested up to and including the
witness, and `2088` pass before it.
-/

namespace NumericalSemigroup.Paper30Walls

open NumericalSemigroup.Paper30.CensusData

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false

/-! ## Per-multiplicity packed-Kunz tallies

The kernel `decide` checks of `tallyM 2..14` live in
`Paper30CensusTally` (namespace `NumericalSemigroup.Paper30.CensusData`);
we reuse them here rather than duplicating the reduction. -/

theorem totalTally13_eq_expected : totalTally13 = expectedTotal13 :=
  NumericalSemigroup.Paper30.CensusData.totalTally13_eq_expected

theorem census_wall_counts :
    totalTally13.failA = 2023 ∧ totalTally13.failB = 8 ∧
    totalTally13.failC = 332 ∧ totalTally13.failD = 129 := by
  rw [totalTally13_eq_expected]
  decide

theorem census_total_count : totalTally13.cnt = 2413 := by
  rw [totalTally13_eq_expected]
  decide

/-! ## Restricted `q = 2` Kunz scan

For `m >= 3` and `mask < 2^(m-2)`, `A(mask)` is the nonempty subset of
`{1,...,m-2}` encoded by the bits of `mask`.  The paper's restricted family
fixes `k_{m-1} = 2`; the counts are `h = |A|`, `s = |{a+b <= m-1 : a,b in A,
a+b not in A}|`, `e = m - s`, `n = h + 1`, `ell = h + 2`, `dq = 1 + h + s`.
-/

def q2A (m mask : Nat) : List Nat :=
  ((List.range (m - 2)).filter (fun i => decide (((mask >>> i) &&& 1) == 1))).map
    (fun i => i + 1)

def q2SumMask (m mask : Nat) : Nat :=
  let A := q2A m mask
  A.foldl (fun acc a =>
    A.foldl (fun acc2 b =>
      let s := a + b
      if s ≤ m - 1 ∧ s ∉ A then acc2 ||| (1 <<< s) else acc2) acc) 0

def q2S (m mask : Nat) : Nat :=
  let sm := q2SumMask m mask
  ((List.range m).filter (fun t => decide (((sm >>> t) &&& 1) == 1))).length

def q2H (m mask : Nat) : Nat := (q2A m mask).length
def q2E (m mask : Nat) : Nat := m - q2S m mask
def q2N (m mask : Nat) : Nat := q2H m mask + 1
def q2Ell (m mask : Nat) : Nat := q2H m mask + 2
def q2Dq (m mask : Nat) : Nat := 1 + q2H m mask + q2S m mask

def q2Pass (m mask : Nat) : Bool :=
  decide (2 * q2E m mask * q2Ell m mask ≥ q2N m mask * q2Dq m mask)

def q2Counted (m mask : Nat) : Bool := decide (0 < q2E m mask)

def q2Masks (m : Nat) : List Nat :=
  (List.range (2 ^ (m - 2) - 1)).map (fun i => i + 1)

def q2PassAll (m : Nat) : Bool :=
  (q2Masks m).all (fun mask => q2Pass m mask)

def q2FirstFail (m : Nat) : Nat :=
  ((q2Masks m).filter (fun mask => !(q2Pass m mask))).headD 0


theorem q2_passAll_3 : q2PassAll 3 = true := by decide

theorem q2_passAll_4 : q2PassAll 4 = true := by decide

theorem q2_passAll_5 : q2PassAll 5 = true := by decide

theorem q2_passAll_6 : q2PassAll 6 = true := by decide

theorem q2_passAll_7 : q2PassAll 7 = true := by decide

theorem q2_passAll_8 : q2PassAll 8 = true := by decide

theorem q2_passAll_9 : q2PassAll 9 = true := by decide

theorem q2_passAll_10 : q2PassAll 10 = true := by decide

theorem q2_passAll_11 : q2PassAll 11 = true := by decide

theorem q2_passAll_12 : q2PassAll 12 = true := by decide


theorem q2_passAll_le12 :
    q2PassAll 3 = true ∧ q2PassAll 4 = true ∧ q2PassAll 5 = true ∧
    q2PassAll 6 = true ∧ q2PassAll 7 = true ∧ q2PassAll 8 = true ∧
    q2PassAll 9 = true ∧ q2PassAll 10 = true ∧ q2PassAll 11 = true ∧
    q2PassAll 12 = true :=
  ⟨q2_passAll_3, q2_passAll_4, q2_passAll_5, q2_passAll_6, q2_passAll_7,
   q2_passAll_8, q2_passAll_9, q2_passAll_10, q2_passAll_11, q2_passAll_12⟩

theorem q2_mask_lengths_le12 :
    (List.range 10).map (fun i => (q2Masks (i + 3)).length) =
      [1, 3, 7, 15, 31, 63, 127, 255, 511, 1023] := by decide

theorem q2_rows_le12_count :
    ((List.range 10).map (fun i => (q2Masks (i + 3)).length)).sum = 2036 := by
  rw [q2_mask_lengths_le12]
  decide

theorem q2_m13_prefix_pass :
    ((q2Masks 13).take 52).all (fun mask => q2Pass 13 mask) = true := by decide

theorem q2_m13_53_fails : q2Pass 13 53 = false := by decide

theorem q2_m13_first_fail : q2FirstFail 13 = 53 := by decide

theorem q2_m13_prefix_counted :
    ((q2Masks 13).take 53).all (fun mask => q2Counted 13 mask) = true := by decide

theorem q2_m13_first53_length : ((q2Masks 13).take 53).length = 53 := by decide

theorem q2_restricted_scan :
    -- every one of the 2036 rows for m <= 12 passes
    q2PassAll 3 = true ∧ q2PassAll 4 = true ∧ q2PassAll 5 = true ∧
    q2PassAll 6 = true ∧ q2PassAll 7 = true ∧ q2PassAll 8 = true ∧
    q2PassAll 9 = true ∧ q2PassAll 10 = true ∧ q2PassAll 11 = true ∧
    q2PassAll 12 = true ∧
    -- the counts by m for m <= 12
    (List.range 10).map (fun i => (q2Masks (i + 3)).length) =
      [1, 3, 7, 15, 31, 63, 127, 255, 511, 1023] ∧
    -- m = 13: first 52 rows pass, row 53 fails and is the first failure
    ((q2Masks 13).take 52).all (fun mask => q2Pass 13 mask) = true ∧
    q2Pass 13 53 = false ∧ q2FirstFail 13 = 53 ∧
    ((q2Masks 13).take 53).all (fun mask => q2Counted 13 mask) = true ∧
    ((q2Masks 13).take 53).length = 53 ∧
    -- totals: 2036 + 53 = 2089 tested, 2036 + 52 = 2088 pass before witness
    2036 + 53 = 2089 ∧ 2036 + 52 = 2088 := by
  refine ⟨q2_passAll_3, q2_passAll_4, q2_passAll_5, q2_passAll_6, q2_passAll_7,
    q2_passAll_8, q2_passAll_9, q2_passAll_10, q2_passAll_11, q2_passAll_12,
    q2_mask_lengths_le12, q2_m13_prefix_pass, q2_m13_53_fails,
    q2_m13_first_fail, q2_m13_prefix_counted, q2_m13_first53_length,
    by decide, by decide⟩

theorem q2_restricted_scan_counts :
    2036 + 53 = 2089 ∧ 2036 + 52 = 2088 ∧
    q2FirstFail 13 = 53 ∧ q2Pass 13 53 = false :=
  ⟨by decide, by decide, q2_m13_first_fail, q2_m13_53_fails⟩

end NumericalSemigroup.Paper30Walls
