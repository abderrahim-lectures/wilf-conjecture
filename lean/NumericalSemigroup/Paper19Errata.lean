import NumericalSemigroup.Paper16GraphLabels

/-!
# Paper 19 v7: statement-audit counterexamples and corrected declarations

This draft is independent of the shared `lean/` tree.  It records literal
statement errors in `papers/wilf-graph-type.tex` and gives kernel-checked
certificates for the numerical witnesses.  No finite certificate is an axiom.
-/

namespace Paper19Audit

open NumericalSemigroup

/-! ## `thm:graphid`: the printed right-hand side contains zero -/

theorem zero_not_mem_eliahouVertices (S : NS) : 0 ∉ S.eliahouVertices := by
  simp [NumericalSemigroup.NS.eliahouVertices]

theorem zero_mem_printed_graphid_rhs (S : NS) : 0 ∈ S.apery \ S.maximalQ := by
  classical
  have h0ap : 0 ∈ S.apery := (S.mem_apery).2 S.isApery_zero
  have h0max : 0 ∉ S.maximalQ := by
    intro h
    have hQ : 0 ∈ S.Q := (Finset.mem_filter.mp h).1
    exact ((NumericalSemigroup.NS.mem_Q).1 hQ).2 rfl
  exact Finset.mem_sdiff.mpr ⟨h0ap, h0max⟩

/-- The literal set equality printed in `thm:graphid` is false for every `S`.
The corrected statement is `graphid_corrected` below. -/
theorem graphid_printed_set_equality_false (S : NS) :
    ¬ (S.eliahouVertices = S.apery \ S.maximalQ) := by
  intro h
  apply zero_not_mem_eliahouVertices S
  rw [h]
  exact zero_mem_printed_graphid_rhs S

/-- Corrected `thm:graphid`, reused from the existing Paper 16 API.
Here `nonMaximalQ` is contained in `Q = Ap(S,m) \ {0}`, so zero is excluded. -/
theorem graphid_corrected (S : NS) :
    S.eliahouVertices = S.nonMaximalQ ∧
      S.eliahouVertices.card = S.mult - 1 - NumericalSemigroup.Paper16.type S :=
  NumericalSemigroup.Paper16.thm_vertices S

/-! ## `thm:sumset1` and `thm:sumset2A`: `D` is unbounded -/

/-- The pointwise sumset `L+L` as a set. -/
def auditLsum (S : NS) : Set ℕ :=
  {z | ∃ a ∈ S.L, ∃ b ∈ S.L, a + b = z}

/-- The bounded window printed on the left of `thm:sumset1`. -/
def auditWindow (S : NS) : Set ℕ :=
  {z | z ∈ auditLsum S ∧ S.conductor ≤ z ∧ z < S.conductor + S.mult}

/-- The entire infinite set `D = S^* + S^*` printed on the right. -/
def positiveD (S : NS) : Set ℕ :=
  {z | ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ 0 < a ∧ 0 < b ∧ z = a + b}

/-- The printed equality between the bounded window and all of `D` is false.
The corrected right-hand side is `positiveD S` intersected with the same window. -/
theorem sumset_window_ne_unbounded_D (S : NS) : auditWindow S ≠ positiveD S := by
  intro h
  let z := 2 * (S.conductor + S.mult)
  have hm : S.conductor + S.mult ∈ S :=
    S.mem_of_conductor_le (Nat.le_add_right S.conductor S.mult)
  have hmpos : 0 < S.conductor + S.mult :=
    Nat.add_pos_left S.conductor_pos S.mult
  have hzD : z ∈ positiveD S := by
    refine ⟨S.conductor + S.mult, S.conductor + S.mult, hm, hm, hmpos, hmpos, ?_⟩
    dsimp [z]
    ring
  have hzW : z ∈ auditWindow S := by
    rw [h]
    exact hzD
  change z ∈ auditLsum S ∧ S.conductor ≤ z ∧ z < S.conductor + S.mult at hzW
  dsimp [z] at hzW
  omega

/-- The positive-left sumset `2A`, where `A=L\{0}`. -/
def auditAsum (S : NS) : Set ℕ :=
  {z | ∃ a ∈ S.L.erase 0, ∃ b ∈ S.L.erase 0, a + b = z}

/-- The bounded window printed on the left of `thm:sumset2A`. -/
def auditAWindow (S : NS) : Set ℕ :=
  {z | z ∈ auditAsum S ∧ S.conductor ≤ z ∧ z < S.conductor + S.mult}

/-- The separate `2A` form of the same literal error: the bounded window is
not the entire infinite `D`. -/
theorem sumset_A_window_ne_unbounded_D (S : NS) : auditAWindow S ≠ positiveD S := by
  intro h
  let z := 2 * (S.conductor + S.mult)
  have hm : S.conductor + S.mult ∈ S :=
    S.mem_of_conductor_le (Nat.le_add_right S.conductor S.mult)
  have hmpos : 0 < S.conductor + S.mult :=
    Nat.add_pos_left S.conductor_pos S.mult
  have hzD : z ∈ positiveD S := by
    refine ⟨S.conductor + S.mult, S.conductor + S.mult, hm, hm, hmpos, hmpos, ?_⟩
    dsimp [z]
    ring
  have hzW : z ∈ auditAWindow S := by
    rw [h]
    exact hzD
  change z ∈ auditAsum S ∧ S.conductor ≤ z ∧ z < S.conductor + S.mult at hzW
  dsimp [z] at hzW
  omega

/-! ## Exact Boolean certificates for finite counterexamples -/

/-- Kunz closure for a residue-indexed Apéry table.  Finite addition in `Fin m`
is addition modulo `m`. -/
def KunzClosed {m : ℕ} (w : Fin m → ℕ) : Prop :=
  (∀ r, w r % m = r.1) ∧ ∀ i j, w (i + j) ≤ w i + w j

/-- The depth-four Apéry table used to expose the dropped binomial term in
`cor:pairboundcell`. -/
def pairW : Fin 10 → ℕ := ![0, 21, 22, 23, 24, 25, 26, 27, 28, 49]

def pairMemB (x : ℕ) : Bool :=
  decide (x ≥ pairW ⟨x % 10, by omega⟩)

def pairDecomposableB (x : ℕ) : Bool :=
  (List.range (x + 1)).any fun y =>
    (List.range (x + 1)).any fun z =>
      pairMemB y && pairMemB z && decide (0 < y) && decide (0 < z) && decide (y + z = x)

def pairL : List ℕ := (List.range 40).filter pairMemB

def pairPrimitives : List ℕ :=
  (List.range 50).filter fun x =>
    pairMemB x && decide (0 < x) && !(pairDecomposableB x)

def pairDecomposableApery : List ℕ :=
  (List.ofFn pairW).filter pairDecomposableB

/-- Deficits `d_r = b_r-k_r` at `q=4`, `ρ=0`, `r^*=9`. -/
def pairDeficits : List ℕ :=
  List.ofFn fun r : Fin 9 =>
    let rr := r.1 + 1
    let k := (pairW ⟨rr, by omega⟩ - rr) / 10
    4 - k

/-- Maximum of `a₃b₃` over `a₃≤a`, `b₃≤b`, `a₃+b₃≤ρ`. -/
def maxProduct (a b rho : ℕ) : ℕ :=
  (List.range (a + 1)).foldl (fun best a₃ =>
    (List.range (b + 1)).foldl (fun best b₃ =>
      if a₃ + b₃ ≤ rho then max best (a₃ * b₃) else best) best) 0

def pairA : ℕ := 8
def pairB : ℕ := 0
def pairRho : ℕ := 0
def pairU : ℕ := maxProduct pairA pairB pairRho
def pairThreshold : ℕ := (16 * 10 + pairRho) / 20 + 1
def pairBinom : ℕ := pairA * (pairA + 1) / 2
def pairS : ℕ := pairDecomposableApery.length

/-- Exact certificate for the realized cell `q=4`, `|L|=20`, `m=10`,
`λ=(2^8)`, `ρ=0`.  It proves `U=0 < 9=threshold` but `s=1`, so the
printed proof's inference `s≤U` is false.  The corrected sufficient
condition would require `binom+U<threshold`; here `36+0<9` is false. -/
def pairboundCellProofErrorCertificate : Prop :=
  KunzClosed pairW ∧
  pairW 0 = 0 ∧
  pairL.length = 20 ∧
  pairPrimitives.length = 9 ∧
  pairDecomposableApery.length = 1 ∧
  pairDeficits = [2, 2, 2, 2, 2, 2, 2, 2, 0] ∧
  pairA = pairDeficits.count 2 ∧
  pairB = pairDeficits.count 1 ∧
  pairU = 0 ∧
  pairThreshold = 9 ∧
  pairBinom = 36 ∧
  pairS = 1 ∧
  pairU < pairThreshold ∧
  ¬ (pairS ≤ pairU) ∧
  ¬ (pairBinom + pairU < pairThreshold) ∧
  pairPrimitives.length * pairL.length - 40 = 140

theorem pairboundCellProofErrorCertificate_proved : pairboundCellProofErrorCertificate := by
  unfold pairboundCellProofErrorCertificate KunzClosed
  decide

/-! ### `cor:q2sumsetgcd`: missing arithmetic-progression condition -/

def q2L : List ℕ := [0, 5, 6, 8]
def q2B : List ℕ := [0, 1, 3]

def q2MemB (x : ℕ) : Bool :=
  decide (x ∈ q2L) || decide (10 ≤ x)

def listSumset (A B : List ℕ) : List ℕ :=
  (A.flatMap fun a => B.map fun b => a + b).dedup

def q2Sumset : List ℕ := listSumset q2L q2L
def q2Bsumset : List ℕ := listSumset q2B q2B

def q2Closed : Prop :=
  ∀ a ∈ q2L, ∀ b ∈ q2L, q2MemB (a + b) = true

/-- Exact counterexample to the printed iff in `cor:q2sumsetgcd`.
Here `m=5`, `u=5`, `c=10`, `q=2`, `B={0,1,3}` and `a=3`.
The printed right-hand side holds with `d=1`, but `|L+L|=10≠9=3|L|-3`.
The corrected statement must also require `B={0,d,...,(a-1)d}`. -/
def q2sumsetgcdPrintedCounterexampleCertificate : Prop :=
  q2Closed ∧
  (List.range 10).filter q2MemB = q2L ∧
  ¬ q2MemB 9 = true ∧
  q2L.length = 4 ∧
  q2B.length = 3 ∧
  q2Sumset.length = 10 ∧
  q2Bsumset.length = 6 ∧
  3 * q2L.length - 3 = 9 ∧
  ¬ (q2Sumset.length = 3 * q2L.length - 3) ∧
  Nat.gcd 5 (Nat.gcd 5 (Nat.gcd 6 8)) = 1 ∧
  Nat.gcd 5 1 = 1 ∧
  (q2B.length - 1) * 1 ≤ 5 - 2

theorem q2sumsetgcdPrintedCounterexampleCertificate_proved :
    q2sumsetgcdPrintedCounterexampleCertificate := by
  unfold q2sumsetgcdPrintedCounterexampleCertificate q2Closed
  decide

/-! ### `thm:graphcensus`: per-genus sum versus cumulative distinct classes -/

def gammaValues : List ℕ :=
  [1, 1, 2, 3, 4, 6, 11, 15, 27, 41, 66, 115, 190, 322, 569, 1014, 1761,
    3107, 5475, 9621, 16954, 29797, 52451, 91744, 160597, 279537,
    485142, 840658, 1452055]

theorem gammaValues_sum_corrected : gammaValues.sum = 3431286 := by
  norm_num [gammaValues]

theorem gammaValues_sum_ne_cumulative_total : gammaValues.sum ≠ 1868914 := by
  norm_num [gammaValues]

#print axioms Paper19Audit.zero_not_mem_eliahouVertices
#print axioms Paper19Audit.zero_mem_printed_graphid_rhs
#print axioms Paper19Audit.graphid_printed_set_equality_false
#print axioms Paper19Audit.graphid_corrected
#print axioms Paper19Audit.sumset_window_ne_unbounded_D
#print axioms Paper19Audit.sumset_A_window_ne_unbounded_D
#print axioms Paper19Audit.pairboundCellProofErrorCertificate_proved
#print axioms Paper19Audit.q2sumsetgcdPrintedCounterexampleCertificate_proved
#print axioms Paper19Audit.gammaValues_sum_corrected
#print axioms Paper19Audit.gammaValues_sum_ne_cumulative_total

end Paper19Audit
