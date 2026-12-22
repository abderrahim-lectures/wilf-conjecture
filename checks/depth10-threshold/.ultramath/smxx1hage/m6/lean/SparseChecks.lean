import Support12Certs

/-!
# Kernel-checked finite lemmas for the sparse/completion arguments

* `lemma_1_1_check`: the bit admissibility predicate of the deficit
  relaxation is equivalent to the simplified inequality (1.3) of
  `results/completion-pq-gapj.md` for all `q = 2..30`.
* `R1_forced_pairs` / `R1_cross_residue`: the finite compatibility check
  excluding the exceptional partition `R1` in Theorem 2.4.
* `F1_floor` / `F2_floor`: the exact floor bounds for the infinite
  failure families `F1`, `F2` for every `q ≥ 26`.
* `B7_values` and the `B_q` margins of the support-{1,2} witnesses.
-/

namespace Support12Cert

open NumericalSemigroup

/-- Possible bits (`δ_x` with `δ_{q-1}=0` forced). -/
def bitsOf (v q : ℕ) : List ℕ :=
  if v = q - 1 then [0] else [0, 1]

/-- The independent bit admissibility predicate of Lemma 1.1. -/
def bitPred (a b c q : ℕ) (sp : Bool) : Bool :=
  let eta : ℤ := (a : ℤ) + (b : ℤ) - (c : ℤ) - (q : ℤ)
  if eta ≠ -1 ∧ eta ≠ 0 ∧ eta ≠ 1 then false
  else
    (bitsOf a q).any (fun da =>
      let dbs : List ℕ :=
        if sp then (if da ∈ bitsOf b q then [da] else []) else bitsOf b q
      dbs.any (fun db =>
        (bitsOf c q).any (fun dc =>
          ([0, 1] : List ℕ).any (fun eps =>
            decide (eta = (eps : ℤ) + (dc : ℤ) - (da : ℤ) - (db : ℤ)) &&
            (if eps = 0 then decide (da + db ≥ 1 → dc = 1)
             else decide ((da = 1 ∧ db = 1) ∨ dc = 0))))))

/-- The simplified predicate (1.3): `c ∈ {s0-1,s0,s0+1}`, with
`s0 = a+b-q`, and `a,b ≤ q-2` when `c = s0+1`. -/
def simplPred (a b c q : ℕ) : Bool :=
  let s0 : ℤ := (a : ℤ) + (b : ℤ) - (q : ℤ)
  decide (((c : ℤ) = s0 - 1 ∨ (c : ℤ) = s0 ∨ (c : ℤ) = s0 + 1) ∧
    ¬ ((c : ℤ) = s0 + 1 ∧ (a > q - 2 ∨ b > q - 2)))

/-- **Lemma 1.1** (exhaustive verification, `q = 2..30`). -/
theorem lemma_1_1_check :
    ∀ q ∈ Finset.Icc 2 30, ∀ a ∈ Finset.range q, ∀ b ∈ Finset.range q,
      a ≤ b → ∀ c ∈ Finset.range q,
        (bitPred a b c q false = simplPred a b c q) ∧
        (a = b → bitPred a b c q true = simplPred a b c q) := by
  native_decide

/-- **R1 forced pairs** (exclusion of the exceptional row `R1` at `m=20`). -/
theorem R1_forced_pairs :
    ∀ x ∈ Finset.Icc 1 19, ∀ y ∈ Finset.Icc 1 19, x ≠ y →
      ((2 * x % 20 = 0 ∨ 2 * x % 20 = y) ∧
       (2 * y % 20 = 0 ∨ 2 * y % 20 = x)) →
      (x = 5 ∧ y = 10) ∨ (x = 10 ∧ y = 5) ∨
      (x = 10 ∧ y = 15) ∨ (x = 15 ∧ y = 10) := by
  native_decide

/-- For each forced pair, `r = x + y (mod 20)` is a new residue, so the
Kunz inequality gives deficit `≥ 7 > 2`, contradicting the profile of R1. -/
theorem R1_cross_residue :
    ∀ x ∈ Finset.Icc 1 19, ∀ y ∈ Finset.Icc 1 19, x ≠ y →
      ((2 * x % 20 = 0 ∨ 2 * x % 20 = y) ∧
       (2 * y % 20 = 0 ∨ 2 * y % 20 = x)) →
      (x + y) % 20 ≠ 0 ∧ (x + y) % 20 ≠ x ∧ (x + y) % 20 ≠ y := by
  native_decide

/-- **F1 floor bound**: for `q ≥ 26`, `20(q+22)/(2q+22) < 13`. -/
theorem F1_floor (q : ℕ) (hq : 26 ≤ q) :
    20 * (q + 22) < 13 * (2 * q + 22) := by
  omega

/-- **F2 floor bound**: for `q ≥ 26`, `21(q+25)/(2q+25) < 14`. -/
theorem F2_floor (q : ℕ) (hq : 26 ≤ q) :
    21 * (q + 25) < 14 * (2 * q + 25) := by
  omega

/-- Exact `B_q(n)` as in `results/corrected-q1112.md`. -/
def Bterm (q n k : ℕ) : ℤ :=
  ((q - k : ℕ) : ℤ) * ((n : ℤ) * (n : ℤ) - (Nat.choose (n + k - 1) k : ℤ))

def Bq (q n : ℕ) : ℤ :=
  (List.range' 1 q).foldl (fun acc k => min acc (Bterm q n k)) (Bterm q n 1)

theorem B7_values :
    Bq 7 1 = 0 ∧ Bq 7 2 = -4 ∧ Bq 7 3 = -24 ∧ Bq 7 4 = -80 ∧
    Bq 7 5 = -202 ∧ Bq 7 6 = -432 ∧ Bq 7 7 = -875 ∧
    Bq 7 8 = -1652 := by
  native_decide

/-- The minimal support-{1,2} witness satisfies `W0 ≥ B_7(3)` with margin
23, and the q=7 family members `b=2..5` satisfy `W0 ≥ B_7(b+1)`. -/
theorem support12_witness_B7_margins :
    (certNS d_min14 d_min14_check).W0 = -1 ∧ Bq 7 3 = -24 ∧
    (certNS d_family_b2 d_family_b2_check).W0 = -1 ∧ Bq 7 3 = -24 ∧
    (certNS d_family_b3 d_family_b3_check).W0 = -4 ∧ Bq 7 4 = -80 ∧
    (certNS d_family_b4 d_family_b4_check).W0 = -10 ∧ Bq 7 5 = -202 ∧
    (certNS d_family_b5 d_family_b5_check).W0 = -20 ∧ Bq 7 6 = -432 := by
  rcases d_min14_invariants with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩
  rcases d_family_b2_invariants with ⟨k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,k11,k12,k13,k14,k15⟩
  rcases d_family_b3_invariants with ⟨l1,l2,l3,l4,l5,l6,l7,l8,l9,l10,l11,l12,l13,l14,l15⟩
  rcases d_family_b4_invariants with ⟨m1,m2,m3,m4,m5,m6,m7,m8,m9,m10,m11,m12,m13,m14,m15⟩
  rcases d_family_b5_invariants with ⟨n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15⟩
  rcases B7_values with ⟨b1,b2,b3,b4,b5,b6,b7,b8⟩
  exact ⟨h14, b3, k14, b3, l14, b4, m14, b5, n14, b6⟩

/-- The infinite F1/F2 failure families: the rational upper bounds are
strictly below 13 (resp. 14) for every `q ≥ 26`. -/
theorem F1_F2_failure_families (q : ℕ) (hq : 26 ≤ q) :
    (20 : ℚ) * (q + 22) / (2 * q + 22) < 13 ∧
    (21 : ℚ) * (q + 25) / (2 * q + 25) < 14 := by
  constructor
  · rw [div_lt_iff₀ (by positivity)]
    exact_mod_cast F1_floor q hq
  · rw [div_lt_iff₀ (by positivity)]
    exact_mod_cast F2_floor q hq

/-! ### Exceptional rows (2.7): exact `P_pos`, `P_any` and margins -/

/-- Simplified admissibility `adm q a b c`: `c` is admissible to the source
pair `(a,b)` (with `c` allowed to be `0` or a part). -/
def adm (q a b c : ℕ) : Bool :=
  let s0 : ℤ := (a : ℤ) + (b : ℤ) - (q : ℤ)
  decide (((c : ℤ) = s0 - 1 ∨ (c : ℤ) = s0 ∨ (c : ℤ) = s0 + 1) ∧
    ¬ ((c : ℤ) = s0 + 1 ∧ (a > q - 2 ∨ b > q - 2)))

/-- Number of source-pair occurrences `(i,j)` with `i ≤ j` whose values are
admissible to a positive part (resp. to a positive part or `0`). -/
def pairCounts (q : ℕ) (lam : List ℕ) : ℕ × ℕ :=
  let n := lam.length
  let pairs : List (ℕ × ℕ) := (List.range n).flatMap (fun i =>
    ((List.range n).filter (fun j => decide (i ≤ j))).map (fun j => (i, j)))
  let pos (ij : ℕ × ℕ) : Bool :=
    lam.any (fun c => decide (1 ≤ c) && adm q (lam.getD ij.1 0) (lam.getD ij.2 0) c)
  let zero (ij : ℕ × ℕ) : Bool := adm q (lam.getD ij.1 0) (lam.getD ij.2 0) 0
  (pairs.countP pos, pairs.countP (fun ij => pos ij || zero ij))

/-- Exact `B_3` margins `m*Δ - B_3*(q+Δ)` and pair counts of the four
exceptional rows (2.7) of `results/completion-pq-gapj.md`. -/
theorem exceptional_rows :
    pairCounts 12 [11, 10, 2, 2, 1, 1, 1, 1, 1] = (5, 15) ∧
    20 * 30 - min 15 (5 + 20 - 1 - 9) * (12 + 30) = -30 ∧
    pairCounts 13 [6, 6, 6, 6, 6] = (0, 15) ∧
    20 * 30 - min 15 (0 + 20 - 1 - 5) * (13 + 30) = -2 ∧
    21 * 30 - min 15 (0 + 21 - 1 - 5) * (13 + 30) = -15 ∧
    pairCounts 13 [7, 6, 6, 6, 6] = (0, 15) ∧
    21 * 31 - min 15 (0 + 21 - 1 - 5) * (13 + 31) = -9 := by
  native_decide

end Support12Cert
