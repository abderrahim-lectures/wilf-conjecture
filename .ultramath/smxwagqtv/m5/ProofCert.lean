import Mathlib

/-- Exact deficit identity for a decomposable Apéry element `w_r = w_i + w_j`.
If `k_r = k_i + k_j + eps` (Kunz equality with carry `eps`), `b_x = q - δ_x`
and `d_x = b_x - k_x`, then `d_i + d_j - d_r = q + eps + δ_r - δ_i - δ_j`. -/
theorem deficit_identity (q δi δj δr ε ki kj kr di dj dr : ℤ)
    (hkr : kr = ki + kj + ε)
    (hdi : di = (q - δi) - ki)
    (hdj : dj = (q - δj) - kj)
    (hdr : dr = (q - δr) - kr) :
    di + dj - dr = q + ε + δr - δi - δj := by
  subst hdi; subst hdj; subst hdr; subst hkr; ring

/-- Order constraint I: if the sum does not wrap (`eps=0`) and at least one
summand lies above `r* = m-1-rho`, then the target residue also lies above `r*`. -/
theorem order_no_wrap (i j _m rstar r : ℤ) (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hr : r = i + j)
    (h : rstar < i ∨ rstar < j) : rstar < r := by
  omega

/-- Order constraint II: if the sum wraps (`eps=1`) and at most one summand
lies above `r*`, then the target residue lies at or below `r*`. -/
theorem order_wrap (i j m rstar r : ℤ) (hi : i ≤ m - 1) (hj : j ≤ m - 1)
    (hr : r = i + j - m)
    (h : i ≤ rstar ∨ j ≤ rstar) : r ≤ rstar := by
  omega

/-- Deficit bound I: `d_x = q-1` forces `δ_x = 0` when `k_x ≥ 1`. -/
theorem delta_zero_of_deficit_top (q δ k d : ℤ) (hk : 1 ≤ k)
    (hδ : δ = 0 ∨ δ = 1)
    (hd : d = (q - δ) - k) (h : d = q - 1) : δ = 0 := by
  omega

/-- Finite arithmetic check of the residual matching-certificate table
`(q, D, m, Bmatch)` produced by `verify_theorem.py` for `q = 22..25`.
For every listed case `Bmatch*(q+D) <= m*D`. -/
def residualTable : List (ℤ × ℤ × ℤ × ℤ) :=
  [ (43,20,0), (43,21,10) ].map (fun (D,m,B) => ((22:ℤ), D, m, B)) ++
  [ (42,20,10), (44,20,0), (44,21,10), (45,20,8), (45,21,11) ].map
      (fun (D,m,B) => ((23:ℤ), D, m, B)) ++
  [ (43,20,10), (44,20,11), (45,20,0), (45,21,10), (46,20,8),
    (46,21,11), (47,20,9), (47,21,12), (47,22,10) ].map
      (fun (D,m,B) => ((24:ℤ), D, m, B)) ++
  [ (44,20,10), (45,20,11), (46,20,12), (46,21,10), (47,20,8),
    (47,21,11), (48,20,9), (48,21,12), (48,22,10), (49,20,10),
    (49,21,13), (49,22,11), (49,23,0), (49,24,12) ].map
      (fun (D,m,B) => ((25:ℤ), D, m, B))

theorem residual_table_ok :
    residualTable.all (fun (q,D,m,B) => decide (B * (q + D) ≤ m * D)) = true := by
  native_decide

/-- The exact maximum `B3`-thresholds for `q = 4..25` from `verify_theorem.py`
are all `≤ 20` for `q ≤ 21`; for `q = 22..25` the table above supplies the
matching check for the finitely many residual `(q,D,m)` with `m < threshold`. -/
def maxThresholdTable : List (ℤ × ℤ) :=
  [(4,15),(5,17),(6,14),(7,16),(8,11),(9,16),(10,13),(11,16),(12,11),
   (13,16),(14,13),(15,16),(16,16),(17,16),(18,17),(19,19),(20,19),(21,20),
   (22,22),(23,22),(24,23),(25,25)]

theorem max_thresholds_le_25 :
    maxThresholdTable.all (fun (_q,t) => decide (t ≤ 25)) = true := by
  native_decide

#print axioms deficit_identity
#print axioms order_no_wrap
#print axioms order_wrap
#print axioms delta_zero_of_deficit_top
#print axioms residual_table_ok
#print axioms max_thresholds_le_25
