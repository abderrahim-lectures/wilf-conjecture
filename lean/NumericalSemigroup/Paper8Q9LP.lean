import NumericalSemigroup.Paper6Q8Cells
import NumericalSemigroup.Paper6Corrected

/-!
# Paper 8: the exact depth-nine finite LP bridge

This file fixes in Lean the finite relaxation of Section `sec:depth9` of
`papers/wilf-corrected-general-profiles.tex` (v2), using exactly the model
reconstructed by `research/closest-key-lemmas/audit_q9.py`.

* `p : Fin 7 → ℕ` is `(p₁,…,p₇)`, with `p₈ = 0`;
* `τ : Fin 7 → Fin 10` records multiplicities `n_u(τ) ∈ {0,…,9}`;
* the 44 cells are generated from the 23 reduced Farey breakpoints of order
  eight in `[0,1]`, reusing the exact natural-number cell API of `Q8LP`;
* `Q9Feasible` consists of support, type-capacity, degree-cap and condensed
  Macaulay-band constraints;
* `Lin` is the lower bound on `W₀ - Φ₉`, and `LinB` is the corresponding
  lower bound on `W₀ - B₉` used by the exact certificate checker;
* `Q9LPCertificate` is the strict `> -1` finite bridge, while
  `Q9MarginCertificate` records the stronger certified margins `μ(n)`.

No certificate is asserted as an axiom: both are explicit propositions to be
supplied as hypotheses by the assembly layer. Cell coverage is proved here.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup

namespace Paper8Q9

noncomputable section

/-! ## Profiles and multiset types -/

/-- A multiplicity type: `τ u` is the multiplicity of level `u+1`. -/
abbrev Tau := Fin 7 → Fin 10

/-- Size `r(τ) = ∑_u n_u(τ)` of a multiset type. -/
def tauR (τ : Tau) : ℕ := ∑ u : Fin 7, (τ u : ℕ)

/-- Level sum `S_τ = ∑_u (u+1)n_u(τ)`. -/
def tauS (τ : Tau) : ℕ := ∑ u : Fin 7, (u.1 + 1) * (τ u : ℕ)

/-- Number of level-one summands in `τ`. -/
def tauN1 (τ : Tau) : ℕ := (τ 0 : ℕ)

/-- Total `n = p₁ + ⋯ + p₇`. -/
def profileSum (p : Fin 7 → ℕ) : ℕ := ∑ u : Fin 7, p u

/-- The profiles occurring in the depth-nine certificates. -/
def IsQ9Profile (p : Fin 7 → ℕ) : Prop :=
  1 ≤ p 0 ∧ 3 ≤ profileSum p ∧ profileSum p ≤ 8

/-- `b₁ = p₁-1` and `b_u = p_u` for `u ≥ 2`. -/
def bCount (p : Fin 7 → ℕ) (u : Fin 7) : ℕ :=
  if u.1 = 0 then p 0 - 1 else p u

/-- A size `2,…,9` multiset type supported on levels with `b_u > 0`. -/
def IsQ9Type (p : Fin 7 → ℕ) (τ : Tau) : Prop :=
  2 ≤ tauR τ ∧ tauR τ ≤ 9 ∧
    ∀ u : Fin 7, (τ u : ℕ) ≠ 0 → 0 < bCount p u

/-- Type capacity `c_τ = ∏_u binom(b_u+n_u(τ)-1,n_u(τ))`. -/
def cap (p : Fin 7 → ℕ) (τ : Tau) : ℕ :=
  ∏ u : Fin 7,
    if (τ u : ℕ) = 0 then 1
    else Nat.choose (bCount p u + (τ u : ℕ) - 1) (τ u : ℕ)

/-! ## The 44 Farey cells -/

/-- Exact natural-encoded cells; only endpoints, openness and rounding bonus
are used in the depth-nine model. -/
abbrev Cell := Q8LP.Cell

/-- The 23 reduced Farey breakpoints of order eight in `[0,1]`. -/
def breakpointsN : List (Nat × Nat) :=
  [(0,1),(1,8),(1,7),(1,6),(1,5),(1,4),(2,7),(1,3),(3,8),(2,5),
   (3,7),(1,2),(4,7),(3,5),(5,8),(2,3),(5,7),(3,4),(4,5),(5,6),
   (6,7),(7,8),(1,1)]

/-- Point cells followed by open cells between consecutive breakpoints.
The constructor gives `ε=0` on points, `ε=1` on `(0,1/8)`, and
`ε=1/den(λ)` on every other open cell. -/
def cells44 : List Cell := Q8LP.cellsFromN breakpointsN

/-- Exact containment: equality to `λ` on a point cell and `λ<α<μ` on an
open cell. -/
def CellContains (c : Cell) (α : ℚ) : Prop := Q8LP.CellContains c α

/-- Kernel check of strict adjacent ordering by cross multiplication. -/
theorem breakpoints_sorted : Q8LP.sortedPairs breakpointsN = true := by
  decide

/-- The first and last breakpoints are zero and one. -/
theorem breakpoints_head_last :
    breakpointsN.head? = some (0,1) ∧ breakpointsN.getLast? = some (1,1) := by
  decide

/-- There are 44 cells in total. -/
theorem cells44_length : cells44.length = 44 := by
  decide

/-- There are exactly 22 open interval cells. -/
theorem cells44_open_count : cells44.countP (fun c => c.isOpen) = 22 := by
  decide

/-- There are exactly 22 closed point cells. -/
theorem cells44_point_count : cells44.countP (fun c => !c.isOpen) = 22 := by
  decide

/-- **Cell coverage.** Every rational `α ∈ [0,1)` lies in one of the 44 cells. -/
theorem exists_cell_cells44 {α : ℚ} (h0 : 0 ≤ α) (h1 : α < 1) :
    ∃ c ∈ cells44, CellContains c α := by
  have hsort : Q8LP.sortedPairs breakpointsN = true := breakpoints_sorted
  have hpos : ∀ p ∈ breakpointsN, 0 < p.2 := by
    intro p hp
    have hall : breakpointsN.all (fun z => decide (0 < z.2)) = true := by decide
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)
  have hle : Q8LP.pairRat (0,1) ≤ α := by
    have hz : Q8LP.pairRat (0,1) = 0 := by unfold Q8LP.pairRat; norm_num
    linarith
  have hres := Q8LP.exists_cell_from_list (0,1) breakpointsN.tail
    (by simpa [breakpointsN] using hsort)
    (by
      intro p hp
      apply hpos p
      simpa [breakpointsN] using hp)
    (by simp [breakpointsN])
    α hle h1
  simpa [cells44, CellContains, Q8LP.cellsFromN, breakpointsN] using hres

/-- Semigroup-ratio form of cell coverage. -/
theorem exists_cell_cells44_div (rho m : ℕ) (hm : 0 < m) (hrho : rho < m) :
    ∃ c ∈ cells44, CellContains c ((rho : ℚ) / (m : ℚ)) := by
  apply exists_cell_cells44
  · positivity
  · rw [div_lt_one (by exact_mod_cast hm)]
    exact_mod_cast hrho

/-! ## Type level windows -/

/-- The integer `c₁ = n₁(τ)+1-r`. -/
def c1 (τ : Tau) : ℤ := (tauN1 τ : ℤ) + 1 - (tauR τ : ℤ)

/-- Endpoint used in `t_min`: `λ` if `c₁ ≥ 0`, otherwise `μ`. -/
def leftEnd (c : Cell) (τ : Tau) : ℚ :=
  if 0 ≤ c1 τ then c.lam else c.upper

/-- Lower level window `t_min(τ)`. -/
def tmin (c : Cell) (τ : Tau) : ℤ :=
  (tauS τ : ℤ) + ⌊(c1 τ : ℚ) * leftEnd c τ⌋

/-- Upper level window `t_max(τ)`. -/
def tmax (c : Cell) (τ : Tau) : ℤ :=
  (tauS τ : ℤ) + ⌈(tauR τ : ℚ) - ((tauR τ : ℚ) - 1) * c.lam⌉ - 1

/-- The allowed levels `max(r,t_min,2) ≤ j ≤ min(9,t_max)`. -/
def levelOK (c : Cell) (τ : Tau) (j : ℕ) : Prop :=
  2 ≤ j ∧ j ≤ 9 ∧ (tauR τ : ℤ) ≤ (j : ℤ) ∧
    tmin c τ ≤ (j : ℤ) ∧ (j : ℤ) ≤ tmax c τ

/-! ## Bands and the linear objective -/

/-- `β_{j,r}(x) = ∑_{τ : |τ|=r} x_{τ,j}` on allowed type-level pairs. -/
def beta (p : Fin 7 → ℕ) (c : Cell) (x : Tau → ℕ → ℕ) (j r : ℕ) : ℕ := by
  classical
  exact ∑ τ : Tau,
    if IsQ9Type p τ ∧ tauR τ = r ∧ levelOK c τ j then x τ j else 0

/-- Degree-one band `h₁^(w) = ∑_{u+1≤w} p_u - 1`.
Since only levels `1,…,7` occur, this is also the paper's cutoff at `8`. -/
def h1 (p : Fin 7 → ℕ) (w : ℕ) : ℕ :=
  (∑ u : Fin 7, if u.1 + 1 ≤ w then p u else 0) - 1

/-- Band number `h_r^(w)` for `r ≥ 2`, with the degree-one case included. -/
def hbar (p : Fin 7 → ℕ) (c : Cell) (x : Tau → ℕ → ℕ) (r w : ℕ) : ℕ :=
  if r = 1 then h1 p w
  else ∑ j ∈ Finset.Icc r (min 9 (r + w - 1)), beta p c x j r

/-- Profile weight `L_p = ∑_{u=0}^6 u·p_{u+1}`. -/
def Lp (p : Fin 7 → ℕ) : ℕ := ∑ u : Fin 7, u.1 * p u

/-- The existing integer `Φ₉(n)`. -/
abbrev Phi9 (n : ℕ) : ℤ := NumericalSemigroup.FinalConditional.Phi 9 n

/-- The existing integer corrected bound `B₉(n)`. -/
abbrev B9 (n : ℕ) : ℤ := NumericalSemigroup.Paper6Corrected.Bq 9 n

/-- `K₉(n) = n(n-1)·8 + binom(n+7,8) - n²`. -/
abbrev K9 (n : ℕ) : ℤ := NumericalSemigroup.Paper6Corrected.Kq 9 n

/-- Closed form of the recalled `Φ₉`, exactly as used by the checker. -/
lemma Phi9_closed_form (n : ℕ) :
    Phi9 n = (n : ℤ) ^ 2 - (Nat.choose (n + 7) 8 : ℤ) := by
  simpa using NumericalSemigroup.GeneralProfileBands.Phi_closed_form 9 n (by norm_num)

/-- Explicit form of `K₉`, definitionally equal to the general `Kq`. -/
lemma K9_closed_form (n : ℕ) :
    K9 n = (n : ℤ) * ((n : ℤ) - 1) * 8 +
      (Nat.choose (n + 7) 8 : ℤ) - (n : ℤ) ^ 2 := by
  rfl

/-- `B₉` is the finite minimum used in `audit_q9.py`. -/
lemma B9_eq_inf (n : ℕ) :
    B9 n = (Finset.Icc 1 9).inf'
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by norm_num⟩⟩
      (fun k => NumericalSemigroup.Paper6Corrected.bTerm 9 n k) := by
  exact NumericalSemigroup.Paper6Corrected.Bq_eq_inf (by norm_num)

/-- The paper's linear lower bound on `W₀(S)-Φ₉(n)`. -/
def Lin (p : Fin 7 → ℕ) (c : Cell) (x : Tau → ℕ → ℕ) : ℚ :=
  (K9 (profileSum p) : ℚ) - (profileSum p : ℚ) * (Lp p : ℚ) +
    c.lam * (profileSum p : ℚ) + c.extra +
    ∑ τ : Tau, ∑ j ∈ Finset.range 10,
      ((profileSum p : ℚ) * (9 - (j : ℚ)) - 9 + c.lam) * (x τ j : ℚ)

/-- Shifted objective: the exact lower bound on `W₀(S)-B₉(n)` checked by
`audit_q9.py` (`lb_Phi + Phi_9(n) - B_9(n)`). -/
def LinB (p : Fin 7 → ℕ) (c : Cell) (x : Tau → ℕ → ℕ) : ℚ :=
  Lin p c x + (Phi9 (profileSum p) : ℚ) - (B9 (profileSum p) : ℚ)

/-! ## Feasibility and certificate predicates -/

/-- Integer feasibility in the exact depth-nine type/level/band relaxation. -/
def Q9Feasible (p : Fin 7 → ℕ) (c : Cell) (x : Tau → ℕ → ℕ) : Prop :=
  IsQ9Profile p ∧
  -- no variable occurs outside its type's allowed level window
  (∀ τ j, ¬ (IsQ9Type p τ ∧ levelOK c τ j) → x τ j = 0) ∧
  -- type capacities
  (∀ τ, IsQ9Type p τ →
    (∑ j ∈ Finset.range 10, x τ j) ≤ cap p τ) ∧
  -- degree caps
  (∀ r ∈ Finset.Icc 2 9,
    (∑ j ∈ Finset.range 10, beta p c x j r) ≤
      Nat.choose (profileSum p + r - 2) r) ∧
  -- condensed Macaulay bands
  (∀ r ∈ Finset.Icc 2 9, ∀ w ∈ Finset.Icc 1 9,
    r * hbar p c x r w ≤
      (h1 p w + r - 1) * hbar p c x (r - 1) w)

/-- **Finite LP certificate.** For every certified profile and Farey cell,
every integer feasible point has strict lower bound `> -1` on `W₀-B₉`.
This is precisely the finite proposition checked by exact rational weak
duality in `audit_q9.py`; it is a definition, not an axiom. -/
def Q9LPCertificate : Prop :=
  ∀ p : Fin 7 → ℕ, IsQ9Profile p →
    ∀ c : Cell, c ∈ cells44 →
      ∀ x : Tau → ℕ → ℕ, Q9Feasible p c x → -1 < LinB p c x

/-- Exact certified margins, extended by the elementary values at `n=1,2`. -/
def margin (n : ℕ) : ℚ :=
  if n = 1 then 0
  else if n = 2 then 9
  else if n = 3 then 27 / 5
  else if n = 4 then 1264 / 63
  else if n = 5 then 673 / 14
  else if n = 6 then 90
  else if n = 7 then 147
  else if n = 8 then 224
  else 0

/-- Stronger finite certificate carrying the exact per-`n` margins used in
the top-layer propagation step. -/
def Q9MarginCertificate : Prop :=
  ∀ p : Fin 7 → ℕ, IsQ9Profile p →
    ∀ c : Cell, c ∈ cells44 →
      ∀ x : Tau → ℕ → ℕ, Q9Feasible p c x →
        margin (profileSum p) ≤ LinB p c x

/-- Every certified margin in the actual profile range is strictly above `-1`. -/
lemma margin_gt_neg_one {n : ℕ} (hn3 : 3 ≤ n) (hn8 : n ≤ 8) : -1 < margin n := by
  have hn : n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [margin]

/-- The margin certificate implies the strict finite LP certificate. -/
theorem Q9LPCertificate_of_margin (hcert : Q9MarginCertificate) : Q9LPCertificate := by
  intro p hp c hc x hx
  have h := hcert p hp c hc x hx
  exact lt_of_lt_of_le (margin_gt_neg_one hp.2.1 hp.2.2) h

end

end Paper8Q9

#print axioms Paper8Q9.cells44_length
#print axioms Paper8Q9.exists_cell_cells44
#print axioms Paper8Q9.exists_cell_cells44_div
#print axioms Paper8Q9.Phi9_closed_form
#print axioms Paper8Q9.K9_closed_form
#print axioms Paper8Q9.B9_eq_inf
#print axioms Paper8Q9.Q9LPCertificate
#print axioms Paper8Q9.Q9MarginCertificate
#print axioms Paper8Q9.Q9LPCertificate_of_margin
