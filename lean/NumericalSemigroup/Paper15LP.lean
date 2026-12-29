import NumericalSemigroup.Paper12TypeWindow
import NumericalSemigroup.Paper31LP

/-!
# Paper 15: Hilbert--Macaulay type LP and sharp offset windows

Active levels are `1, …, q-1`: an element of `P ∩ L \ {m}` cannot have
level `q`. The entry `b_q = α_q` is the right-hand side of the level-`q`
decomposable-count equation. The source statement of `lem:sharpwindow`
omits `1 ≤ j`; the false case `x = j = t = 0` is excluded explicitly here.
-/

open scoped BigOperators
open Finset

namespace NumericalSemigroup.Paper15.LP

open NumericalSemigroup
open NumericalSemigroup.Paper12.TypeWindow

noncomputable section

/-- A finite type: multiplicities of active levels. -/
abbrev TypeVec (q : ℕ) := Paper12.TypeWindow.TypeVec q
/-- Total number `r(τ)` of terms in a type. -/
abbrev tauR {q : ℕ} (τ : TypeVec q) : ℕ := Paper12.TypeWindow.tauR τ
/-- Weighted level sum `S_τ = ∑ u·n_u(τ)`. -/
abbrev tauS {q : ℕ} (τ : TypeVec q) : ℕ := Paper12.TypeWindow.tauS τ
/-- Number of level-one terms. -/
abbrev tauN1 {q : ℕ} (τ : TypeVec q) : ℕ := Paper12.TypeWindow.tauN1 τ
/-- Correction `c_1(τ) = n_1(τ)+1-r(τ)`. -/
abbrev tauC1 {q : ℕ} (τ : TypeVec q) : ℤ := Paper12.TypeWindow.tauC1 τ
/-- Type capacity `c_τ = ∏_u C(b_u+n_u-1,n_u)`. -/
abbrev cap {q : ℕ} (p : Profile q) (τ : TypeVec q) : ℕ :=
  Paper12.TypeWindow.cap q p τ
/-- Coarse lower window endpoint. -/
abbrev lo {q : ℕ} (τ : TypeVec q) : ℤ := Paper12.TypeWindow.lo τ
/-- Coarse upper window endpoint. -/
abbrev hi {q : ℕ} (τ : TypeVec q) : ℤ := Paper12.TypeWindow.hi q τ

/-- Membership in the coarse window `W(τ)`. -/
def InCoarseWindow {q : ℕ} (p : Profile q) (τ : TypeVec q) (j : ℕ) : Prop :=
  IsType q p τ ∧ levelOK q τ j

/-- The finite set of coarse levels used by a variable block. -/
def coarseLevels {q : ℕ} (p : Profile q) (τ : TypeVec q) : Finset ℕ := by
  classical
  exact (Finset.Icc 2 q).filter (InCoarseWindow p τ)

/-- The literal level RHS printed in Paper 15.  At lower levels this is
`p_j`; the realized decomposable count is instead `α_j-p_j`.  The semantic
formalization therefore supplies a separate `decomp` vector below. -/
def paperLevelRHS (q : ℕ) (p : Profile q) (alphaq : ℕ) (u : Fin (q - 1)) : ℕ :=
  if u.1 + 2 = q then alphaq else p ⟨u.1 + 1, by omega⟩

/-- The degree-one band `h_1^(w)`. -/
abbrev bandOne (q : ℕ) (p : Profile q) (w : ℕ) : ℚ :=
  Paper12.TypeWindow.bandOne q p w

/-- Exact-size count at one level for an arbitrary window predicate. -/
def betaWindow {q : ℕ} (window : TypeVec q → ℕ → Prop)
    (x : TypeVec q → ℕ → ℚ) (j r : ℕ) : ℚ := by
  classical
  exact ∑ τ : TypeVec q, if tauR τ = r ∧ window τ j then x τ j else 0

/-- Higher condensed band for an arbitrary window predicate. -/
def bandWindow (q : ℕ) (p : Profile q) (window : TypeVec q → ℕ → Prop)
    (x : TypeVec q → ℕ → ℚ) (r w : ℕ) : ℚ :=
  if r = 1 then bandOne q p w else
    ∑ j ∈ Finset.Icc r (min q (r + w - 1)), betaWindow window x j r

/-- Constraints (1)--(3) of `lem:lpfeasible`, with exact support and the
level equations (including `b_q = alphaq`). -/
def PrimalFeasible (q : ℕ) (p : Profile q) (n : ℕ) (decomp : Fin (q - 1) → ℕ)
    (window : TypeVec q → ℕ → Prop) (x : TypeVec q → ℕ → ℚ) : Prop :=
  (∀ τ j, 0 ≤ x τ j) ∧
  (∀ τ j, ¬(IsType q p τ ∧ window τ j) → x τ j = 0) ∧
  (∀ τ, IsType q p τ →
    (∑ j ∈ Finset.Icc 2 q, x τ j) ≤ (cap p τ : ℚ)) ∧
  (∀ u : Fin (q - 1),
    (∑ τ : TypeVec q, x τ (u.1 + 2)) = (decomp u : ℚ)) ∧
  (∀ r ∈ Finset.Icc 2 q,
    (∑ τ : TypeVec q, if tauR τ = r then
      (∑ j ∈ Finset.Icc 2 q, x τ j) else 0) ≤
      (Nat.choose (n + r - 2) r : ℚ))

/-- The condensed Macaulay rows of `lem:lpmacaulay`. -/
def MacaulayFeasible (q : ℕ) (p : Profile q) (window : TypeVec q → ℕ → Prop)
    (x : TypeVec q → ℕ → ℚ) : Prop :=
  ∀ w ∈ Finset.Icc 1 q, ∀ r ∈ Finset.Icc 2 q,
    (r : ℚ) * bandWindow q p window x r w ≤
      (bandOne q p w + (r : ℚ) - 1) * bandWindow q p window x (r - 1) w

/-- Full feasibility of a window LP. -/
def LPFeasible (q : ℕ) (p : Profile q) (n : ℕ) (decomp : Fin (q - 1) → ℕ)
    (window : TypeVec q → ℕ → Prop) (x : TypeVec q → ℕ → ℚ) : Prop :=
  PrimalFeasible q p n decomp window x ∧ MacaulayFeasible q p window x

/-- Exact row-model form of `thm:lpobstruction`. -/
theorem thm_lpobstruction_rowModel {N K : ℕ} (M : Paper31LP.RowModel N K)
    (y : Fin M.meq → ℚ) (z : Fin K → ℚ)
    (hcert : Paper31LP.FarkasCert M y z) : ¬ Paper31LP.Feasible M :=
  Paper31LP.farkas_sound M y z hcert

/-- Signature-level abstract formulation of `thm:lpobstruction`. -/
theorem thm_lpobstruction {ι : Type*} {N K : ℕ}
    (realizes : ι → Prop) (toRowModel : Paper31LP.RowModel N K)
    (toPoint : ∀ s, realizes s → Paper31LP.Feasible toRowModel)
    (y : Fin toRowModel.meq → ℚ) (z : Fin K → ℚ)
    (hcert : Paper31LP.FarkasCert toRowModel y z) : ∀ s, ¬ realizes s := by
  intro s hs
  exact Paper31LP.farkas_sound toRowModel y z hcert (toPoint s hs)

/-! ## Sharp Apéry offsets -/

/-- `r* = m-1-ρ`, in integers to avoid truncated subtraction. -/
def rStar (S : NS) : ℤ := (S.mult : ℤ) - 1 - (S.rho : ℤ)

/-- The offset `t` in `x = jm+t`. -/
def levelOffset (S : NS) (j x : ℕ) : ℤ := (x : ℤ) - (j : ℤ) * (S.mult : ℤ)

/-- The sharp exclusion of offsets `0` and `r*` at a positive level below `q`. -/
theorem lem_sharpwindow (S : NS) {j x : ℕ} (hj1 : 1 ≤ j) (hjq : j ≤ S.q - 1)
    (hx : x ∈ S.Xlevel j) :
    levelOffset S j x ≠ 0 ∧
    (j = 1 → 1 ≤ levelOffset S j x) ∧
    (2 ≤ j →
      ((-(S.rho : ℤ) ≤ levelOffset S j x ∧ levelOffset S j x ≤ -1) ∨
       (1 ≤ levelOffset S j x ∧ levelOffset S j x ≤ rStar S - 1))) ∧
    (-(S.rho : ℤ) ≤ levelOffset S j x ∧ levelOffset S j x ≤ rStar S - 1) := by
  have hx' := (S.mem_Xlevel).mp hx
  have hxap : x ∈ S.apery := hx'.1
  have hxS : x ∈ S := ((S.mem_apery).mp hxap).1
  have hpos : 0 < x := Paper9.Xlevel_pos_of_one_le hj1 hx
  have hlev := hx'.2
  have hbox : -(S.rho : ℤ) ≤ levelOffset S j x ∧
      levelOffset S j x ≤ rStar S := by
    have hlo := hlev.1
    have hhi := hlev.2
    unfold levelOffset rStar NS.inLevel at *
    have hlo' : (j : ℤ) * (S.mult : ℤ) - (S.rho : ℤ) ≤ (x : ℤ) := by
      have hnat : j * S.mult ≤ x + S.rho := Nat.sub_le_iff_le_add.mp hlo
      have hnatZ : (j : ℤ) * (S.mult : ℤ) ≤ (x : ℤ) + (S.rho : ℤ) := by
        exact_mod_cast hnat
      linarith
    have hhi' : (x : ℤ) + (S.rho : ℤ) < ((j : ℤ) + 1) * (S.mult : ℤ) := by
      have hnat : x + S.rho < (j + 1) * S.mult := (Nat.lt_sub_iff_add_lt).mp hhi
      exact_mod_cast hnat
    constructor <;> push_cast at hlo' hhi' ⊢ <;> linarith
  have ht0 : levelOffset S j x ≠ 0 := by
    intro ht
    have hxeqZ : (x : ℤ) = (j : ℤ) * (S.mult : ℤ) := by
      unfold levelOffset at ht
      linarith
    have hxeq : x = j * S.mult := by exact_mod_cast hxeqZ
    have hmle : S.mult ≤ x := by
      rw [hxeq]
      exact Nat.le_mul_of_pos_left S.mult hj1
    have hsub : x - S.mult = (j - 1) * S.mult := by
      rw [hxeq]
      cases j with
      | zero => omega
      | succ k => simp [Nat.succ_mul, Nat.add_sub_cancel_left]
    have hsubmem : x - S.mult ∈ S := by
      rw [hsub]
      exact S.mul_mult_mem (j - 1)
    rcases ((S.mem_apery).mp hxap).2 with hlt | hnot
    · exact (Nat.not_lt_of_ge hmle) hlt
    · exact hnot hsubmem
  have htR : levelOffset S j x ≠ rStar S := by
    intro ht
    have hsum : x + (S.q - 1 - j) * S.mult = S.frob := by
      have htZ : (x : ℤ) + (S.rho : ℤ) =
          ((j : ℤ) + 1) * (S.mult : ℤ) - 1 := by
        unfold levelOffset rStar at ht
        push_cast at ht ⊢
        linarith
      have htNat : x + S.rho + 1 = (j + 1) * S.mult := by
        apply Nat.cast_injective (R := ℤ)
        push_cast at htZ ⊢
        linarith
      have hmul : (j + 1) * S.mult + (S.q - 1 - j) * S.mult = S.q * S.mult := by
        have hsplit : (j + 1) + (S.q - 1 - j) = S.q := by omega
        rw [← Nat.add_mul, hsplit]
      have hc := S.conductor_add_rho
      have hcfrob : S.conductor = S.frob + 1 := rfl
      apply Nat.cast_injective (R := ℤ)
      push_cast
      have hnat : x + S.rho + (S.q - 1 - j) * S.mult + 1 = S.q * S.mult := by
        omega
      have hnatZ : ((x + S.rho + (S.q - 1 - j) * S.mult + 1 : ℕ) : ℤ) =
          ((S.q * S.mult : ℕ) : ℤ) := by exact_mod_cast hnat
      have hcZ : (S.conductor : ℤ) + (S.rho : ℤ) = (S.q : ℤ) * (S.mult : ℤ) := by
        exact_mod_cast hc
      have hfrobZ : (S.conductor : ℤ) = (S.frob : ℤ) + 1 := by exact_mod_cast hcfrob
      push_cast at hnatZ hcZ hfrobZ ⊢
      linarith
    have hmem : x + (S.q - 1 - j) * S.mult ∈ S :=
      S.add_mem hxS (S.mul_mult_mem (S.q - 1 - j))
    rw [hsum] at hmem
    exact S.frob_not_mem hmem
  refine ⟨ht0, ?_, ?_, ?_⟩
  · intro hj
    subst j
    have hmle : S.mult ≤ x := S.mult_le hxS hpos
    unfold levelOffset
    have hmleZ : (S.mult : ℤ) ≤ (x : ℤ) := by exact_mod_cast hmle
    have ht0' : (x : ℤ) - (1 : ℤ) * (S.mult : ℤ) ≠ 0 := by
      simpa [levelOffset] using ht0
    omega
  · intro hj2
    by_cases htneg : levelOffset S j x ≤ -1
    · exact Or.inl ⟨hbox.1, htneg⟩
    · right
      have htpos : 1 ≤ levelOffset S j x := by omega
      have hle := hbox.2
      have hne0 := ht0
      have hneR := htR
      exact ⟨htpos, by omega⟩
  · exact ⟨hbox.1, by have hle := hbox.2; omega⟩

/-! ## Sharp type windows -/

/-- Lower bound on an offset sum. -/
def offsetMin {q : ℕ} (S : NS) (τ : TypeVec q) : ℤ :=
  (tauN1 τ : ℤ) - (S.rho : ℤ) * ((tauR τ : ℤ) - (tauN1 τ : ℤ))

/-- Upper bound on an offset sum after excluding `r*`. -/
def offsetMax {q : ℕ} (S : NS) (τ : TypeVec q) : ℤ :=
  (tauR τ : ℤ) * (rStar S - 1)

/-- Sharp lower window endpoint from `lem:sharpwindowtype`. -/
def sharpLo {q : ℕ} (S : NS) (τ : TypeVec q) : ℤ :=
  max (max (tauR τ : ℤ)
    ((tauS τ : ℤ) + ((offsetMin S τ + (S.rho : ℤ)) / (S.mult : ℤ)))) 2

/-- Sharp upper window endpoint from `lem:sharpwindowtype`. -/
def sharpHi {q : ℕ} (S : NS) (τ : TypeVec q) : ℤ :=
  min (S.q : ℤ)
    ((tauS τ : ℤ) + ((offsetMax S τ + (S.rho : ℤ)) / (S.mult : ℤ)))

/-- Membership in the sharp window `W_sh(τ)`. -/
def sharpLevelOK (S : NS) (τ : TypeVec S.q) (j : ℕ) : Prop :=
  sharpLo S τ ≤ (j : ℤ) ∧ (j : ℤ) ≤ sharpHi S τ

/-- Sharp window with admissible-type support. -/
def InSharpWindow (S : NS) (p : Profile S.q) (τ : TypeVec S.q) (j : ℕ) : Prop :=
  IsType S.q p τ ∧ sharpLevelOK S τ j

/-- Arithmetic form of `lem:sharpwindowtype`: the coarse bounds supply
`r,2 ≤ j ≤ q`, and monotone floor division supplies the two sharpened terms. -/
theorem lem_sharpwindowtype_of_offsets (S : NS) (τ : TypeVec S.q)
    (T : ℤ) (j : ℕ)
    (hTlo : offsetMin S τ ≤ T) (hThi : T ≤ offsetMax S τ)
    (hlevel : (j : ℤ) = (tauS τ : ℤ) + (T + (S.rho : ℤ)) / (S.mult : ℤ))
    (hcoarse : lo τ ≤ (j : ℤ)) (hq : (j : ℤ) ≤ (S.q : ℤ)) :
    sharpLevelOK S τ j := by
  have hm : (0 : ℤ) < (S.mult : ℤ) := by exact_mod_cast S.mult_pos
  constructor
  · unfold sharpLo
    apply max_le
    · apply max_le
      · exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hcoarse)
      · rw [hlevel]
        have hadd : offsetMin S τ + (S.rho : ℤ) ≤ T + (S.rho : ℤ) :=
          add_le_add hTlo le_rfl
        exact add_le_add le_rfl (Int.ediv_le_ediv hm hadd)
    · exact le_trans (le_max_right _ _) hcoarse
  · unfold sharpHi
    apply le_min hq
    rw [hlevel]
    have hadd : T + (S.rho : ℤ) ≤ offsetMax S τ + (S.rho : ℤ) :=
      add_le_add hThi le_rfl
    exact add_le_add le_rfl (Int.ediv_le_ediv hm hadd)

/-! ## Offset sets and width -/

/-- Integer offset sums compatible with type bounds and level `j`. -/
def offsetSet (S : NS) (τ : TypeVec S.q) (j : ℕ) : Finset ℤ :=
  (Finset.Icc (offsetMin S τ) (offsetMax S τ)).filter (fun T =>
    ((j : ℤ) - (tauS τ : ℤ)) * (S.mult : ℤ) - (S.rho : ℤ) ≤ T ∧
    T ≤ (((j : ℤ) - (tauS τ : ℤ) + 1) * (S.mult : ℤ) - (S.rho : ℤ) - 1))

/-- Number of possible offset sums, exactly `w_{τ,j}` in the paper. -/
def offsetWidth (S : NS) (τ : TypeVec S.q) (j : ℕ) : ℕ :=
  (offsetSet S τ j).card

/-- Membership criterion for `offsetSet`. -/
theorem mem_offsetSet (S : NS) (τ : TypeVec S.q) (j : ℕ) {T : ℤ} :
    T ∈ offsetSet S τ j ↔
      offsetMin S τ ≤ T ∧ T ≤ offsetMax S τ ∧
      ((j : ℤ) - (tauS τ : ℤ)) * (S.mult : ℤ) - (S.rho : ℤ) ≤ T ∧
      T ≤ (((j : ℤ) - (tauS τ : ℤ) + 1) * (S.mult : ℤ) - (S.rho : ℤ) - 1) := by
  simp [offsetSet, and_assoc]

/-- Cardinality form of `lem:offsetwidth`: an injective offset-sum map has
at most `min(c_τ,w_{τ,j})` elements. -/
theorem lem_offsetwidth_of_injective {α : Type*} [DecidableEq α]
    (S : NS) (p : Profile S.q) (τ : TypeVec S.q) (j : ℕ)
    (A : Finset α) (offset : α → ℤ)
    (hmap : ∀ a ∈ A, offset a ∈ offsetSet S τ j)
    (hinj : Set.InjOn offset A) (hcap : A.card ≤ cap p τ) :
    A.card ≤ min (cap p τ) (offsetWidth S τ j) := by
  apply le_min hcap
  unfold offsetWidth
  exact Finset.card_le_card_of_injOn offset hmap hinj

end

end NumericalSemigroup.Paper15.LP
