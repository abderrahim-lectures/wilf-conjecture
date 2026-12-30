import NumericalSemigroup.Paper17Identities

/-!
# Paper 17, Section 5: tangent cones and the Cohen--Macaulay criterion

We model the graded pieces of the tangent cone `G = gr_m(k[S])` as vector
spaces on the `ord`-homogeneous basis `{s ∈ S : ord(s) = d}`: the class of
`t^s` has degree `ord(s)`.  Multiplication by the class `x_m` of `t^m` sends
the basis class of `s` to the basis class of `s + m` when
`ord(s + m) = ord(s) + 1`, and to `0` otherwise.

`xmMap S d : (gradedPiece S d → ℚ) →ₗ[ℚ] (gradedPiece S (d+1) → ℚ)` is
this linear map.  We define `IsCMTangent S` as the condition that `xmMap S d`
is injective for every `d`; this is the regular-element characterization of
Cohen--Macaulayness for the one-dimensional tangent cone proved in Theorem
`thm:cmcriterion` of the paper.  The main theorem below shows it is equivalent
to the paper's order criterion.
-/

open scoped BigOperators
open Finset

namespace NumericalSemigroup
namespace Paper17

noncomputable section

attribute [local instance] Classical.propDecidable

/-! ## The graded pieces and multiplication by `x_m` -/

/-- The `d`-th homogeneous basis of the tangent cone: elements of `S` of
factorization order `d`. -/
def GradedPiece (S : NS) (d : ℕ) : Type :=
  {s : ℕ // s ∈ S ∧ ord S s = d}

/-- Multiplication by the class `x_m` of `t^m` on the `d`-th degree piece. -/
noncomputable def xmMap (S : NS) (d : ℕ) :
    (GradedPiece S d → ℚ) →ₗ[ℚ] (GradedPiece S (d + 1) → ℚ) where
  toFun := fun f t =>
    if h : ∃ s : GradedPiece S d,
        ord S (s.1 + S.mult) = d + 1 ∧ s.1 + S.mult = t.1 then
      f (Classical.choose h)
    else 0
  map_add' := by
    intro f g
    ext t
    simp only [Pi.add_apply]
    split_ifs with h
    · rfl
    · simp
  map_smul' := by
    intro c f
    ext t
    simp only [Pi.smul_apply, smul_eq_mul]
    split_ifs with h
    · rfl
    · simp

/-- The tangent cone is Cohen--Macaulay in the regular-element sense used by
the paper: multiplication by `x_m` is injective on every graded piece. -/
def IsCMTangent (S : NS) : Prop :=
  ∀ d : ℕ, Function.Injective (xmMap S d)

/-- `x_m` is injective on every graded piece iff `ord(s + m) = ord(s) + 1`
for every `s ∈ S`. -/
theorem isCMTangent_iff_ord (S : NS) :
    IsCMTangent S ↔ ∀ s : ℕ, s ∈ S → ord S (s + S.mult) = ord S s + 1 := by
  constructor
  · -- injectivity forces every basis generator to be mapped to a nonzero basis
    intro hcm s hs
    let d := ord S s
    let sd : GradedPiece S d := ⟨s, hs, rfl⟩
    -- if the order jumps, the delta function at `sd` lies in the kernel
    by_contra hne
    have hne' : ord S (s + S.mult) ≠ d + 1 := by simpa [d] using hne
    let f : GradedPiece S d → ℚ := fun x => if x = sd then 1 else 0
    have hf0 : f ≠ 0 := by
      intro h0
      have := congrFun h0 sd
      simp [f] at this
    have hker : xmMap S d f = 0 := by
      ext t
      simp only [xmMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
      split_ifs with h
      · have hxne : Classical.choose h ≠ sd := by
          intro hEq
          have hspec := Classical.choose_spec h
          apply hne'
          have hval := hspec.1
          rw [hEq] at hval
          exact hval
        simp [f, hxne]
      · rfl
    exact hf0 (hcm d (by rw [hker, map_zero]))
  · -- conversely, the order law identifies the preimage of each basis element
    intro hord d f g hfg
    ext x
    let tx : GradedPiece S (d + 1) :=
      ⟨x.1 + S.mult, S.add_mem x.2.1 S.mult_mem,
        by rw [hord x.1 x.2.1, x.2.2]⟩
    have hx := congrFun hfg tx
    -- evaluate the linear maps at `tx`
    have hfx : xmMap S d f tx = f x := by
      simp only [xmMap, LinearMap.coe_mk, AddHom.coe_mk]
      have hex : ∃ y : GradedPiece S d,
          ord S (y.1 + S.mult) = d + 1 ∧ y.1 + S.mult = tx.1 :=
        ⟨x, by rw [hord x.1 x.2.1, x.2.2], rfl⟩
      rw [dite_eq_left hex]
      congr 1
      -- uniqueness of `y + m = x + m`
      apply Subtype.ext
      have hch := Classical.choose_spec hex
      have h1 : (Classical.choose hex).1 + S.mult = x.1 + S.mult := hch.2
      omega
    have hgx : xmMap S d g tx = g x := by
      simp only [xmMap, LinearMap.coe_mk, AddHom.coe_mk]
      have hex : ∃ y : GradedPiece S d,
          ord S (y.1 + S.mult) = d + 1 ∧ y.1 + S.mult = tx.1 :=
        ⟨x, by rw [hord x.1 x.2.1, x.2.2], rfl⟩
      rw [dite_eq_left hex]
      congr 1
      apply Subtype.ext
      have hch := Classical.choose_spec hex
      have h1 : (Classical.choose hex).1 + S.mult = x.1 + S.mult := hch.2
      omega
    exact hfx.symm.trans (hx.trans hgx)

/-! ## Decomposition of semigroup elements over the Apéry set -/

/-- Every element of `S` is uniquely `w + k m` with `w ∈ Ap(S,m)` and `k ≥ 0`. -/
lemma exists_apery_add_mult (S : NS) {s : ℕ} (hs : s ∈ S) :
    ∃ w k : ℕ, w ∈ S.apery ∧ w + k * S.mult = s := by
  have hm := S.mult_pos
  let r : Fin S.mult := ⟨s % S.mult, Nat.mod_lt s hm⟩
  let w := S.aperyRep r
  have hwle : w ≤ s := S.aperyRep_le r hs (by rfl)
  have hw : w = r.1 + S.mult * S.kunzCoord r :=
    S.aperyRep_eq_residue_add_mul_kunz r
  have hs_eq : s = r.1 + S.mult * (s / S.mult) := by
    have h := Nat.mod_add_div s S.mult
    have hr : s % S.mult = r.1 := rfl
    rw [hr] at h
    exact h.symm
  have hkunz_le : S.kunzCoord r ≤ s / S.mult := by
    have hle' := hwle
    rw [hw, hs_eq] at hle'
    have hmul : S.mult * S.kunzCoord r ≤ S.mult * (s / S.mult) :=
      Nat.le_of_add_le_add_left hle'
    exact Nat.le_of_mul_le_mul_left hmul hm
  refine ⟨w, s / S.mult - S.kunzCoord r,
    (S.mem_apery).mpr (S.aperyRep_apery r), ?_⟩
  rw [hw]
  have hkadd : S.kunzCoord r + (s / S.mult - S.kunzCoord r) = s / S.mult :=
    Nat.add_sub_of_le hkunz_le
  calc r.1 + S.mult * S.kunzCoord r + (s / S.mult - S.kunzCoord r) * S.mult
      = r.1 + (S.kunzCoord r + (s / S.mult - S.kunzCoord r)) * S.mult := by ring
    _ = r.1 + S.mult * (s / S.mult) := by rw [hkadd, Nat.mul_comm]
    _ = s := hs_eq.symm

/-- Uniqueness of the Apéry decomposition. -/
lemma apery_add_mult_unique (S : NS) {w₁ w₂ k₁ k₂ : ℕ}
    (hw₁ : w₁ ∈ S.apery) (hw₂ : w₂ ∈ S.apery)
    (heq : w₁ + k₁ * S.mult = w₂ + k₂ * S.mult) : w₁ = w₂ ∧ k₁ = k₂ := by
  have hm := S.mult_pos
  have hmod₁ : (w₁ + k₁ * S.mult) % S.mult = w₁ % S.mult := by
    rw [Nat.add_mul_mod_self_right]
  have hmod₂ : (w₂ + k₂ * S.mult) % S.mult = w₂ % S.mult := by
    rw [Nat.add_mul_mod_self_right]
  have hmod : w₁ % S.mult = w₂ % S.mult := by
    rw [← hmod₁, heq, hmod₂]
  have hrep₁ : w₁ = S.aperyRep ⟨w₁ % S.mult, Nat.mod_lt w₁ hm⟩ :=
    S.eq_aperyRep_of_mem_apery hw₁
  have hrep₂ : w₂ = S.aperyRep ⟨w₂ % S.mult, Nat.mod_lt w₂ hm⟩ :=
    S.eq_aperyRep_of_mem_apery hw₂
  have hww : w₁ = w₂ := by
    rw [hrep₁, hrep₂]
    congr 1
    exact Fin.ext hmod
  subst hww
  have hk : k₁ * S.mult = k₂ * S.mult := Nat.add_left_cancel heq
  exact ⟨rfl, Nat.mul_right_cancel hm hk⟩

/-- Iterating `ord_add_mult_ge`: `ord(w + k m) ≥ ord(w) + k`. -/
lemma ord_add_mult_iter_ge (S : NS) {w : ℕ} (hw : w ∈ S) (k : ℕ) :
    ord S (w + k * S.mult) ≥ ord S w + k := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hmem : w + k * S.mult ∈ S := by
        exact S.add_mem hw (by
          have := S.mul_mult_mem k
          simpa [Nat.mul_comm] using this)
      have hge := ord_add_mult_ge S hmem
      have hrew : w + (k + 1) * S.mult = (w + k * S.mult) + S.mult := by ring
      rw [hrew]
      omega

/-- **`thm:cmcriterion`** (order form): the tangent cone is Cohen--Macaulay
iff `ord(w + k m) = ord(w) + k` for every Apéry element `w` and every `k ≥ 0`. -/
theorem thm_cmcriterion_all (S : NS) :
    IsCMTangent S ↔
      ∀ w ∈ S.apery, ∀ k : ℕ, ord S (w + k * S.mult) = ord S w + k := by
  rw [isCMTangent_iff_ord]
  constructor
  · intro h w hw k
    have hwS : w ∈ S := ((S.mem_apery).1 hw).1
    induction k with
    | zero => simp
    | succ k ih =>
        have hmem : w + k * S.mult ∈ S := by
          exact S.add_mem hwS (by
            have := S.mul_mult_mem k
            simpa [Nat.mul_comm] using this)
        have hstep := h (w + k * S.mult) hmem
        have hrew : w + (k + 1) * S.mult = (w + k * S.mult) + S.mult := by ring
        rw [hrew, hstep, ih]
        omega
  · intro h s hs
    rcases exists_apery_add_mult S hs with ⟨w, k, hw, rfl⟩
    have hrew : w + k * S.mult + S.mult = w + (k + 1) * S.mult := by ring
    rw [hrew, h w hw (k + 1), h w hw k]
    omega

/-- Counting non-multiplicity summands: if a list of primitives summing to `s`
has length `k + d`, then `d ≤ ord(w + w m) - w` where `s = w + k m`, `w ∈ Ap`. -/
lemma deficit_attained_at_w (S : NS) {w : ℕ} (hw : w ∈ S.apery)
    {k d : ℕ} (hord : ord S (w + k * S.mult) = k + d) :
    d ≤ ord S (w + w * S.mult) - w := by
  classical
  have hmpos := S.mult_pos
  have hwS : w ∈ S := ((S.mem_apery).1 hw).1
  have hsS : w + k * S.mult ∈ S := S.add_mem hwS (by
    have := S.mul_mult_mem k; simpa [Nat.mul_comm] using this)
  rcases ord_eq_max_factorization S hsS with ⟨l, hl_len, hl⟩
  have hlen : l.length = k + d := by rw [hl_len, hord]
  let l₁ := l.filter (fun a => a ≠ S.mult)
  let l₂ := l.filter (fun a => a = S.mult)
  have hmem_ne : ∀ a ∈ l₁, a ≠ S.mult := by
    intro a ha
    simpa using (List.mem_filter.mp ha).2
  have hmem_eq : ∀ a ∈ l₂, a = S.mult := by
    intro a ha
    simpa using (List.mem_filter.mp ha).2
  have hlen_split : l₁.length + l₂.length = l.length := by
    have h : ∀ l : List ℕ,
        (l.filter (fun a => a ≠ S.mult)).length +
          (l.filter (fun a => a = S.mult)).length = l.length := by
      intro l
      induction l with
      | nil => simp
      | cons a t ih =>
          by_cases ha : a = S.mult
          · have h1 : List.filter (fun a => decide (a ≠ S.mult)) (a :: t) =
                List.filter (fun a => decide (a ≠ S.mult)) t := by simp [ha]
            have h2 : List.filter (fun a => decide (a = S.mult)) (a :: t) =
                a :: List.filter (fun a => decide (a = S.mult)) t := by simp [ha]
            rw [h1, h2]; simp only [List.length_cons]; omega
          · have h1 : List.filter (fun a => decide (a ≠ S.mult)) (a :: t) =
                a :: List.filter (fun a => decide (a ≠ S.mult)) t := by simp [ha]
            have h2 : List.filter (fun a => decide (a = S.mult)) (a :: t) =
                List.filter (fun a => decide (a = S.mult)) t := by simp [ha]
            rw [h1, h2]; simp only [List.length_cons]; omega
    exact h l
  have hsum_split : l₁.sum + l₂.sum = l.sum := by
    have h : ∀ l : List ℕ,
        (l.filter (fun a => a ≠ S.mult)).sum +
          (l.filter (fun a => a = S.mult)).sum = l.sum := by
      intro l
      induction l with
      | nil => simp
      | cons a t ih =>
          by_cases ha : a = S.mult
          · have h1 : List.filter (fun a => decide (a ≠ S.mult)) (a :: t) =
                List.filter (fun a => decide (a ≠ S.mult)) t := by simp [ha]
            have h2 : List.filter (fun a => decide (a = S.mult)) (a :: t) =
                a :: List.filter (fun a => decide (a = S.mult)) t := by simp [ha]
            rw [h1, h2]; simp only [List.sum_cons]; omega
          · have h1 : List.filter (fun a => decide (a ≠ S.mult)) (a :: t) =
                a :: List.filter (fun a => decide (a ≠ S.mult)) t := by simp [ha]
            have h2 : List.filter (fun a => decide (a = S.mult)) (a :: t) =
                List.filter (fun a => decide (a = S.mult)) t := by simp [ha]
            rw [h1, h2]; simp only [List.sum_cons]; omega
    exact h l
  have hl₂_sum : l₂.sum = l₂.length * S.mult := by
    have h : ∀ t : List ℕ, (∀ a ∈ t, a = S.mult) → t.sum = t.length * S.mult := by
      intro t ht
      induction t with
      | nil => simp
      | cons a u ih =>
          have ha : a = S.mult := ht a (by simp)
          have hu : ∀ b ∈ u, b = S.mult := fun b hb => ht b (by simp [hb])
          simp [List.sum_cons, ha, ih hu, Nat.succ_mul, Nat.add_comm]
    exact h l₂ hmem_eq
  let r := l₁.length
  have hl₂len : l₂.length = k + d - r := by
    have : r + l₂.length = k + d := by rw [← hlen]; exact hlen_split
    omega
  -- integer form of the sum identity for `l₁`
  have hsumZ : (l₁.sum : ℤ) + ((k + d - r : ℕ) : ℤ) * (S.mult : ℤ) =
      (w : ℤ) + (k : ℤ) * (S.mult : ℤ) := by
    have h := hsum_split
    rw [hl.2, hl₂_sum, hl₂len] at h
    have hZ : ((l₁.sum + (k + d - r) * S.mult : ℕ) : ℤ) =
        ((w + k * S.mult : ℕ) : ℤ) := by exact_mod_cast h
    simp only [Nat.cast_add, Nat.cast_mul] at hZ
    exact hZ
  have hl₂lenZ : ((k + d - r : ℕ) : ℤ) = (k : ℤ) + (d : ℤ) - (r : ℤ) := by
    have hle : r ≤ k + d := by omega
    rw [Nat.cast_sub hle, Nat.cast_add]
  have hl1Z : (l₁.sum : ℤ) = (w : ℤ) + (r : ℤ) * (S.mult : ℤ) -
      (d : ℤ) * (S.mult : ℤ) := by
    have hZ := hsumZ
    rw [hl₂lenZ] at hZ
    ring_nf at hZ ⊢
    linarith
  -- every entry of `l₁` is at least `m + 1`
  have hl₁_ge : r * (S.mult + 1) ≤ l₁.sum := by
    have h : ∀ t : List ℕ, (∀ a ∈ t, S.IsPrimitive a ∧ a ≠ S.mult) →
        t.length * (S.mult + 1) ≤ t.sum := by
      intro t ht
      induction t with
      | nil => simp
      | cons a u ih =>
          have ha := ht a (by simp)
          have hu : ∀ b ∈ u, S.IsPrimitive b ∧ b ≠ S.mult :=
            fun b hb => ht b (by simp [hb])
          have haS : a ∈ S := ha.1.1
          have hapos : 0 < a := ha.1.2.1
          have hage : S.mult ≤ a := S.mult_le haS hapos
          have hagt : S.mult + 1 ≤ a := by omega
          have ih' := ih hu
          simp only [List.length_cons, List.sum_cons]
          nlinarith
    apply h l₁
    intro a ha
    exact ⟨hl.1 a (List.mem_of_mem_filter ha), hmem_ne a ha⟩
  -- deduce `d * m + r ≤ w`
  have hw_ge : d * S.mult + r ≤ w := by
    have hgeZ : (r : ℤ) * ((S.mult : ℤ) + 1) ≤ (l₁.sum : ℤ) := by
      have hN := hl₁_ge
      have hZ : ((r * (S.mult + 1) : ℕ) : ℤ) ≤ (l₁.sum : ℤ) := by exact_mod_cast hN
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] at hZ
      exact hZ
    rw [hl1Z] at hgeZ
    ring_nf at hgeZ
    have hZ : (d : ℤ) * (S.mult : ℤ) + (r : ℤ) ≤ (w : ℤ) := by linarith
    exact_mod_cast hZ
  have hrle : r ≤ w := by omega
  let extra := w - r + d
  let l' := l₁ ++ List.replicate extra S.mult
  have hl'_fac : Factorizes S (w + w * S.mult) l' := by
    constructor
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact hl.1 a (List.mem_of_mem_filter ha)
      · have : a = S.mult := List.eq_of_mem_replicate ha
        subst this
        exact mult_isPrimitive S
    · rw [List.sum_append, List.sum_replicate, nsmul_eq_mul]
      have hcast : ((l₁.sum : ℤ) + (extra : ℤ) * (S.mult : ℤ)) =
          (w : ℤ) + (w : ℤ) * (S.mult : ℤ) := by
        rw [hl1Z]
        have hexZ : (extra : ℤ) = (w : ℤ) - (r : ℤ) + (d : ℤ) := by
          unfold extra
          rw [Nat.cast_add, Nat.cast_sub hrle]
        rw [hexZ]
        ring
      apply Nat.cast_injective (R := ℤ)
      simp only [Nat.cast_add, Nat.cast_mul]
      exact hcast
  have hlen' : l'.length = w + d := by
    simp only [l', List.length_append, List.length_replicate, extra]
    omega
  have hord_ge : w + d ≤ ord S (w + w * S.mult) := by
    have := length_le_ord S hl'_fac
    omega
  omega

/-- **`thm:cmcriterion`** (finite check form): it suffices to check
`ord(w + k m) = ord(w) + k` for `0 ≤ k ≤ w`. -/
theorem thm_cmcriterion_finite (S : NS) :
    (∀ w ∈ S.apery, ∀ k : ℕ, k ≤ w → ord S (w + k * S.mult) = ord S w + k) →
      ∀ w ∈ S.apery, ∀ k : ℕ, ord S (w + k * S.mult) = ord S w + k := by
  intro hfin w hw k
  -- monotonicity of the deficit `d_k = ord(w + k m) - k`
  have hmono : ∀ j : ℕ,
      ord S (w + j * S.mult) - j ≤ ord S (w + (j + 1) * S.mult) - (j + 1) := by
    intro j
    have hwS : w ∈ S := ((S.mem_apery).1 hw).1
    have hmem : w + j * S.mult ∈ S := S.add_mem hwS (by
      have := S.mul_mult_mem j; simpa [Nat.mul_comm] using this)
    have hge := ord_add_mult_ge S hmem
    have hrew : w + (j + 1) * S.mult = (w + j * S.mult) + S.mult := by ring
    rw [hrew]
    have hle : j ≤ ord S (w + j * S.mult) := by
      have := ord_add_mult_iter_ge S hwS j; omega
    omega
  -- compare with the value at `w`
  have hconst : ∀ j : ℕ, w ≤ j → ord S (w + j * S.mult) = ord S w + j := by
    intro j hj
    -- monotonicity from w to j gives d_w ≤ d_j
    have hmono_iter : ∀ a b : ℕ, a ≤ b →
        ord S (w + a * S.mult) - a ≤ ord S (w + b * S.mult) - b := by
      intro a b hab
      induction b with
      | zero =>
          have ha0 : a = 0 := by omega
          subst ha0; exact le_rfl
      | succ b ih =>
          rcases Nat.lt_or_ge a (b + 1) with hlt | hge
          · have hab' : a ≤ b := by omega
            exact le_trans (ih hab') (by simpa using hmono b)
          · have hab' : a = b + 1 := by omega
            subst hab'; exact le_rfl
    -- the reverse inequality from `deficit_attained_at_w`
    have hdw_eq : ord S (w + w * S.mult) = ord S w + w := by
      exact hfin w hw w le_rfl
    have hd_w : ord S (w + w * S.mult) - w = ord S w := by omega
    -- apply the deficit attainment to k=j
    have hj_ge_w : w ≤ j := hj
    have hmono_w := hmono_iter w j hj
    have hk_le : j ≤ ord S (w + j * S.mult) := by
      have := ord_add_mult_iter_ge S ((S.mem_apery).1 hw).1 j
      omega
    have hdef := deficit_attained_at_w S hw (k := j)
      (d := ord S (w + j * S.mult) - j) (by omega)
    have : ord S (w + j * S.mult) - j = ord S w := by omega
    omega
  -- main cases
  rcases le_total k w with hkw | hwk
  · exact hfin w hw k hkw
  · exact hconst k hwk

/-- **`thm:cmcriterion`** in the exact paper form. -/
theorem thm_cmcriterion (S : NS) :
    IsCMTangent S ↔
      ∀ w ∈ S.apery, ∀ k : ℕ, ord S (w + k * S.mult) = ord S w + k :=
  thm_cmcriterion_all S

/-- The "it suffices to check `0 ≤ k ≤ w`" clause of `thm:cmcriterion`. -/
theorem thm_cmcriterion_suffices (S : NS) :
    (∀ w ∈ S.apery, ∀ k : ℕ, k ≤ w →
      ord S (w + k * S.mult) = ord S w + k) ↔
    (∀ w ∈ S.apery, ∀ k : ℕ, ord S (w + k * S.mult) = ord S w + k) := by
  constructor
  · exact thm_cmcriterion_finite S
  · intro h w hw k _
    exact h w hw k

/-! ## `thm:cmhilbert`: Hilbert series, increments and type in the CM case -/

/-- The degree-`d` homogeneous part of the tangent cone on the finite range
containing all elements of order `d` (under the CM law). -/
noncomputable def tangentDegreeFinset (S : NS) (d : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (S.conductor + S.mult + d * S.mult)).filter
    (fun s => s ∈ S ∧ ord S s = d)

/-- The coefficient of `t^d` in the Hilbert series of the tangent cone. -/
noncomputable def tangentHilbertCoeff (S : NS) (d : ℕ) : ℕ :=
  (tangentDegreeFinset S d).card

/-- The `i`-th `h`-increment: the number of Apéry elements of order `i`. -/
noncomputable def hIncrement (S : NS) (i : ℕ) : ℕ :=
  (S.apery.filter (fun w => ord S w = i)).card

/-- The corrected socle count of `G/(x_m)`: Apéry elements `w ≠ 0` whose class
is killed by every `x_p`, `p ∈ P`.  For `p ≠ m` this happens exactly when
`w + p` is not an Apéry element of order `ord(w) + 1`. -/
noncomputable def tangentType (S : NS) : ℕ :=
  (S.apery.filter (fun w => w ≠ 0 ∧ ∀ p ∈ S.primitives,
    p = S.mult ∨ ¬ (w + p ∈ S.apery ∧ ord S (w + p) = ord S w + 1))).card

/-- The printed count in `thm:cmhilbert`, which ignores the order jump when
`w + p ∈ Ap(S,m)`; it is refuted by `thm_cmhilbert_printed_type_fails`. -/
noncomputable def printedTangentType (S : NS) : ℕ :=
  (S.apery.filter (fun w => w ≠ 0 ∧ ∀ p ∈ S.primitives,
    w + p ∉ S.apery)).card

lemma filter_apery_ord_eq_zero (S : NS) :
    S.apery.filter (fun w => ord S w = 0) = {0} := by
  ext w
  rw [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hw, hord0⟩
    by_contra hne
    have hwS : w ∈ S := ((S.mem_apery).1 hw).1
    have hpos : 0 < w := Nat.pos_of_ne_zero hne
    rcases exists_factorization_of_mem S hwS with ⟨l, hf⟩
    have hlen_pos : 0 < l.length := by
      cases l with
      | nil => simp [Factorizes] at hf; omega
      | cons a t => simp
    have hle := length_le_ord S hf
    omega
  · rintro ⟨rfl⟩
    exact ⟨(S.mem_apery).mpr S.isApery_zero, ord_zero S⟩

lemma mem_primitives_apery_of_ne_mult (S : NS) {w : ℕ}
    (hprim : w ∈ S.primitives) (hne : w ≠ S.mult) : w ∈ S.apery := by
  have hp := (S.mem_primitives).mp hprim
  refine (S.mem_apery).mpr ⟨hp.1, Or.inr ?_⟩
  intro hsub
  have hge : S.mult ≤ w := S.mult_le hp.1 hp.2.1
  have hgt : S.mult < w := lt_of_le_of_ne hge (Ne.symm hne)
  have hdecomp : w = S.mult + (w - S.mult) := by omega
  exact hp.2.2 S.mult (w - S.mult) S.mult_mem hsub S.mult_pos (by omega) hdecomp

lemma not_mult_mem_apery (S : NS) : S.mult ∉ S.apery := by
  intro hmem
  rcases ((S.mem_apery).1 hmem).2 with hlt | hnot
  · omega
  · rw [Nat.sub_self] at hnot
    exact hnot S.zero_mem

lemma filter_apery_ord_eq_one (S : NS) :
    S.apery.filter (fun w => ord S w = 1) = S.primitives.erase S.mult := by
  ext w
  rw [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨hw, hord1⟩
    have hwS : w ∈ S := ((S.mem_apery).1 hw).1
    have hwpos : 0 < w := by
      by_contra hz
      have hw0 : w = 0 := by omega
      subst hw0
      rw [ord_zero] at hord1
      omega
    have hprim : w ∈ S.primitives := by
      rw [S.mem_primitives]
      refine ⟨hwS, hwpos, ?_⟩
      intro y z hy hz hyp hzp heq
      rcases ord_eq_max_factorization S hwS with ⟨l, hllen, hf⟩
      have hl_len : l.length = 1 := by rw [hllen, hord1]
      cases l with
      | nil => simp at hl_len
      | cons a t =>
          cases t with
          | nil =>
              have ha_sum : a = w := by simpa using hf.2
              have haprim := hf.1 a (by simp)
              exact haprim.2.2 y z hy hz hyp hzp (by rw [ha_sum]; exact heq)
          | cons b u => simp at hl_len
    have hne : w ≠ S.mult := by
      intro hwm
      subst hwm
      exact not_mult_mem_apery S hw
    exact ⟨hne, hprim⟩
  · rintro ⟨hne, hprim⟩
    have hprim' := (S.mem_primitives).mp hprim
    exact ⟨mem_primitives_apery_of_ne_mult S hprim hne,
      ord_primitive S hprim'⟩

lemma filter_apery_ord_ge_two (S : NS) :
    S.apery.filter (fun w => 2 ≤ ord S w) =
      (S.apery.erase 0).filter (fun w => w ∉ S.primitives) := by
  ext w
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨hw, hge2⟩
    have hwS : w ∈ S := ((S.mem_apery).1 hw).1
    refine ⟨⟨?_, hw⟩, ?_⟩
    · intro h0; subst h0; rw [ord_zero] at hge2; omega
    · intro hprim
      have hord := ord_primitive S ((S.mem_primitives).mp hprim)
      omega
  · rintro ⟨⟨hz, hw⟩, hnotprim⟩
    refine ⟨hw, ?_⟩
    have hwS : w ∈ S := ((S.mem_apery).1 hw).1
    have hpos : 0 < w := Nat.pos_of_ne_zero hz
    have hordpos : 1 ≤ ord S w := by
      rcases exists_factorization_of_mem S hwS with ⟨l, hf⟩
      have hlen : 0 < l.length := by
        cases l with
        | nil => simp [Factorizes] at hf; omega
        | cons a t => simp
      have := length_le_ord S hf
      omega
    by_contra hlt
    have hord1 : ord S w = 1 := by omega
    have hprim : w ∈ S.primitives := by
      rcases ord_eq_max_factorization S hwS with ⟨l, hllen, hf⟩
      have hl1 : l.length = 1 := by rw [hllen, hord1]
      cases l with
      | nil => simp at hl1
      | cons a t =>
          cases t with
          | nil =>
              have hsum : a = w := by simpa using hf.2
              have haprim := (S.mem_primitives).mpr (hf.1 a (by simp))
              rw [← hsum]
              exact haprim
          | cons b u => simp at hl1
    exact hnotprim hprim

lemma apéry_filter_primitive_eq_erase (S : NS) :
    (S.apery.erase 0).filter (fun w => w ∈ S.primitives) = S.primitives.erase S.mult := by
  ext w
  rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_erase]
  constructor
  · rintro ⟨⟨-, hw⟩, hprim⟩
    refine ⟨?_, hprim⟩
    intro hwm
    subst hwm
    exact not_mult_mem_apery S hw
  · rintro ⟨hne, hprim⟩
    have hp := (S.mem_primitives).mp hprim
    refine ⟨⟨?_, mem_primitives_apery_of_ne_mult S hprim hne⟩, hprim⟩
    intro h0
    subst h0
    exact Nat.ne_of_gt hp.2.1 rfl

lemma card_filter_apery_ord_ge_two (S : NS) :
    (S.apery.filter (fun w => 2 ≤ ord S w)).card =
      S.mult - S.embeddingDim := by
  rw [filter_apery_ord_ge_two S]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := S.apery.erase 0) (p := fun w => w ∈ S.primitives)
  rw [apéry_filter_primitive_eq_erase S] at hsplit
  have hcard0 : (S.apery.erase 0).card = S.mult - 1 := by
    rw [Finset.card_erase_of_mem ((S.mem_apery).mpr S.isApery_zero), S.apery_card]
  have hcardp : (S.primitives.erase S.mult).card = S.embeddingDim - 1 := by
    rw [Finset.card_erase_of_mem ((S.mem_primitives).mpr (mult_isPrimitive S))]
    rfl
  have hmulti : S.embeddingDim ≤ S.mult := by
    let f : {x // x ∈ S.primitives} → Fin S.mult :=
      fun p => ⟨p.1 % S.mult, Nat.mod_lt _ S.mult_pos⟩
    have hinj : Function.Injective f := by
      intro a b hab
      apply Subtype.ext
      have ha := (S.mem_primitives).mp a.2
      have hb := (S.mem_primitives).mp b.2
      by_contra hne
      have hmod : a.1 % S.mult = b.1 % S.mult := congrArg Fin.val hab
      have hmodEq : a.1 ≡ b.1 [MOD S.mult] := hmod
      rcases le_total a.1 b.1 with hle | hle
      · have hlt : a.1 < b.1 := lt_of_le_of_ne hle (fun h => hne h)
        have hdvd : S.mult ∣ b.1 - a.1 := (Nat.modEq_iff_dvd' hle).mp hmodEq
        rcases hdvd with ⟨k, hk⟩
        rw [Nat.mul_comm S.mult k] at hk
        have hkpos : 0 < k := by
          by_contra hk0
          have hk' : k = 0 := by omega
          rw [hk', Nat.zero_mul] at hk
          omega
        have hkmem : k * S.mult ∈ S := by
          have := S.mul_mult_mem k
          simpa [Nat.mul_comm] using this
        have hdecomp : b.1 = a.1 + k * S.mult := by omega
        exact hb.2.2 a.1 (k * S.mult) ha.1 hkmem ha.2.1 (by omega) hdecomp
      · have hlt : b.1 < a.1 := lt_of_le_of_ne hle (fun h => hne h.symm)
        have hmodEq' : b.1 ≡ a.1 [MOD S.mult] := hmodEq.symm
        have hdvd : S.mult ∣ a.1 - b.1 := (Nat.modEq_iff_dvd' hle).mp hmodEq'
        rcases hdvd with ⟨k, hk⟩
        rw [Nat.mul_comm S.mult k] at hk
        have hkpos : 0 < k := by
          by_contra hk0
          have hk' : k = 0 := by omega
          rw [hk', Nat.zero_mul] at hk
          omega
        have hkmem : k * S.mult ∈ S := by
          have := S.mul_mult_mem k
          simpa [Nat.mul_comm] using this
        have hdecomp : a.1 = b.1 + k * S.mult := by omega
        exact ha.2.2 b.1 (k * S.mult) hb.1 hkmem hb.2.1 (by omega) hdecomp
    have hle := Fintype.card_le_of_injective f hinj
    simpa [NS.embeddingDim, Fintype.card_coe, Fintype.card_fin] using hle
  rw [hcard0, hcardp] at hsplit
  have hepos : 1 ≤ S.embeddingDim := by
    have hmprim : S.mult ∈ S.primitives := (S.mem_primitives).mpr (mult_isPrimitive S)
    have := Finset.card_pos.mpr ⟨S.mult, hmprim⟩
    simpa [NS.embeddingDim] using this
  omega

lemma tangentHilbertCoeff_eq_apery (S : NS) (hcm : IsCMTangent S) (d : ℕ) :
    tangentHilbertCoeff S d =
      (S.apery.filter (fun w => ord S w ≤ d)).card := by
  classical
  have hcrit := (thm_cmcriterion_all S).mp hcm
  let A := S.apery.filter (fun w => ord S w ≤ d)
  let B := tangentDegreeFinset S d
  have hB : B = (Finset.range (S.conductor + S.mult + d * S.mult)).filter
      (fun s => s ∈ S ∧ ord S s = d) := rfl
  have hcard : B.card = A.card := by
    symm
    apply Finset.card_bij (fun w _ => w + (d - ord S w) * S.mult)
    · intro w hw
      rw [Finset.mem_filter] at hw
      rw [hB, Finset.mem_filter, Finset.mem_range]
      have hap := S.apery_lt_conductor_add_mult ((S.mem_apery).1 hw.1)
      have hordw : ord S w ≤ d := hw.2
      have hk : d - ord S w ≤ d := Nat.sub_le d _
      have hk_m : (d - ord S w) * S.mult ≤ d * S.mult :=
        Nat.mul_le_mul_right S.mult hk
      refine ⟨by omega, ?_, ?_⟩
      · exact S.add_mem ((S.mem_apery).1 hw.1).1 (by
          have := S.mul_mult_mem (d - ord S w)
          simpa [Nat.mul_comm] using this)
      · have := hcrit w hw.1 (d - ord S w)
        rw [this]
        omega
    · intro w1 hw1 w2 hw2 heq
      have hap1 := (Finset.mem_filter.mp hw1).1
      have hap2 := (Finset.mem_filter.mp hw2).1
      exact (apery_add_mult_unique S hap1 hap2 heq).1
    · intro s hs
      rw [hB, Finset.mem_filter, Finset.mem_range] at hs
      rcases hs with ⟨-, hsS, hords⟩
      rcases exists_apery_add_mult S hsS with ⟨w, k, hw, hwk⟩
      have hord_eq := hcrit w hw k
      rw [hwk] at hord_eq
      have hk_eq : k = d - ord S w := by omega
      refine ⟨w, ?_, ?_⟩
      · rw [Finset.mem_filter]
        exact ⟨hw, by omega⟩
      · rw [← hk_eq, hwk]
  exact hcard

lemma tangentHilbertCoeff_eq_sum_hIncrement (S : NS) (hcm : IsCMTangent S) (d : ℕ) :
    tangentHilbertCoeff S d = ∑ i ∈ Finset.range (d + 1), hIncrement S i := by
  rw [tangentHilbertCoeff_eq_apery S hcm d]
  have hdisj : Set.PairwiseDisjoint (Finset.range (d + 1) : Set ℕ)
      (fun i => S.apery.filter (fun w => ord S w = i)) := by
    intro i _ j _ hij
    change Disjoint (S.apery.filter (fun w => ord S w = i))
      (S.apery.filter (fun w => ord S w = j))
    rw [Finset.disjoint_left]
    intro w hwi hwj
    have hi := (Finset.mem_filter.mp hwi).2
    have hj := (Finset.mem_filter.mp hwj).2
    exact hij (hi.symm.trans hj)
  have hset : S.apery.filter (fun w => ord S w ≤ d) =
      (Finset.range (d + 1)).biUnion (fun i => S.apery.filter (fun w => ord S w = i)) := by
    ext w
    rw [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨hw, hle⟩
      exact ⟨ord S w, Finset.mem_range.mpr (by omega), Finset.mem_filter.mpr ⟨hw, rfl⟩⟩
    · rintro ⟨i, hi, hwi⟩
      rw [Finset.mem_range] at hi
      rw [Finset.mem_filter] at hwi
      exact ⟨hwi.1, hwi.2 ▸ by omega⟩
  rw [hset, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro i _
    rfl
  · intro i _ j _ hij
    change Disjoint (S.apery.filter (fun w => ord S w = i))
      (S.apery.filter (fun w => ord S w = j))
    rw [Finset.disjoint_left]
    intro w hwi hwj
    have hi := (Finset.mem_filter.mp hwi).2
    have hj := (Finset.mem_filter.mp hwj).2
    exact hij (hi.symm.trans hj)

/-- **`thm:cmhilbert`** (with the corrected type formula recorded in the
docstring; the printed count is refuted separately by
`thm_cmhilbert_printed_type_fails`). -/
theorem thm_cmhilbert (S : NS) (hcm : IsCMTangent S) :
    (∀ d : ℕ, tangentHilbertCoeff S d =
        ∑ i ∈ Finset.range (d + 1), hIncrement S i) ∧
    hIncrement S 0 = 1 ∧
    hIncrement S 1 = S.embeddingDim - 1 ∧
    (S.apery.filter (fun w => 2 ≤ ord S w)).card =
      S.mult - S.embeddingDim ∧
    (S.apery.filter (fun w => 2 ≤ ord S w)).card =
      ∑ i ∈ Finset.Ico 2 (S.apery.sup (fun w => ord S w) + 1), hIncrement S i ∧
    (∃ w ∈ S.apery, ord S w = S.apery.sup (fun w => ord S w)) ∧
    tangentType S =
      (S.apery.filter (fun w => w ≠ 0 ∧ ∀ p ∈ S.primitives,
        p = S.mult ∨ ¬ (w + p ∈ S.apery ∧ ord S (w + p) = ord S w + 1))).card := by
  refine ⟨tangentHilbertCoeff_eq_sum_hIncrement S hcm,
    ?_, ?_, card_filter_apery_ord_ge_two S, ?_, ?_, rfl⟩
  · rw [hIncrement, filter_apery_ord_eq_zero S]; simp
  · rw [hIncrement, filter_apery_ord_eq_one S,
      Finset.card_erase_of_mem ((S.mem_primitives).mpr (mult_isPrimitive S))]
    rfl
  · -- the tail sum over orders 2..max equals the count of order ≥2
    let M := S.apery.sup (fun w => ord S w)
    have hset : S.apery.filter (fun w => 2 ≤ ord S w) =
        (Finset.Ico 2 (M + 1)).biUnion
          (fun i => S.apery.filter (fun w => ord S w = i)) := by
      ext w
      rw [Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · rintro ⟨hw, hge⟩
        have hle : ord S w ≤ M := Finset.le_sup (f := fun w => ord S w) hw
        exact ⟨ord S w, Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
          Finset.mem_filter.mpr ⟨hw, rfl⟩⟩
      · rintro ⟨i, hi, hwi⟩
        rw [Finset.mem_Ico] at hi
        rw [Finset.mem_filter] at hwi
        exact ⟨hwi.1, hwi.2 ▸ hi.1⟩
    rw [hset, Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro i _
      rfl
    · intro i _ j _ hij
      change Disjoint (S.apery.filter (fun w => ord S w = i))
        (S.apery.filter (fun w => ord S w = j))
      rw [Finset.disjoint_left]
      intro w hwi hwj
      have hi := (Finset.mem_filter.mp hwi).2
      have hj := (Finset.mem_filter.mp hwj).2
      exact hij (hi.symm.trans hj)
  · -- maximum attained
    classical
    have hne : S.apery.Nonempty := S.apery_nonempty
    obtain ⟨w, hw, hsup⟩ := Finset.exists_mem_eq_sup S.apery hne (fun w => ord S w)
    exact ⟨w, hw, hsup.symm⟩

end

end Paper17
end NumericalSemigroup
