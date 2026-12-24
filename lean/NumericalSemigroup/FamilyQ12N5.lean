import NumericalSemigroup.BandIdentity
import NumericalSemigroup.N2FinalConditional

/-!
# An infinite family of counterexamples to the concentrated `Phi_q` Key Lemma
at `(q, n) = (12, 5)`

For `λ ≥ 1` put `t = 1210 λ + 1`, `m = 54 t`, `ρ = 42 t`, `c = 606 t`, and

  `S_λ = ⟨54t, 65t, 65t+λ, 65t+11λ, 65t+121λ⟩ ∪ [606t, ∞)`.

We prove from the definitions that `S_λ` is a numerical semigroup with
`q = 12`, `ρ = 42t`, `|P ∩ L| = 5`, concentrated profile `(5,0,…,0)`,
Apéry level counts `(1,4,0,10,20,35,56,0,84,120,165,220,286)`, and

  `W₀(S_λ) - ρ(S_λ) = -1347 < -1340 = Φ_{12}(5)`.

Thus the concentrated Key Lemma fails for infinitely many numerical semigroups.
-/

open scoped BigOperators
open NumericalSemigroup

namespace NumericalSemigroup.FamilyQ12N5

/-- `t = 1210 λ + 1`. -/
def T (l : ℕ) : ℕ := 1210 * l + 1

/-- Multiplicity `m = 54 t`. -/
def M (l : ℕ) : ℕ := 54 * T l

/-- `ρ = 42 t`. -/
def R (l : ℕ) : ℕ := 42 * T l

/-- Conductor `c = 606 t`. -/
def C (l : ℕ) : ℕ := 606 * T l

/-- The five generators `54t, 65t, 65t+λ, 65t+11λ, 65t+121λ`. -/
def gens (l : ℕ) : Finset ℕ :=
  {54 * T l, 65 * T l, 65 * T l + l, 65 * T l + 11 * l, 65 * T l + 121 * l}

/-- Canonical digit representation of an element of `⟨gens⟩`:
`n = (54 a + 65 r) t + λ (c₁ + 11 c₂ + 121 c₃)` with `c₁+c₂+c₃ ≤ r`. -/
def Rep (l n : ℕ) : Prop :=
  ∃ a r c1 c2 c3 : ℕ,
    c1 + c2 + c3 ≤ r ∧
      n = (54 * a + 65 * r) * T l + l * (c1 + 11 * c2 + 121 * c3)

/-- Carrier of `S_λ = ⟨gens⟩ ∪ [c, ∞)`. -/
def carrier (l : ℕ) : Set ℕ := {n | Rep l n ∨ C l ≤ n}

lemma rep_zero (l : ℕ) : Rep l 0 :=
  ⟨0, 0, 0, 0, 0, by simp⟩

lemma rep_add {l n₁ n₂ : ℕ} (h₁ : Rep l n₁) (h₂ : Rep l n₂) : Rep l (n₁ + n₂) := by
  rcases h₁ with ⟨a, r, c1, c2, c3, hcs, rfl⟩
  rcases h₂ with ⟨a', r', d1, d2, d3, hds, rfl⟩
  refine ⟨a + a', r + r', c1 + d1, c2 + d2, c3 + d3, ?_, ?_⟩
  · omega
  · simp only [Nat.add_mul, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- `54t` is in the monoid. -/
lemma rep_M (l : ℕ) : Rep l (M l) :=
  ⟨1, 0, 0, 0, 0, by simp [M, T]⟩

/-- `65t` is in the monoid. -/
lemma rep_x0 (l : ℕ) : Rep l (65 * T l) :=
  ⟨0, 1, 0, 0, 0, by simp⟩

/-- `65t+λ` is in the monoid. -/
lemma rep_x1 (l : ℕ) : Rep l (65 * T l + l) :=
  ⟨0, 1, 1, 0, 0, by simp⟩

/-- `65t+11λ` is in the monoid. -/
lemma rep_x2 (l : ℕ) : Rep l (65 * T l + 11 * l) :=
  ⟨0, 1, 0, 1, 0, by simp <;> ring⟩

/-- `65t+121λ` is in the monoid. -/
lemma rep_x3 (l : ℕ) : Rep l (65 * T l + 121 * l) :=
  ⟨0, 1, 0, 0, 1, by simp <;> ring⟩

/-- `gcd(λ, t) = 1`. -/
lemma coprime_T (l : ℕ) : Nat.Coprime l (T l) := by
  unfold T
  have h : Nat.Coprime l (1210 * l + 1) := by
    simp [Nat.Coprime]
  exact h


/-- Base-11 digit uniqueness for three digits `< 11`. -/
lemma digits3_unique {c1 c2 c3 d1 d2 d3 : ℕ}
    (hc1 : c1 < 11) (hc2 : c2 < 11) (hc3 : c3 < 11)
    (hd1 : d1 < 11) (hd2 : d2 < 11) (hd3 : d3 < 11)
    (h : c1 + 11 * c2 + 121 * c3 = d1 + 11 * d2 + 121 * d3) :
    c1 = d1 ∧ c2 = d2 ∧ c3 = d3 := by
  have he1 : c1 = d1 := by omega
  subst he1
  have he2 : c2 = d2 := by omega
  subst he2
  have he3 : c3 = d3 := by omega
  exact ⟨rfl, rfl, he3⟩

lemma mul_T_mod (A l : ℕ) (hl : 1 ≤ l) : (A * T l) % l = A % l := by
  have hTmod : T l % l = 1 % l := by
    unfold T
    rw [Nat.mul_add_mod_self_right]
  calc (A * T l) % l
      = (A % l * (T l % l)) % l := Nat.mul_mod _ _ _
    _ = (A % l * (1 % l)) % l := by rw [hTmod]
    _ = A % l := by
      rcases Nat.lt_or_ge l 2 with hl1 | hl2
      · have hl1' : l = 1 := by omega
        subst hl1'
        exact (Nat.mod_one A).symm
      · rw [Nat.mod_eq_of_lt (by omega : 1 < l), Nat.mul_one, Nat.mod_mod]

/-- Uniqueness of the canonical representation for `r ≤ 10`. -/
lemma rep_unique {l a r c1 c2 c3 a' r' d1 d2 d3 : ℕ} (hl : 1 ≤ l)
    (hr : r ≤ 10) (hr' : r' ≤ 10)
    (hcs : c1 + c2 + c3 ≤ r) (hds : d1 + d2 + d3 ≤ r')
    (heq : (54 * a + 65 * r) * T l + l * (c1 + 11 * c2 + 121 * c3) =
      (54 * a' + 65 * r') * T l + l * (d1 + 11 * d2 + 121 * d3)) :
    a = a' ∧ r = r' ∧ c1 = d1 ∧ c2 = d2 ∧ c3 = d3 := by
  set A := 54 * a + 65 * r
  set A' := 54 * a' + 65 * r'
  set D := c1 + 11 * c2 + 121 * c3
  set D' := d1 + 11 * d2 + 121 * d3
  have hD : D ≤ 1210 := by
    have : D ≤ 121 * (c1 + c2 + c3) := by dsimp [D]; nlinarith
    omega
  have hD' : D' ≤ 1210 := by
    have : D' ≤ 121 * (d1 + d2 + d3) := by dsimp [D']; nlinarith
    omega
  have hTgt : 1210 < T l := by unfold T; omega
  have hmod : A % l = A' % l := by
    have h1 : (A * T l + l * D) % l = A % l := by
      rw [Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, mul_T_mod A l hl, Nat.mod_mod]
    have h2 : (A' * T l + l * D') % l = A' % l := by
      rw [Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, mul_T_mod A' l hl, Nat.mod_mod]
    rw [← h1, ← h2]
    exact congrArg (fun x => x % l) heq
  set qA := A / l
  set qA' := A' / l
  have hA : A = l * qA + A % l := (Nat.div_add_mod A l).symm
  have hA' : A' = l * qA' + A' % l := (Nat.div_add_mod A' l).symm
  have heq2 : qA * T l + D = qA' * T l + D' := by
    have hlpos : 0 < l := by omega
    have hcancel : l * (qA * T l + D) = l * (qA' * T l + D') := by
      have hmain : (l * qA + A % l) * T l + l * D =
          (l * qA' + A' % l) * T l + l * D' := by
        rw [← hA, ← hA']
        exact heq
      rw [hmod] at hmain
      nlinarith
    exact Nat.eq_of_mul_eq_mul_left hlpos hcancel
  have hqeq : qA = qA' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (qA + 1) * T l ≤ qA' * T l := Nat.mul_le_mul_right (T l) (by omega)
      nlinarith
    · have : (qA' + 1) * T l ≤ qA * T l := Nat.mul_le_mul_right (T l) (by omega)
      nlinarith
  have hDeq : D = D' := by
    rw [hqeq] at heq2
    omega
  have hc1 : c1 < 11 := by omega
  have hc2 : c2 < 11 := by omega
  have hc3 : c3 < 11 := by omega
  have hd1 : d1 < 11 := by omega
  have hd2 : d2 < 11 := by omega
  have hd3 : d3 < 11 := by omega
  have hdig := digits3_unique hc1 hc2 hc3 hd1 hd2 hd3 (by
    have : D = D' := hDeq
    simpa [D, D'] using this)
  obtain ⟨hd₁, hd₂, hd₃⟩ := hdig
  have hAeq : A = A' := by
    calc A = l * qA + A % l := hA
      _ = l * qA' + A' % l := by rw [hqeq, hmod]
      _ = A' := hA'.symm
  have hAr : 54 * a + 65 * r = 54 * a' + 65 * r' := by simpa [A, A'] using hAeq
  have hlr : a = a' ∧ r = r' := by omega
  exact ⟨hlr.1, hlr.2, hd₁, hd₂, hd₃⟩

lemma T_pos (l : ℕ) : 0 < T l := by unfold T; omega

/-- `c - 1 = 606 t - 1` is not in the monoid. -/
lemma not_rep_C_sub_one (l : ℕ) (hl : 1 ≤ l) : ¬ Rep l (C l - 1) := by
  rintro ⟨a, r, c1, c2, c3, hcs, heq⟩
  have htpos : 0 < T l := T_pos l
  have hC : C l = 606 * T l := rfl
  have hval : (54 * a + 65 * r) * T l + l * (c1 + 11 * c2 + 121 * c3) =
      606 * T l - 1 := by
    simpa [C] using heq.symm
  -- first bound `r ≤ 9`
  have hTmul : (54 * a + 65 * r) * T l ≤ 606 * T l := by omega
  have hcoeff : 54 * a + 65 * r ≤ 606 := by
    exact Nat.le_of_mul_le_mul_right hTmul htpos
  have hr9 : r ≤ 9 := by omega
  have hD : c1 + 11 * c2 + 121 * c3 ≤ 1089 := by
    have : c1 + 11 * c2 + 121 * c3 ≤ 121 * (c1 + c2 + c3) := by nlinarith
    omega
  -- `l * D + 1` is a positive multiple of `T l` smaller than `T l`
  have hfac : l * (c1 + 11 * c2 + 121 * c3) + 1 =
      (606 - (54 * a + 65 * r)) * T l := by
    have h1 : (54 * a + 65 * r) * T l ≤ 606 * T l := by omega
    have h2 : (54 * a + 65 * r) ≤ 606 := Nat.le_of_mul_le_mul_right h1 htpos
    have h3 : (54 * a + 65 * r) * T l + (l * (c1 + 11 * c2 + 121 * c3) + 1) =
        606 * T l := by omega
    calc l * (c1 + 11 * c2 + 121 * c3) + 1
        = 606 * T l - (54 * a + 65 * r) * T l := by omega
      _ = (606 - (54 * a + 65 * r)) * T l := by
        rw [Nat.sub_mul]
  have hsmall : l * (c1 + 11 * c2 + 121 * c3) + 1 < T l := by
    unfold T
    nlinarith
  have hdvd : T l ∣ l * (c1 + 11 * c2 + 121 * c3) + 1 :=
    ⟨606 - (54 * a + 65 * r), by rw [hfac, Nat.mul_comm]⟩
  have hpos : 0 < l * (c1 + 11 * c2 + 121 * c3) + 1 := Nat.succ_pos _
  have := Nat.le_of_dvd hpos hdvd
  omega

lemma M_pos (l : ℕ) : 0 < M l := by unfold M; have := T_pos l; nlinarith

lemma C_pos (l : ℕ) : 0 < C l := by unfold C; have := T_pos l; nlinarith

lemma C_ge_M (l : ℕ) : M l ≤ C l := by unfold M C; have := T_pos l; nlinarith

lemma M_ge_54T (l : ℕ) : 54 * T l ≤ M l := le_refl _

/-- The numerical semigroup `S_λ`. -/
def familyS (l : ℕ) (hl : 1 ≤ l) : NS where
  carrier := carrier l
  zero_mem := Or.inl (rep_zero l)
  add_mem := by
    intro a b ha hb
    rcases ha with ha | ha
    · rcases hb with hb | hb
      · exact Or.inl (rep_add ha hb)
      · exact Or.inr (le_trans hb (Nat.le_add_left _ _))
    · exact Or.inr (le_trans ha (Nat.le_add_right _ _))
  finite_compl := by
    apply Set.Finite.subset (Set.finite_Iio (C l))
    intro n hn
    change ¬ (Rep l n ∨ C l ≤ n) at hn
    simp only [Set.mem_Iio]
    by_contra hge
    exact hn (Or.inr (Nat.le_of_not_gt hge))
  exists_gap := by
    refine ⟨C l - 1, ?_⟩
    rintro (h | h)
    · exact not_rep_C_sub_one l hl h
    · have := C_pos l; omega

lemma mem_familyS_iff (l : ℕ) (hl : 1 ≤ l) (n : ℕ) :
    n ∈ familyS l hl ↔ Rep l n ∨ C l ≤ n := Iff.rfl

lemma rep_imp_mem_familyS (l : ℕ) (hl : 1 ≤ l) {n : ℕ} (h : Rep l n) :
    n ∈ familyS l hl := Or.inl h

/-- Every positive element of `S_λ` is at least `M l = 54 t`. -/
lemma mem_pos_ge_M (l : ℕ) (hl : 1 ≤ l) {n : ℕ}
    (hn : n ∈ familyS l hl) (hpos : 0 < n) : M l ≤ n := by
  rcases hn with ⟨a, r, c1, c2, c3, hcs, heq⟩ | htail
  · have hcoef : 54 ≤ 54 * a + 65 * r := by
      by_contra hlt
      have ha : a = 0 := by omega
      have hr : r = 0 := by omega
      subst ha; subst hr
      have hcs0 : c1 + c2 + c3 = 0 := by omega
      have hc1 : c1 = 0 := by omega
      have hc2 : c2 = 0 := by omega
      have hc3 : c3 = 0 := by omega
      subst hc1; subst hc2; subst hc3
      simp at heq
      omega
    have h1 : 54 * T l ≤ (54 * a + 65 * r) * T l :=
      Nat.mul_le_mul_right (T l) hcoef
    calc M l = 54 * T l := rfl
      _ ≤ (54 * a + 65 * r) * T l := h1
      _ ≤ (54 * a + 65 * r) * T l + l * (c1 + 11 * c2 + 121 * c3) :=
        Nat.le_add_right _ _
      _ = n := heq.symm
  · exact le_trans (C_ge_M l) htail

lemma mult_eq (l : ℕ) (hl : 1 ≤ l) : (familyS l hl).mult = M l := by
  apply le_antisymm
  · exact NS.mult_le (S := familyS l hl) (x := M l) (Or.inl (rep_M l)) (M_pos l)
  · exact mem_pos_ge_M l hl (NS.mult_mem _) (NS.mult_pos _)

lemma conductor_eq (l : ℕ) (hl : 1 ≤ l) : (familyS l hl).conductor = C l := by
  have hgap : C l - 1 ∉ familyS l hl := by
    rintro (h | h)
    · exact not_rep_C_sub_one l hl h
    · have := C_pos l; omega
  have h1 : C l - 1 ≤ (familyS l hl).frob := NS.le_frob hgap
  have h2 : (familyS l hl).frob ≤ C l - 1 := by
    by_contra h
    have hge : C l ≤ (familyS l hl).frob := by omega
    exact (NS.frob_not_mem (familyS l hl)) (Or.inr hge)
  unfold NS.conductor
  have := C_pos l
  omega

lemma q_eq (l : ℕ) (hl : 1 ≤ l) : (familyS l hl).q = 12 := by
  unfold NS.q
  rw [conductor_eq l hl, mult_eq l hl]
  change (C l + 54 * T l - 1) / (54 * T l) = 12
  have hT : 1 ≤ T l := T_pos l
  have hC : C l = 606 * T l := rfl
  rw [hC]
  have h1 : (12 : ℕ) * (54 * T l) ≤ 606 * T l + 54 * T l - 1 := by omega
  have h2 : 606 * T l + 54 * T l - 1 < (12 + 1) * (54 * T l) := by omega
  exact Nat.div_eq_of_lt_le h1 h2

lemma rho_eq (l : ℕ) (hl : 1 ≤ l) : (familyS l hl).rho = R l := by
  unfold NS.rho
  rw [q_eq l hl, mult_eq l hl, conductor_eq l hl]
  unfold R M C
  omega

lemma inLevel_iff_div (S : NS) (j n : ℕ) :
    S.inLevel j n ↔ j = (n + S.rho) / S.mult := by
  have hm := S.mult_pos
  have hr : S.rho < S.mult := S.rho_lt_mult
  unfold NS.inLevel
  rw [Nat.sub_le_iff_le_add, Nat.lt_sub_iff_add_lt]
  constructor
  · rintro ⟨h1, h2⟩
    exact (Nat.div_eq_of_lt_le h1 h2).symm
  · intro h
    have hxdiv : (n + S.rho) / S.mult = j := h.symm
    have hdiv := Nat.div_add_mod (n + S.rho) S.mult
    rw [hxdiv] at hdiv
    have hmod := Nat.mod_lt (n + S.rho) hm
    constructor
    · rw [← hdiv, Nat.mul_comm]
      exact Nat.le_add_right _ _
    · rw [← hdiv, Nat.add_mul, Nat.one_mul, Nat.mul_comm S.mult j]
      nlinarith

/-- Level of a canonical representation. -/
lemma div_level_rep {l n a r c1 c2 c3 : ℕ}
    (hcs : c1 + c2 + c3 ≤ r) (hr : r ≤ 10)
    (hn : n = (54 * a + 65 * r) * T l + l * (c1 + 11 * c2 + 121 * c3)) :
    (n + R l) / M l = a + r + (11 * r + 42) / 54 := by
  set D := c1 + 11 * c2 + 121 * c3
  set q := (11 * r + 42) / 54
  set rem := (11 * r + 42) % 54
  have hq : 11 * r + 42 = 54 * q + rem := (Nat.div_add_mod (11 * r + 42) 54).symm
  have hrem : rem < 54 := Nat.mod_lt _ (by norm_num)
  have hDle : D ≤ 121 * r := by
    have : D ≤ 121 * (c1 + c2 + c3) := by
      change c1 + 11 * c2 + 121 * c3 ≤ 121 * (c1 + c2 + c3)
      nlinarith
    omega
  have hDt : l * D < T l := by
    have h1 : l * D ≤ l * (121 * r) := Nat.mul_le_mul_left l hDle
    have h2 : l * (121 * r) ≤ 1210 * l := by nlinarith
    unfold T
    omega
  have hnR : n + R l = (54 * a + 65 * r + 42) * T l + l * D := by
    rw [hn]; unfold R; ring
  have hlo : (a + r + q) * M l ≤ n + R l := by
    rw [hnR]
    unfold M
    have hcoef : 54 * (a + r + q) ≤ 54 * a + 65 * r + 42 := by omega
    have hmul := Nat.mul_le_mul_right (T l) hcoef
    nlinarith
  have hhi : n + R l < (a + r + q + 1) * M l := by
    rw [hnR]
    unfold M
    have hremT : rem * T l + l * D < 54 * T l := by
      have : rem ≤ 53 := by omega
      have h1 : rem * T l ≤ 53 * T l := Nat.mul_le_mul_right (T l) this
      omega
    have hcoef : 54 * a + 65 * r + 42 = 54 * (a + r + q) + rem := by omega
    nlinarith
  have hdiv := Nat.div_eq_of_lt_le hlo hhi
  simpa [q] using hdiv

/-- `carry r = floor((11r+42)/54)`. -/
def carry (r : ℕ) : ℕ := (11 * r + 42) / 54

@[simp] lemma carry_zero : carry 0 = 0 := by norm_num [carry]
@[simp] lemma carry_one : carry 1 = 0 := by norm_num [carry]
@[simp] lemma carry_two : carry 2 = 1 := by norm_num [carry]
@[simp] lemma carry_three : carry 3 = 1 := by norm_num [carry]
@[simp] lemma carry_four : carry 4 = 1 := by norm_num [carry]
@[simp] lemma carry_five : carry 5 = 1 := by norm_num [carry]
@[simp] lemma carry_six : carry 6 = 2 := by norm_num [carry]
@[simp] lemma carry_seven : carry 7 = 2 := by norm_num [carry]
@[simp] lemma carry_eight : carry 8 = 2 := by norm_num [carry]
@[simp] lemma carry_nine : carry 9 = 2 := by norm_num [carry]
@[simp] lemma carry_ten : carry 10 = 2 := by norm_num [carry]

lemma rep_lt_C_bound (l : ℕ) (hl : 1 ≤ l) {n a r c1 c2 c3 : ℕ}
    (hn : n = (54 * a + 65 * r) * T l + l * (c1 + 11 * c2 + 121 * c3))
    (hlt : n < C l) : r ≤ 9 := by
  have htpos : 0 < T l := T_pos l
  have hCr : C l = 606 * T l := rfl
  have hle : 65 * r * T l ≤ n := by
    rw [hn]
    have h1 : 65 * r ≤ 54 * a + 65 * r := by omega
    have h2 : (65 * r) * T l ≤ (54 * a + 65 * r) * T l :=
      Nat.mul_le_mul_right (T l) h1
    have h3 : 0 ≤ l * (c1 + 11 * c2 + 121 * c3) := Nat.zero_le _
    nlinarith
  have hlt2 : (65 * r) * T l < 606 * T l := by omega
  have : 65 * r < 606 := (Nat.mul_lt_mul_right htpos).mp (by simpa [Nat.mul_comm] using hlt2)
  omega

lemma lt_C_of_inLevel_le (l : ℕ) (hl : 1 ≤ l) {j x : ℕ} (hj : j ≤ 11)
    (h : (familyS l hl).inLevel j x) : x < C l := by
  unfold NS.inLevel at h
  rw [mult_eq l hl, rho_eq l hl] at h
  obtain ⟨-, h2⟩ := h
  have h1 : (j + 1) * M l ≤ 12 * M l := Nat.mul_le_mul_right _ (by omega)
  have h2' : x < 12 * M l - R l := lt_of_lt_of_le h2 (Nat.sub_le_sub_right h1 (R l))
  have hC : 12 * M l - R l = C l := by
    unfold M R C
    omega
  rwa [hC] at h2'

/-- Characterisation of `Xlevel j` for `j ≤ 11` in terms of canonical reps with `a = 0`. -/
lemma mem_Xlevel_iff_rep_zero (l : ℕ) (hl : 1 ≤ l) (j x : ℕ) (hj11 : j ≤ 11) :
    x ∈ (familyS l hl).Xlevel j ↔
      ∃ r c1 c2 c3 : ℕ, c1 + c2 + c3 ≤ r ∧ r ≤ 9 ∧
        j = r + carry r ∧
        x = 65 * r * T l + l * (c1 + 11 * c2 + 121 * c3) := by
  constructor
  · intro hx
    have hx' := (NS.mem_Xlevel).1 hx
    have hAp := (NS.mem_apery).1 hx'.1
    have hlev := hx'.2
    have hxC : x < C l := lt_C_of_inLevel_le l hl hj11 hlev
    have hxS : x ∈ familyS l hl := hAp.1
    rcases hxS with hrep | htail
    · rcases hrep with ⟨a, r, c1, c2, c3, hcs, heq⟩
      have hr9 : r ≤ 9 := rep_lt_C_bound l hl heq hxC
      have hr10 : r ≤ 10 := by omega
      have hdiv := div_level_rep (l := l) (n := x) (a := a) (r := r)
        (c1 := c1) (c2 := c2) (c3 := c3) hcs hr10 heq
      have hjdiv : j = (x + R l) / M l := by
        have h := (inLevel_iff_div (familyS l hl) j x).1 hlev
        simpa [mult_eq l hl, rho_eq l hl] using h
      have hj_eq : j = a + r + carry r := by
        rw [hjdiv]
        simpa [carry] using hdiv
      have ha0 : a = 0 := by
        by_contra ha
        have ha1 : 1 ≤ a := by omega
        have hxge : M l ≤ x := by
          rw [heq]
          unfold M
          have hcoef : 54 ≤ 54 * a + 65 * r := by omega
          have h1 := Nat.mul_le_mul_right (T l) hcoef
          have h2 : 0 ≤ l * (c1 + 11 * c2 + 121 * c3) := Nat.zero_le _
          nlinarith
        have hxm_rep : Rep l (x - M l) := by
          refine ⟨a - 1, r, c1, c2, c3, hcs, ?_⟩
          have hcoef : 54 * (a - 1) + 65 * r + 54 = 54 * a + 65 * r := by omega
          have hsum : (54 * (a - 1) + 65 * r) * T l +
              l * (c1 + 11 * c2 + 121 * c3) + M l = x := by
            rw [heq]
            unfold M
            calc (54 * (a - 1) + 65 * r) * T l +
                  l * (c1 + 11 * c2 + 121 * c3) + 54 * T l
                = ((54 * (a - 1) + 65 * r) + 54) * T l +
                  l * (c1 + 11 * c2 + 121 * c3) := by ring
              _ = (54 * a + 65 * r) * T l +
                  l * (c1 + 11 * c2 + 121 * c3) := by rw [hcoef]
          exact (Nat.sub_eq_iff_eq_add' hxge).2 (by rw [Nat.add_comm]; exact hsum.symm)
        have hxm_mem : x - M l ∈ familyS l hl := Or.inl hxm_rep
        rcases hAp.2 with hlt | hnot
        · rw [mult_eq l hl] at hlt
          omega
        · rw [mult_eq l hl] at hnot
          exact hnot hxm_mem
      subst ha0
      refine ⟨r, c1, c2, c3, hcs, hr9, ?_, ?_⟩
      · simpa using hj_eq
      · simpa using heq
    · omega
  · rintro ⟨r, c1, c2, c3, hcs, hr9, hj, hx⟩
    have hr10 : r ≤ 10 := by omega
    have hrep : Rep l x := ⟨0, r, c1, c2, c3, hcs, by simpa using hx⟩
    have hxS : x ∈ familyS l hl := Or.inl hrep
    have hlev : (familyS l hl).inLevel j x := by
      rw [inLevel_iff_div]
      rw [mult_eq l hl, rho_eq l hl]
      have hdiv := div_level_rep (l := l) (n := x) (a := 0) (r := r)
        (c1 := c1) (c2 := c2) (c3 := c3) hcs hr10 (by simpa using hx)
      rw [hdiv]
      simp only [Nat.zero_add]
      exact hj
    have hxC : x < C l := lt_C_of_inLevel_le l hl hj11 hlev
    have hAp : (familyS l hl).IsApery x := by
      refine ⟨hxS, ?_⟩
      rcases Nat.lt_or_ge x (M l) with hlt | hge
      · exact Or.inl (by rwa [mult_eq l hl])
      · right
        rw [mult_eq l hl]
        intro hxm_mem
        have hxm_lt_C : x - M l < C l := by omega
        rcases hxm_mem with hxm_rep | hxm_tail
        · rcases hxm_rep with ⟨a', r', d1, d2, d3, hds, heq'⟩
          have hr'9 : r' ≤ 9 := rep_lt_C_bound l hl heq' hxm_lt_C
          have hr'10 : r' ≤ 10 := by omega
          have hx2 : x = (54 * (a' + 1) + 65 * r') * T l +
              l * (d1 + 11 * d2 + 121 * d3) := by
            calc x = (x - M l) + M l := (Nat.sub_add_cancel hge).symm
              _ = ((54 * a' + 65 * r') * T l +
                    l * (d1 + 11 * d2 + 121 * d3)) + 54 * T l := by
                    rw [heq']; rfl
              _ = (54 * (a' + 1) + 65 * r') * T l +
                    l * (d1 + 11 * d2 + 121 * d3) := by ring
          have hz : x = (54 * 0 + 65 * r) * T l +
              l * (c1 + 11 * c2 + 121 * c3) := by simpa using hx
          have heqboth : (54 * 0 + 65 * r) * T l +
                l * (c1 + 11 * c2 + 121 * c3) =
              (54 * (a' + 1) + 65 * r') * T l +
                l * (d1 + 11 * d2 + 121 * d3) := by
            rw [← hz, ← hx2]
          have hru := rep_unique (l := l) (a := 0) (r := r)
            (c1 := c1) (c2 := c2) (c3 := c3)
            (a' := a' + 1) (r' := r') (d1 := d1) (d2 := d2) (d3 := d3)
            hl hr10 hr'10 hcs hds heqboth
          omega
        · omega
    exact (NS.mem_Xlevel).2 ⟨(NS.mem_apery).2 hAp, hlev⟩

lemma count_fin4_sum (s : Multiset (Fin 4)) :
    s.count 0 + s.count 1 + s.count 2 + s.count 3 = Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    fin_cases a <;> simp [Multiset.count_cons, ih] <;> omega

/-- Value attached to a multiset of `r` generators from `{65t, 65t+λ, 65t+11λ, 65t+121λ}`. -/
def symVal (l r : ℕ) (s : Sym (Fin 4) r) : ℕ :=
  65 * r * T l + l *
    (Multiset.count (1 : Fin 4) (s : Multiset (Fin 4)) +
      11 * Multiset.count (2 : Fin 4) (s : Multiset (Fin 4)) +
      121 * Multiset.count (3 : Fin 4) (s : Multiset (Fin 4)))

/-- The generator attached to a symbol of `Fin 4`. -/
def genOf (l : ℕ) : Fin 4 → ℕ
  | 0 => 65 * T l
  | 1 => 65 * T l + l
  | 2 => 65 * T l + 11 * l
  | 3 => 65 * T l + 121 * l

lemma symVal_cons (l r : ℕ) (i : Fin 4) (s : Sym (Fin 4) r) :
    symVal l (r + 1) (Sym.cons i s) = genOf l i + symVal l r s := by
  fin_cases i <;>
    simp [symVal, genOf, Sym.coe_cons, Multiset.count_cons] <;> ring

lemma counts3_le_sum (l r : ℕ) (s : Sym (Fin 4) r) :
    Multiset.count (1 : Fin 4) (s : Multiset (Fin 4)) +
      Multiset.count (2 : Fin 4) (s : Multiset (Fin 4)) +
      Multiset.count (3 : Fin 4) (s : Multiset (Fin 4)) ≤ r := by
  have h := count_fin4_sum (s : Multiset (Fin 4))
  have hc : Multiset.card (s : Multiset (Fin 4)) = r := s.2
  omega

lemma symVal_injective (l r : ℕ) (hr : r ≤ 10) (hl : 1 ≤ l) :
    Function.Injective (symVal l r) := by
  intro s s' h
  have h1 := h
  unfold symVal at h1
  have hcancel : l * (Multiset.count (1 : Fin 4) (s : Multiset (Fin 4)) +
      11 * Multiset.count (2 : Fin 4) (s : Multiset (Fin 4)) +
      121 * Multiset.count (3 : Fin 4) (s : Multiset (Fin 4))) =
      l * (Multiset.count (1 : Fin 4) (s' : Multiset (Fin 4)) +
      11 * Multiset.count (2 : Fin 4) (s' : Multiset (Fin 4)) +
      121 * Multiset.count (3 : Fin 4) (s' : Multiset (Fin 4))) := by
    omega
  have hlpos : 0 < l := by omega
  have hD := Nat.eq_of_mul_eq_mul_left hlpos hcancel
  have hc1 : Multiset.count (1 : Fin 4) (s : Multiset (Fin 4)) < 11 := by
    have := Multiset.count_le_card (1 : Fin 4) (s : Multiset (Fin 4))
    have hs : Multiset.card (s : Multiset (Fin 4)) = r := s.2
    omega
  have hc2 : Multiset.count (2 : Fin 4) (s : Multiset (Fin 4)) < 11 := by
    have := Multiset.count_le_card (2 : Fin 4) (s : Multiset (Fin 4))
    have hs : Multiset.card (s : Multiset (Fin 4)) = r := s.2
    omega
  have hc3 : Multiset.count (3 : Fin 4) (s : Multiset (Fin 4)) < 11 := by
    have := Multiset.count_le_card (3 : Fin 4) (s : Multiset (Fin 4))
    have hs : Multiset.card (s : Multiset (Fin 4)) = r := s.2
    omega
  have hd1 : Multiset.count (1 : Fin 4) (s' : Multiset (Fin 4)) < 11 := by
    have := Multiset.count_le_card (1 : Fin 4) (s' : Multiset (Fin 4))
    have hs : Multiset.card (s' : Multiset (Fin 4)) = r := s'.2
    omega
  have hd2 : Multiset.count (2 : Fin 4) (s' : Multiset (Fin 4)) < 11 := by
    have := Multiset.count_le_card (2 : Fin 4) (s' : Multiset (Fin 4))
    have hs : Multiset.card (s' : Multiset (Fin 4)) = r := s'.2
    omega
  have hd3 : Multiset.count (3 : Fin 4) (s' : Multiset (Fin 4)) < 11 := by
    have := Multiset.count_le_card (3 : Fin 4) (s' : Multiset (Fin 4))
    have hs : Multiset.card (s' : Multiset (Fin 4)) = r := s'.2
    omega
  have hdig := digits3_unique hc1 hc2 hc3 hd1 hd2 hd3 hD
  obtain ⟨e1, e2, e3⟩ := hdig
  apply Sym.ext
  apply Multiset.ext.mpr
  intro a
  fin_cases a
  · change Multiset.count (0 : Fin 4) (s : Multiset (Fin 4)) =
      Multiset.count (0 : Fin 4) (s' : Multiset (Fin 4))
    have hs := count_fin4_sum (s : Multiset (Fin 4))
    have hs' := count_fin4_sum (s' : Multiset (Fin 4))
    have hcs : Multiset.card (s : Multiset (Fin 4)) = r := s.2
    have hcs' : Multiset.card (s' : Multiset (Fin 4)) = r := s'.2
    omega
  · simpa using e1
  · simpa using e2
  · simpa using e3

noncomputable def mkSym (r c1 c2 c3 : ℕ) (h : c1 + c2 + c3 ≤ r) : Sym (Fin 4) r :=
  let c0 := r - (c1 + c2 + c3)
  ⟨Multiset.replicate c0 (0 : Fin 4) + Multiset.replicate c1 (1 : Fin 4) +
      Multiset.replicate c2 (2 : Fin 4) + Multiset.replicate c3 (3 : Fin 4), by
    simp only [Multiset.card_add, Multiset.card_replicate]
    omega⟩

lemma symVal_mkSym (l r c1 c2 c3 : ℕ) (h : c1 + c2 + c3 ≤ r) :
    symVal l r (mkSym r c1 c2 c3 h) =
      65 * r * T l + l * (c1 + 11 * c2 + 121 * c3) := by
  unfold symVal mkSym
  simp only [Multiset.count_add]
  have h0 : Multiset.count (1 : Fin 4) (Multiset.replicate (r - (c1 + c2 + c3)) 0) = 0 := by
    rw [Multiset.count_replicate]; simp
  have h1 : Multiset.count (1 : Fin 4) (Multiset.replicate c1 1) = c1 := by
    rw [Multiset.count_replicate]; simp
  have h2 : Multiset.count (1 : Fin 4) (Multiset.replicate c2 2) = 0 := by
    rw [Multiset.count_replicate]; simp
  have h3 : Multiset.count (1 : Fin 4) (Multiset.replicate c3 3) = 0 := by
    rw [Multiset.count_replicate]; simp
  have g0 : Multiset.count (2 : Fin 4) (Multiset.replicate (r - (c1 + c2 + c3)) 0) = 0 := by
    rw [Multiset.count_replicate]; simp
  have g1 : Multiset.count (2 : Fin 4) (Multiset.replicate c1 1) = 0 := by
    rw [Multiset.count_replicate]; simp
  have g2 : Multiset.count (2 : Fin 4) (Multiset.replicate c2 2) = c2 := by
    rw [Multiset.count_replicate]; simp
  have g3 : Multiset.count (2 : Fin 4) (Multiset.replicate c3 3) = 0 := by
    rw [Multiset.count_replicate]; simp
  have k0 : Multiset.count (3 : Fin 4) (Multiset.replicate (r - (c1 + c2 + c3)) 0) = 0 := by
    rw [Multiset.count_replicate]; simp
  have k1 : Multiset.count (3 : Fin 4) (Multiset.replicate c1 1) = 0 := by
    rw [Multiset.count_replicate]; simp
  have k2 : Multiset.count (3 : Fin 4) (Multiset.replicate c2 2) = 0 := by
    rw [Multiset.count_replicate]; simp
  have k3 : Multiset.count (3 : Fin 4) (Multiset.replicate c3 3) = c3 := by
    rw [Multiset.count_replicate]; simp
  simp [h0, h1, h2, h3, g0, g1, g2, g3, k0, k1, k2, k3]


lemma carry_le_two {r : ℕ} (hr : r ≤ 9) : carry r ≤ 2 := by
  interval_cases r <;> simp [carry]

lemma level_le_eleven {r : ℕ} (hr : r ≤ 9) : r + carry r ≤ 11 := by
  have := carry_le_two hr
  omega

lemma Xlevel_eq_image_sym (l : ℕ) (hl : 1 ≤ l) {j r : ℕ}
    (hr9 : r ≤ 9) (hj : j = r + carry r) :
    (familyS l hl).Xlevel j = Finset.univ.image (symVal l r) := by
  have hj11 : j ≤ 11 := by rw [hj]; exact level_le_eleven hr9
  ext x
  rw [Finset.mem_image]
  constructor
  · intro hx
    have hrep := (mem_Xlevel_iff_rep_zero l hl j x hj11).1 hx
    rcases hrep with ⟨r', c1, c2, c3, hcs, hr9', hj', hx'⟩
    have hr'r : r' = r := by
      interval_cases r <;> interval_cases r' <;> simp [carry] at hj hj' <;> omega
    subst r'
    refine ⟨mkSym r c1 c2 c3 hcs, Finset.mem_univ _, ?_⟩
    rw [symVal_mkSym]
    exact hx'.symm
  · rintro ⟨s, -, rfl⟩
    apply (mem_Xlevel_iff_rep_zero l hl j (symVal l r s) hj11).2
    refine ⟨r, Multiset.count (1 : Fin 4) (s : Multiset (Fin 4)),
      Multiset.count (2 : Fin 4) (s : Multiset (Fin 4)),
      Multiset.count (3 : Fin 4) (s : Multiset (Fin 4)),
      counts3_le_sum l r s, hr9, hj, ?_⟩
    rfl

lemma Xlevel_card_eq_choose (l : ℕ) (hl : 1 ≤ l) {j r : ℕ}
    (hr9 : r ≤ 9) (hj : j = r + carry r) :
    ((familyS l hl).Xlevel j).card = (r + 3).choose r := by
  rw [Xlevel_eq_image_sym l hl hr9 hj]
  rw [Finset.card_image_of_injective _ (symVal_injective l r (by omega) hl)]
  rw [Finset.card_univ, Sym.card_sym_eq_choose]
  have h4 : Fintype.card (Fin 4) = 4 := by simp
  rw [h4]
  have h3 : 4 + r - 1 = r + 3 := by omega
  rw [h3]

lemma Xlevel_empty_of_no_r (l : ℕ) (hl : 1 ≤ l) {j : ℕ} (hj11 : j ≤ 11)
    (h : ∀ r, r ≤ 9 → j ≠ r + carry r) :
    (familyS l hl).Xlevel j = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hrep := (mem_Xlevel_iff_rep_zero l hl j x hj11).1 hx
  rcases hrep with ⟨r, c1, c2, c3, hcs, hr9, hj, hx'⟩
  exact h r hr9 hj



lemma isApery_of_digits (l : ℕ) (hl : 1 ≤ l) {r c1 c2 c3 : ℕ}
    (hr : r ≤ 10) (hcs : c1 + c2 + c3 ≤ r) :
    (familyS l hl).IsApery
      (65 * r * T l + l * (c1 + 11 * c2 + 121 * c3)) := by
  set x := 65 * r * T l + l * (c1 + 11 * c2 + 121 * c3)
  have hrep : Rep l x := ⟨0, r, c1, c2, c3, hcs, by simp [x]⟩
  have hxS : x ∈ familyS l hl := Or.inl hrep
  have hDle : c1 + 11 * c2 + 121 * c3 ≤ 1210 := by
    have : c1 + 11 * c2 + 121 * c3 ≤ 121 * (c1 + c2 + c3) := by nlinarith
    omega
  have hxm_lt_C : x - M l < C l := by
    have hxle : x ≤ 651 * T l - 1 := by
      have h1 : 65 * r ≤ 650 := by omega
      have h1T : 65 * r * T l ≤ 650 * T l := Nat.mul_le_mul_right _ h1
      have h2 : l * (c1 + 11 * c2 + 121 * c3) ≤ l * 1210 :=
        Nat.mul_le_mul_left l hDle
      have hT : l * 1210 = T l - 1 := by unfold T; omega
      unfold x
      omega
    have hT1 : 1 ≤ T l := T_pos l
    unfold M C
    omega
  refine ⟨hxS, ?_⟩
  rcases Nat.lt_or_ge x (M l) with hlt | hge
  · exact Or.inl (by rwa [mult_eq l hl])
  · right
    rw [mult_eq l hl]
    intro hxm_mem
    rcases hxm_mem with hxm_rep | hxm_tail
    · rcases hxm_rep with ⟨a', r', d1, d2, d3, hds, heq'⟩
      have hr'9 : r' ≤ 9 := rep_lt_C_bound l hl heq' hxm_lt_C
      have hr'10 : r' ≤ 10 := by omega
      have hx2 : x = (54 * (a' + 1) + 65 * r') * T l +
          l * (d1 + 11 * d2 + 121 * d3) := by
        calc x = (x - M l) + M l := (Nat.sub_add_cancel hge).symm
          _ = ((54 * a' + 65 * r') * T l +
                l * (d1 + 11 * d2 + 121 * d3)) + 54 * T l := by
                rw [heq']; rfl
          _ = (54 * (a' + 1) + 65 * r') * T l +
                l * (d1 + 11 * d2 + 121 * d3) := by ring
      have hz : x = (54 * 0 + 65 * r) * T l +
          l * (c1 + 11 * c2 + 121 * c3) := by simp [x]
      have heqboth : (54 * 0 + 65 * r) * T l +
            l * (c1 + 11 * c2 + 121 * c3) =
          (54 * (a' + 1) + 65 * r') * T l +
            l * (d1 + 11 * d2 + 121 * d3) := by
        rw [← hz, ← hx2]
      have hru := rep_unique (l := l) (a := 0) (r := r)
        (c1 := c1) (c2 := c2) (c3 := c3)
        (a' := a' + 1) (r' := r') (d1 := d1) (d2 := d2) (d3 := d3)
        hl hr hr'10 hcs hds heqboth
      omega
    · omega

lemma genOf_mem (l : ℕ) (hl : 1 ≤ l) (i : Fin 4) :
    genOf l i ∈ familyS l hl ∧ 0 < genOf l i := by
  fin_cases i
  · refine ⟨Or.inl ⟨0, 1, 0, 0, 0, by simp, ?_⟩, ?_⟩
    · simp [genOf]
    · simp [genOf]; unfold T; omega
  · refine ⟨Or.inl ⟨0, 1, 1, 0, 0, by simp, ?_⟩, ?_⟩
    · simp [genOf]
    · simp [genOf]; unfold T; omega
  · refine ⟨Or.inl ⟨0, 1, 0, 1, 0, by simp, ?_⟩, ?_⟩
    · simp [genOf]; ring
    · simp [genOf]; unfold T; omega
  · refine ⟨Or.inl ⟨0, 1, 0, 0, 1, by simp, ?_⟩, ?_⟩
    · simp [genOf]; ring
    · simp [genOf]; unfold T; omega

lemma symVal_pos (l : ℕ) (r : ℕ) (hr1 : 1 ≤ r) (s : Sym (Fin 4) r) :
    0 < symVal l r s := by
  unfold symVal
  have hT : 0 < T l := T_pos l
  have hprod : 0 < 65 * r * T l := by
    have h1 : 0 < 65 * r := Nat.mul_pos (by norm_num) hr1
    exact Nat.mul_pos h1 hT
  have h2 : 0 ≤ l * (Multiset.count (1 : Fin 4) (s : Multiset (Fin 4)) +
      11 * Multiset.count (2 : Fin 4) (s : Multiset (Fin 4)) +
      121 * Multiset.count (3 : Fin 4) (s : Multiset (Fin 4))) := Nat.zero_le _
  omega

lemma symVal_mem (l : ℕ) (hl : 1 ≤ l) (r : ℕ) (s : Sym (Fin 4) r) :
    symVal l r s ∈ familyS l hl := by
  have hcs := counts3_le_sum l r s
  exact Or.inl ⟨0, r, Multiset.count (1 : Fin 4) (s : Multiset (Fin 4)),
    Multiset.count (2 : Fin 4) (s : Multiset (Fin 4)),
    Multiset.count (3 : Fin 4) (s : Multiset (Fin 4)), hcs, by simp [symVal]⟩

lemma symVal_mem_and_pos (l : ℕ) (hl : 1 ≤ l) (r : ℕ) (hr1 : 1 ≤ r) (hr : r ≤ 10)
    (s : Sym (Fin 4) r) :
    symVal l r s ∈ familyS l hl ∧ 0 < symVal l r s :=
  ⟨symVal_mem l hl r s, symVal_pos l r hr1 s⟩

lemma not_primitive_symVal_ten (l : ℕ) (hl : 1 ≤ l) (s : Sym (Fin 4) 10) :
    symVal l 10 s ∉ (familyS l hl).primitives := by
  rw [NS.mem_primitives]
  intro hprim
  obtain ⟨a, s', hs⟩ := Sym.exists_eq_cons_of_succ (s := s)
  have hdecomp : symVal l 10 s = genOf l a + symVal l 9 s' := by
    rw [hs]
    exact symVal_cons l 9 a s'
  have hg := genOf_mem l hl a
  have hs' := symVal_mem_and_pos l hl 9 (by omega) (by omega) s'
  exact hprim.2.2 (genOf l a) (symVal l 9 s') hg.1 hs'.1 hg.2 hs'.2 hdecomp



lemma I_q_upper_lt (l : ℕ) (hl : 1 ≤ l) {x : ℕ}
    (hlev : (familyS l hl).inLevel 12 x) : x < C l + M l := by
  unfold NS.inLevel at hlev
  rw [mult_eq l hl, rho_eq l hl] at hlev
  obtain ⟨-, h2⟩ := hlev
  have hC : C l = 12 * M l - R l := by unfold M R C; omega
  have h13 : (12 + 1) * M l - R l = C l + M l := by
    unfold M R C
    omega
  rwa [h13] at h2

lemma I_q_lower_ge (l : ℕ) (hl : 1 ≤ l) {x : ℕ}
    (hlev : (familyS l hl).inLevel 12 x) : C l ≤ x := by
  unfold NS.inLevel at hlev
  rw [mult_eq l hl, rho_eq l hl] at hlev
  obtain ⟨h1, -⟩ := hlev
  have hC : C l = 12 * M l - R l := by unfold M R C; omega
  rwa [hC]

lemma XqMinusP_eq_image_sym10 (l : ℕ) (hl : 1 ≤ l) :
    (familyS l hl).XqMinusP = Finset.univ.image (symVal l 10) := by
  ext x
  rw [Finset.mem_image]
  constructor
  · intro hx
    have hx' := Finset.mem_filter.mp hx
    have hxXlevel : x ∈ (familyS l hl).Xlevel (familyS l hl).q := hx'.1
    have hxnonprim : x ∉ (familyS l hl).primitives := hx'.2
    rw [q_eq l hl] at hxXlevel
    have hxap := (NS.mem_Xlevel).1 hxXlevel
    have hAp := (NS.mem_apery).1 hxap.1
    have hlev := hxap.2
    have hxS : x ∈ familyS l hl := hAp.1
    have hxpos : 0 < x := lt_of_lt_of_le (C_pos l) (I_q_lower_ge l hl hlev)
    have hxltCplusM : x < C l + M l := I_q_upper_lt l hl hlev
    -- decomposability
    have hdecomp : ∃ y z : ℕ, y ∈ familyS l hl ∧ z ∈ familyS l hl ∧
        0 < y ∧ 0 < z ∧ x = y + z := by
      by_contra hno
      apply hxnonprim
      rw [NS.mem_primitives]
      refine ⟨hxS, hxpos, ?_⟩
      intro y z hy hz hy0 hz0 hEq
      exact hno ⟨y, z, hy, hz, hy0, hz0, hEq⟩
    rcases hdecomp with ⟨y, z, hyS, hzS, hypos, hzpos, hxyz⟩
    have hyge : M l ≤ y := mem_pos_ge_M l hl hyS hypos
    have hzge : M l ≤ z := mem_pos_ge_M l hl hzS hzpos
    have hyltC : y < C l := by omega
    have hzltC : z < C l := by omega
    rcases hyS with hyrep | hytail
    · rcases hzS with hzrep | hztail
      · rcases hyrep with ⟨ay, ry, cy1, cy2, cy3, hcys, heqy⟩
        rcases hzrep with ⟨az, rz, cz1, cz2, cz3, hczs, heqz⟩
        have hry9 : ry ≤ 9 := rep_lt_C_bound l hl heqy hyltC
        have hrz9 : rz ≤ 9 := rep_lt_C_bound l hl heqz hzltC
        -- sum representation of x
        have hsumrep : Rep l (y + z) := rep_add ⟨ay, ry, cy1, cy2, cy3, hcys, heqy⟩
          ⟨az, rz, cz1, cz2, cz3, hczs, heqz⟩
        rw [← hxyz] at hsumrep
        rcases hsumrep with ⟨a, r, c1, c2, c3, hcs, heq⟩
        -- r ≤ 10 from x < 660 T
        have hxlt660 : x < 660 * T l := by
          have hC : C l = 606 * T l := rfl
          have hM : M l = 54 * T l := rfl
          omega
        have hr10 : r ≤ 10 := by
          have h1 : 65 * r ≤ 54 * a + 65 * r := by omega
          have h2 : (65 * r) * T l ≤ (54 * a + 65 * r) * T l :=
            Nat.mul_le_mul_right (T l) h1
          have h3 : 0 ≤ l * (c1 + 11 * c2 + 121 * c3) := Nat.zero_le _
          have h4 : 65 * r * T l < 660 * T l := by
            rw [heq] at hxlt660
            -- hxlt660 : (54*a+65*r)*T + l*D < 660*T
            nlinarith
          have := (Nat.mul_lt_mul_right (T_pos l)).mp (by simpa [Nat.mul_comm] using h4)
          omega
        have hdiv := div_level_rep (l := l) (n := x) (a := a) (r := r)
          (c1 := c1) (c2 := c2) (c3 := c3) hcs hr10 heq
        have hjdiv : (x + R l) / M l = 12 := by
          have := (inLevel_iff_div (familyS l hl) 12 x).1 hlev
          simpa [mult_eq l hl, rho_eq l hl] using this.symm
        have h12 : 12 = a + r + carry r := by
          rw [← hjdiv]
          simpa [carry] using hdiv
        have ha0r10 : a = 0 ∧ r = 10 := by
          -- carry values
          have hcarry_le : carry r ≤ 2 := by
            interval_cases r <;> simp [carry] at hr10 ⊢
          have hrge : 10 ≤ r := by
            by_contra hlt
            have hr9 : r ≤ 9 := by omega
            have : 1 ≤ a := by
              have hc := carry_le_two hr9
              omega
            -- x - M ∈ S contradicts hAp
            have hxge : M l ≤ x := by
              rw [heq]
              unfold M
              have hcoef : 54 ≤ 54 * a + 65 * r := by omega
              have h1 := Nat.mul_le_mul_right (T l) hcoef
              have h2 : 0 ≤ l * (c1 + 11 * c2 + 121 * c3) := Nat.zero_le _
              nlinarith
            have hxm_rep : Rep l (x - M l) := by
              refine ⟨a - 1, r, c1, c2, c3, hcs, ?_⟩
              have hcoef : 54 * (a - 1) + 65 * r + 54 = 54 * a + 65 * r := by omega
              have hsum : (54 * (a - 1) + 65 * r) * T l +
                  l * (c1 + 11 * c2 + 121 * c3) + M l = x := by
                rw [heq]
                unfold M
                calc (54 * (a - 1) + 65 * r) * T l +
                      l * (c1 + 11 * c2 + 121 * c3) + 54 * T l
                    = ((54 * (a - 1) + 65 * r) + 54) * T l +
                      l * (c1 + 11 * c2 + 121 * c3) := by ring
                  _ = (54 * a + 65 * r) * T l +
                      l * (c1 + 11 * c2 + 121 * c3) := by rw [hcoef]
              exact (Nat.sub_eq_iff_eq_add' hxge).2 (by rw [Nat.add_comm]; exact hsum.symm)
            have hxm_mem : x - M l ∈ familyS l hl := Or.inl hxm_rep
            rcases hAp.2 with hltM | hnot
            · rw [mult_eq l hl] at hltM
              omega
            · rw [mult_eq l hl] at hnot
              exact hnot hxm_mem
          have hr10' : r = 10 := by omega
          subst hr10'
          simp [carry] at h12
          omega
        rcases ha0r10 with ⟨rfl, rfl⟩
        refine ⟨mkSym 10 c1 c2 c3 hcs, Finset.mem_univ _, ?_⟩
        rw [symVal_mkSym]
        simpa using heq.symm
      · omega
    · omega
  · rintro ⟨s, -, rfl⟩
    -- show symVal l 10 s ∈ XqMinusP
    have hq := q_eq l hl
    unfold NS.XqMinusP
    rw [q_eq l hl]
    rw [Finset.mem_filter]
    constructor
    · apply (NS.mem_Xlevel).2
      constructor
      · apply (NS.mem_apery).2
        have hcs := counts3_le_sum l 10 s
        have hxeq : symVal l 10 s = 65 * 10 * T l +
            l * (Multiset.count (1 : Fin 4) (s : Multiset (Fin 4)) +
              11 * Multiset.count (2 : Fin 4) (s : Multiset (Fin 4)) +
              121 * Multiset.count (3 : Fin 4) (s : Multiset (Fin 4))) := by
          simp [symVal]
        rw [hxeq]
        exact isApery_of_digits l hl (r := 10) (by omega) hcs
      · -- inLevel 12
        rw [inLevel_iff_div]
        rw [mult_eq l hl, rho_eq l hl]
        have hcs := counts3_le_sum l 10 s
        have hxeq : symVal l 10 s = (54 * 0 + 65 * 10) * T l +
            l * (Multiset.count (1 : Fin 4) (s : Multiset (Fin 4)) +
              11 * Multiset.count (2 : Fin 4) (s : Multiset (Fin 4)) +
              121 * Multiset.count (3 : Fin 4) (s : Multiset (Fin 4))) := by
          simp [symVal]
        rw [hxeq]
        have hdiv := div_level_rep (l := l) (n := (54 * 0 + 65 * 10) * T l +
            l * (Multiset.count (1 : Fin 4) (s : Multiset (Fin 4)) +
              11 * Multiset.count (2 : Fin 4) (s : Multiset (Fin 4)) +
              121 * Multiset.count (3 : Fin 4) (s : Multiset (Fin 4))))
          (a := 0) (r := 10)
          (c1 := Multiset.count (1 : Fin 4) (s : Multiset (Fin 4)))
          (c2 := Multiset.count (2 : Fin 4) (s : Multiset (Fin 4)))
          (c3 := Multiset.count (3 : Fin 4) (s : Multiset (Fin 4))) hcs (by omega) rfl
        rw [hdiv]
    · exact not_primitive_symVal_ten l hl s

lemma XqMinusP_card (l : ℕ) (hl : 1 ≤ l) :
    (familyS l hl).XqMinusP.card = 286 := by
  rw [XqMinusP_eq_image_sym10 l hl]
  rw [Finset.card_image_of_injective _ (symVal_injective l 10 (by omega) hl)]
  rw [Finset.card_univ, Sym.card_sym_eq_choose]
  have h4 : Fintype.card (Fin 4) = 4 := by simp
  rw [h4]
  decide





lemma Xlevel_card_0 (l : ℕ) (hl : 1 ≤ l) : ((familyS l hl).Xlevel 0).card = 1 := by
  have := Xlevel_card_eq_choose l hl (j := 0) (r := 0) (by omega) (by simp [carry])
  rw [this]
  decide

lemma Xlevel_card_1 (l : ℕ) (hl : 1 ≤ l) : ((familyS l hl).Xlevel 1).card = 4 := by
  have := Xlevel_card_eq_choose l hl (j := 1) (r := 1) (by omega) (by simp [carry])
  rw [this]
  decide

lemma Xlevel_card_2 (l : ℕ) (hl : 1 ≤ l) : ((familyS l hl).Xlevel 2).card = 0 := by
  rw [Xlevel_empty_of_no_r l hl (j := 2) (by omega) (by
    intro r hr; interval_cases r <;> simp [carry])]
  simp

lemma Xlevel_card_3 (l : ℕ) (hl : 1 ≤ l) : ((familyS l hl).Xlevel 3).card = 10 := by
  have := Xlevel_card_eq_choose l hl (j := 3) (r := 2) (by omega) (by simp [carry])
  rw [this]
  decide

lemma Xlevel_card_4 (l : ℕ) (hl : 1 ≤ l) : ((familyS l hl).Xlevel 4).card = 20 := by
  have := Xlevel_card_eq_choose l hl (j := 4) (r := 3) (by omega) (by simp [carry])
  rw [this]
  decide

lemma Xlevel_card_5 (l : ℕ) (hl : 1 ≤ l) : ((familyS l hl).Xlevel 5).card = 35 := by
  have := Xlevel_card_eq_choose l hl (j := 5) (r := 4) (by omega) (by simp [carry])
  rw [this]
  decide

lemma Xlevel_card_6 (l : ℕ) (hl : 1 ≤ l) : ((familyS l hl).Xlevel 6).card = 56 := by
  have := Xlevel_card_eq_choose l hl (j := 6) (r := 5) (by omega) (by simp [carry])
  rw [this]
  decide

lemma Xlevel_card_7 (l : ℕ) (hl : 1 ≤ l) : ((familyS l hl).Xlevel 7).card = 0 := by
  rw [Xlevel_empty_of_no_r l hl (j := 7) (by omega) (by
    intro r hr; interval_cases r <;> simp [carry])]
  simp

lemma Xlevel_card_8 (l : ℕ) (hl : 1 ≤ l) : ((familyS l hl).Xlevel 8).card = 84 := by
  have := Xlevel_card_eq_choose l hl (j := 8) (r := 6) (by omega) (by simp [carry])
  rw [this]
  decide

lemma Xlevel_card_9 (l : ℕ) (hl : 1 ≤ l) : ((familyS l hl).Xlevel 9).card = 120 := by
  have := Xlevel_card_eq_choose l hl (j := 9) (r := 7) (by omega) (by simp [carry])
  rw [this]
  decide

lemma Xlevel_card_10 (l : ℕ) (hl : 1 ≤ l) : ((familyS l hl).Xlevel 10).card = 165 := by
  have := Xlevel_card_eq_choose l hl (j := 10) (r := 8) (by omega) (by simp [carry])
  rw [this]
  decide

lemma Xlevel_card_11 (l : ℕ) (hl : 1 ≤ l) : ((familyS l hl).Xlevel 11).card = 220 := by
  have := Xlevel_card_eq_choose l hl (j := 11) (r := 9) (by omega) (by simp [carry])
  rw [this]
  decide



lemma rest_pos (l : ℕ) {n d : ℕ} (hn : 1 ≤ n) :
    0 < 65 * n * T l + l * d := by
  have hT := T_pos l
  have h1 : 0 < 65 * n := Nat.mul_pos (by norm_num) hn
  have h2 : 0 < 65 * n * T l := Nat.mul_pos h1 hT
  have h3 : 0 ≤ l * d := Nat.zero_le _
  omega

/-- Any canonical rep with at least two positive generator terms is decomposable. -/
lemma rep_decomp_two (l : ℕ) (hl : 1 ≤ l) {a r c1 c2 c3 : ℕ}
    (hcs : c1 + c2 + c3 ≤ r) (htwo : 2 ≤ a + r) :
    let x := (54 * a + 65 * r) * T l + l * (c1 + 11 * c2 + 121 * c3)
    ∃ y z : ℕ, y ∈ familyS l hl ∧ z ∈ familyS l hl ∧ 0 < y ∧ 0 < z ∧ x = y + z := by
  intro x
  by_cases ha : 1 ≤ a
  · refine ⟨M l, (54 * (a - 1) + 65 * r) * T l +
        l * (c1 + 11 * c2 + 121 * c3), Or.inl (rep_M l),
      Or.inl ⟨a - 1, r, c1, c2, c3, hcs, rfl⟩, M_pos l, ?_, ?_⟩
    · have hc : 0 < 54 * (a - 1) + 65 * r := by omega
      have h1 : 0 < (54 * (a - 1) + 65 * r) * T l := Nat.mul_pos hc (T_pos l)
      have h2 : 0 ≤ l * (c1 + 11 * c2 + 121 * c3) := Nat.zero_le _
      omega
    · unfold M
      change (54 * a + 65 * r) * T l + l * (c1 + 11 * c2 + 121 * c3) =
        54 * T l + ((54 * (a - 1) + 65 * r) * T l + l * (c1 + 11 * c2 + 121 * c3))
      have hcoef : 54 * a + 65 * r = 54 + (54 * (a - 1) + 65 * r) := by omega
      rw [hcoef]
      ring
  · have ha0 : a = 0 := by omega
    subst ha0
    have hr2 : 2 ≤ r := by omega
    have hx : x = 65 * r * T l + l * (c1 + 11 * c2 + 121 * c3) := by simp [x]
    by_cases hc0 : 0 < r - (c1 + c2 + c3)
    · refine ⟨65 * T l, (0 + 65 * (r - 1)) * T l +
          l * (c1 + 11 * c2 + 121 * c3),
        Or.inl ⟨0, 1, 0, 0, 0, by simp, by simp⟩,
        Or.inl ⟨0, r - 1, c1, c2, c3, by omega, by simp⟩,
        by have := T_pos l; nlinarith, ?_, ?_⟩
      · simpa using rest_pos l (d := c1 + 11 * c2 + 121 * c3) (n := r - 1) (by omega)
      · rw [hx]
        have hcoef : 65 * r = 65 * (r - 1) + 65 := by omega
        rw [hcoef]
        ring
    · have hc0eq : r - (c1 + c2 + c3) = 0 := by omega
      by_cases hc1 : 0 < c1
      · set d1 := c1 - 1 with hd1
        have hc1eq : c1 = 1 + d1 := by omega
        refine ⟨65 * T l + l, (0 + 65 * (r - 1)) * T l +
              l * (d1 + 11 * c2 + 121 * c3),
            Or.inl ⟨0, 1, 1, 0, 0, by simp, by simp⟩,
            Or.inl ⟨0, r - 1, d1, c2, c3, by omega, by simp⟩, ?_, ?_, ?_⟩
        · have := T_pos l; nlinarith
        · simpa using rest_pos l (d := d1 + 11 * c2 + 121 * c3) (n := r - 1) (by omega)
        · rw [hx]
          have hcoef : 65 * r = 65 * (r - 1) + 65 := by omega
          rw [hcoef, hc1eq]
          ring
      · by_cases hc2 : 0 < c2
        · set d2 := c2 - 1 with hd2
          have hc2eq : c2 = 1 + d2 := by omega
          refine ⟨65 * T l + 11 * l, (0 + 65 * (r - 1)) * T l +
                l * (c1 + 11 * d2 + 121 * c3),
              Or.inl ⟨0, 1, 0, 1, 0, by simp, by simp; ring⟩,
              Or.inl ⟨0, r - 1, c1, d2, c3, by omega, by simp⟩, ?_, ?_, ?_⟩
          · have := T_pos l; nlinarith
          · simpa using rest_pos l (d := c1 + 11 * d2 + 121 * c3) (n := r - 1) (by omega)
          · rw [hx]
            have hcoef : 65 * r = 65 * (r - 1) + 65 := by omega
            rw [hcoef, hc2eq]
            ring
        · have hc3 : 0 < c3 := by omega
          set d3 := c3 - 1 with hd3
          have hc3eq : c3 = 1 + d3 := by omega
          refine ⟨65 * T l + 121 * l, (0 + 65 * (r - 1)) * T l +
                l * (c1 + 11 * c2 + 121 * d3),
              Or.inl ⟨0, 1, 0, 0, 1, by simp, by simp; ring⟩,
              Or.inl ⟨0, r - 1, c1, c2, d3, by omega, by simp⟩, ?_, ?_, ?_⟩
          · have := T_pos l; nlinarith
          · simpa using rest_pos l (d := c1 + 11 * c2 + 121 * d3) (n := r - 1) (by omega)
          · rw [hx]
            have hcoef : 65 * r = 65 * (r - 1) + 65 := by omega
            rw [hcoef, hc3eq]
            ring



lemma Pleft_subset (l : ℕ) (hl : 1 ≤ l) {x : ℕ}
    (hx : x ∈ (familyS l hl).Pleft) :
    x = M l ∨ x ∈ (familyS l hl).Xlevel 1 := by
  have hx' := (NS.mem_Pleft).1 hx
  rcases hx' with ⟨hprim_mem, hltC⟩
  rw [conductor_eq l hl] at hltC
  have hprim := (NS.mem_primitives).1 hprim_mem
  have hxS : x ∈ familyS l hl := hprim.1
  have hxpos : 0 < x := hprim.2.1
  rcases hxS with hrep | htail
  · rcases hrep with ⟨a, r, c1, c2, c3, hcs, heq⟩
    have hpos_ar : 0 < a + r := by
      by_contra h0
      have ha0 : a = 0 := by omega
      have hr0 : r = 0 := by omega
      subst ha0; subst hr0
      have hsum0 : c1 + c2 + c3 = 0 := by omega
      have hc1 : c1 = 0 := by omega
      have hc2 : c2 = 0 := by omega
      have hc3 : c3 = 0 := by omega
      subst hc1; subst hc2; subst hc3
      simp at heq
      omega
    have har1 : a + r = 1 := by
      by_contra hne
      have htwo : 2 ≤ a + r := by omega
      obtain ⟨y, z, hyS, hzS, hypos, hzpos, hxyz⟩ :=
        rep_decomp_two l hl (a := a) (r := r) (c1 := c1) (c2 := c2) (c3 := c3) hcs htwo
      exact hprim.2.2 y z hyS hzS hypos hzpos (by rw [heq]; exact hxyz)
    have hcases : (a = 1 ∧ r = 0) ∨ (a = 0 ∧ r = 1) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left
      have hsum0 : c1 + c2 + c3 = 0 := by omega
      have hc1 : c1 = 0 := by omega
      have hc2 : c2 = 0 := by omega
      have hc3 : c3 = 0 := by omega
      subst hc1; subst hc2; subst hc3
      simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero, Nat.zero_mul] at heq
      simpa [M] using heq
    · right
      apply (mem_Xlevel_iff_rep_zero l hl 1 x (by omega)).2
      refine ⟨1, c1, c2, c3, hcs, by omega, by simp [carry], ?_⟩
      simpa using heq
  · omega

lemma M_mem_Pleft (l : ℕ) (hl : 1 ≤ l) : M l ∈ (familyS l hl).Pleft := by
  rw [NS.mem_Pleft]
  refine ⟨?_, ?_⟩
  · rw [NS.mem_primitives]
    refine ⟨Or.inl (rep_M l), M_pos l, ?_⟩
    intro y z hy hz hypos hzpos hEq
    have hyge := mem_pos_ge_M l hl hy hypos
    have hzge := mem_pos_ge_M l hl hz hzpos
    omega
  · rw [conductor_eq l hl]
    unfold M C
    have hT := T_pos l
    nlinarith

lemma Xlevel_one_subset_Pleft (l : ℕ) (hl : 1 ≤ l) {x : ℕ}
    (hx : x ∈ (familyS l hl).Xlevel 1) : x ∈ (familyS l hl).Pleft := by
  have hrep := (mem_Xlevel_iff_rep_zero l hl 1 x (by omega)).1 hx
  rcases hrep with ⟨r, c1, c2, c3, hcs, hr9, hj, hxeq⟩
  have hr1 : r = 1 := by
    interval_cases r <;> simp [carry] at hj <;> omega
  subst hr1
  rw [NS.mem_Pleft]
  refine ⟨?_, ?_⟩
  · rw [NS.mem_primitives]
    have hxS : x ∈ familyS l hl := Or.inl ⟨0, 1, c1, c2, c3, hcs, by simpa using hxeq⟩
    have hxpos : 0 < x := by
      rw [hxeq]
      have hT := T_pos l
      have h1 : 0 < 65 * T l := Nat.mul_pos (by norm_num) hT
      have h2 : 0 ≤ l * (c1 + 11 * c2 + 121 * c3) := Nat.zero_le _
      omega
    refine ⟨hxS, hxpos, ?_⟩
    intro y z hy hz hypos hzpos hEq
    have hyge := mem_pos_ge_M l hl hy hypos
    have hzge := mem_pos_ge_M l hl hz hzpos
    -- x < 2 M
    have hxlt : x < 2 * M l := by
      rw [hxeq]
      have hT : T l = 1210 * l + 1 := rfl
      have hD : c1 + 11 * c2 + 121 * c3 ≤ 121 := by
        have : c1 + 11 * c2 + 121 * c3 ≤ 121 * (c1 + c2 + c3) := by nlinarith
        omega
      unfold M
      have hDl : l * (c1 + 11 * c2 + 121 * c3) ≤ l * 121 :=
        Nat.mul_le_mul_left l hD
      have hTpos := T_pos l
      omega
    omega
  · rw [hxeq, conductor_eq l hl]
    unfold C
    have hT : 0 < T l := T_pos l
    have hD : c1 + 11 * c2 + 121 * c3 ≤ 121 := by
      have : c1 + 11 * c2 + 121 * c3 ≤ 121 * (c1 + c2 + c3) := by nlinarith
      omega
    have hDl : l * (c1 + 11 * c2 + 121 * c3) ≤ l * 121 :=
      Nat.mul_le_mul_left l hD
    rw [show T l = 1210 * l + 1 from rfl] at hT ⊢
    nlinarith

lemma Pleft_eq_insert (l : ℕ) (hl : 1 ≤ l) :
    (familyS l hl).Pleft = insert (M l) ((familyS l hl).Xlevel 1) := by
  ext x
  constructor
  · intro hx
    rcases Pleft_subset l hl hx with rfl | hx1
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem hx1
  · intro hx
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · exact M_mem_Pleft l hl
    · exact Xlevel_one_subset_Pleft l hl hx1

lemma M_not_mem_Xlevel_one (l : ℕ) (hl : 1 ≤ l) :
    M l ∉ (familyS l hl).Xlevel 1 := by
  intro h
  have hmem := (NS.mem_Xlevel).1 h
  have hap := (NS.mem_apery).1 hmem.1
  rcases hap.2 with hlt | hnot
  · rw [mult_eq l hl] at hlt
    exact Nat.lt_irrefl _ hlt
  · rw [mult_eq l hl, Nat.sub_self] at hnot
    exact hnot (Or.inl (rep_zero l))

lemma Pleft_card (l : ℕ) (hl : 1 ≤ l) : (familyS l hl).Pleft.card = 5 := by
  rw [Pleft_eq_insert l hl, Finset.card_insert_of_notMem (M_not_mem_Xlevel_one l hl),
    Xlevel_card_1 l hl]

lemma Pleft_eq_firstLevelPrims (l : ℕ) (hl : 1 ≤ l) :
    (familyS l hl).Pleft = Section5.firstLevelPrims (familyS l hl) := by
  unfold Section5.firstLevelPrims
  rw [mult_eq l hl]
  exact Pleft_eq_insert l hl

lemma alpha_eq_Xlevel_card (l : ℕ) (hl : 1 ≤ l) {i : ℕ} (hi : i < 12) :
    (familyS l hl).alpha i = ((familyS l hl).Xlevel i).card := by
  unfold NS.alpha
  rw [if_pos]
  rw [q_eq l hl]
  exact hi

lemma alpha_12_eq (l : ℕ) (hl : 1 ≤ l) :
    (familyS l hl).alpha 12 = (familyS l hl).XqMinusP.card := by
  unfold NS.alpha
  rw [if_neg (by rw [q_eq l hl]; omega), if_pos (by rw [q_eq l hl])]

lemma alpha_values (l : ℕ) (hl : 1 ≤ l) :
    (familyS l hl).alpha 0 = 1 ∧ (familyS l hl).alpha 1 = 4 ∧
    (familyS l hl).alpha 2 = 0 ∧ (familyS l hl).alpha 3 = 10 ∧
    (familyS l hl).alpha 4 = 20 ∧ (familyS l hl).alpha 5 = 35 ∧
    (familyS l hl).alpha 6 = 56 ∧ (familyS l hl).alpha 7 = 0 ∧
    (familyS l hl).alpha 8 = 84 ∧ (familyS l hl).alpha 9 = 120 ∧
    (familyS l hl).alpha 10 = 165 ∧ (familyS l hl).alpha 11 = 220 ∧
    (familyS l hl).alpha 12 = 286 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [alpha_eq_Xlevel_card l hl (by omega), Xlevel_card_0 l hl]
  · rw [alpha_eq_Xlevel_card l hl (by omega), Xlevel_card_1 l hl]
  · rw [alpha_eq_Xlevel_card l hl (by omega), Xlevel_card_2 l hl]
  · rw [alpha_eq_Xlevel_card l hl (by omega), Xlevel_card_3 l hl]
  · rw [alpha_eq_Xlevel_card l hl (by omega), Xlevel_card_4 l hl]
  · rw [alpha_eq_Xlevel_card l hl (by omega), Xlevel_card_5 l hl]
  · rw [alpha_eq_Xlevel_card l hl (by omega), Xlevel_card_6 l hl]
  · rw [alpha_eq_Xlevel_card l hl (by omega), Xlevel_card_7 l hl]
  · rw [alpha_eq_Xlevel_card l hl (by omega), Xlevel_card_8 l hl]
  · rw [alpha_eq_Xlevel_card l hl (by omega), Xlevel_card_9 l hl]
  · rw [alpha_eq_Xlevel_card l hl (by omega), Xlevel_card_10 l hl]
  · rw [alpha_eq_Xlevel_card l hl (by omega), Xlevel_card_11 l hl]
  · rw [alpha_12_eq l hl, XqMinusP_card l hl]



lemma Phi_12_5 : NumericalSemigroup.FinalConditional.Phi 12 5 = -1340 := by
  unfold NumericalSemigroup.FinalConditional.Phi
  decide

lemma W0_sub_rho_eq (l : ℕ) (hl : 1 ≤ l) :
    (familyS l hl).W0 - ((familyS l hl).rho : ℤ) = -1347 := by
  have hq2 : 2 ≤ (familyS l hl).q := by rw [q_eq l hl]; omega
  have hband := N2Assembly.concentrated_W0_sub_rho (familyS l hl) hq2
    (Pleft_eq_firstLevelPrims l hl)
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := alpha_values l hl
  rw [q_eq l hl, Pleft_card l hl] at hband
  have hsum : (∑ j ∈ Finset.Icc (2 : ℕ) (12 - 1),
      ((((5 : ℕ) : ℤ) * (((12 : ℕ) : ℤ) - ((j : ℕ) : ℤ)) - ((12 : ℕ) : ℤ)) *
        ((familyS l hl).alpha j : ℤ))) = 1865 := by
    have hI : Finset.Icc (2 : ℕ) (12 - 1) = (Finset.range 12).filter (fun j => 2 ≤ j) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]; omega
    rw [hI, Finset.sum_filter]
    simp [Finset.sum_range_succ, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
  rw [hsum, show (familyS l hl).alpha 12 = 286 from h12] at hband
  norm_num at hband
  exact hband

theorem family_counterexample (l : ℕ) (hl : 1 ≤ l) :
    (familyS l hl).q = 12 ∧ (familyS l hl).rho = R l ∧
    (familyS l hl).Pleft.card = 5 ∧
    (familyS l hl).Pleft = Section5.firstLevelPrims (familyS l hl) ∧
    (familyS l hl).W0 - ((familyS l hl).rho : ℤ) = -1347 ∧
    (familyS l hl).W0 - ((familyS l hl).rho : ℤ) <
      NumericalSemigroup.FinalConditional.Phi 12 5 := by
  refine ⟨q_eq l hl, rho_eq l hl, Pleft_card l hl, Pleft_eq_firstLevelPrims l hl,
    W0_sub_rho_eq l hl, ?_⟩
  rw [W0_sub_rho_eq l hl, Phi_12_5]
  norm_num

#print axioms family_counterexample
#print axioms W0_sub_rho_eq
#print axioms Phi_12_5



/-- The explicit defect of the family: `W₀ - ρ - Φ₁₂(5) = -7`. -/
theorem family_defect (l : ℕ) (hl : 1 ≤ l) :
    (familyS l hl).W0 - ((familyS l hl).rho : ℤ) -
      NumericalSemigroup.FinalConditional.Phi 12 5 = -7 := by
  rw [W0_sub_rho_eq l hl, Phi_12_5]
  norm_num

/-- The concentrated `Φ_q(n)` Key Lemma at `(q,n) = (12,5)` is false. -/
theorem concentrated_phi_key_lemma_false_q12_n5 :
    ¬ (∀ S : NS, S.q = 12 → S.Pleft.card = 5 →
        S.Pleft = Section5.firstLevelPrims S →
        NumericalSemigroup.FinalConditional.Phi 12 5 ≤ S.W0 - (S.rho : ℤ)) := by
  intro h
  have hl : 1 ≤ 1 := by norm_num
  have hc := h (familyS 1 hl) (q_eq 1 hl) (Pleft_card 1 hl)
    (Pleft_eq_firstLevelPrims 1 hl)
  have hw := W0_sub_rho_eq 1 hl
  rw [hw, Phi_12_5] at hc
  norm_num at hc

#print axioms family_defect
#print axioms concentrated_phi_key_lemma_false_q12_n5


/-- The sequence `n ↦ S_{n+1}` of counterexamples is injective. -/
def familySeq (n : ℕ) : NS := familyS (n + 1) (by omega)

lemma familySeq_injective : Function.Injective familySeq := by
  intro n m h
  have hmult := congrArg (fun S : NS => S.mult) h
  have h1 : (familySeq n).mult = M (n + 1) := mult_eq (n + 1) (by omega)
  have h2 : (familySeq m).mult = M (m + 1) := mult_eq (m + 1) (by omega)
  rw [h1, h2] at hmult
  unfold M T at hmult
  omega

/-- Infinitely many numerical semigroups violate the concentrated `Φ_q(n)` bound at `(12,5)`. -/
theorem infinitely_many_counterexamples :
    Set.Infinite { S : NS | S.q = 12 ∧ S.Pleft.card = 5 ∧
      S.Pleft = Section5.firstLevelPrims S ∧
      S.W0 - (S.rho : ℤ) < NumericalSemigroup.FinalConditional.Phi 12 5 } := by
  refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective familySeq_injective)
  intro S hS
  rcases hS with ⟨n, rfl⟩
  have h := family_counterexample (n + 1) (by omega)
  exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2⟩

#print axioms infinitely_many_counterexamples


lemma L_card_eq_2133 (l : ℕ) (hl : 1 ≤ l) : (familyS l hl).L.card = 2133 := by
  have hL := N2Assembly.L_card_eq_sum_alpha (familyS l hl) (by rw [q_eq l hl]; omega)
  rw [q_eq l hl] at hL
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := alpha_values l hl
  rw [hL]
  simp [Finset.sum_range_succ, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

lemma dq_eq_1001 (l : ℕ) (hl : 1 ≤ l) : (familyS l hl).dq = 1001 := by
  have hdq := N2Assembly.dq_eq_sum_alpha (familyS l hl) (by rw [q_eq l hl]; omega)
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := alpha_values l hl
  rw [hdq, q_eq l hl]
  simp [Finset.sum_range_succ, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]

lemma W_pos (l : ℕ) (hl : 1 ≤ l) : 0 < (familyS l hl).W := by
  have hq12 := q_eq l hl
  have hL := L_card_eq_2133 l hl
  have hdq := dq_eq_1001 l hl
  have hp := (familyS l hl).p_q_add_dq
  rw [hq12, hdq] at hp
  have hpval : (familyS l hl).p 12 = 54 * T l - 1001 := by
    rw [mult_eq l hl] at hp
    unfold M at hp
    omega
  have he := (familyS l hl).embeddingDim_eq_Pleft_add_pq
  rw [hq12, Pleft_card l hl, hpval] at he
  unfold NS.W
  rw [he, hL, conductor_eq l hl]
  unfold C
  have hTge : 1211 ≤ T l := by unfold T; omega
  have hbig : 1001 ≤ 54 * T l := by nlinarith
  have hcast : ((5 + (54 * T l - 1001) : ℕ) : ℤ) = 54 * (T l : ℤ) - 996 := by
    rw [Nat.cast_add, Nat.cast_sub hbig]
    push_cast
    ring
  rw [hcast]
  push_cast
  have hTZ : (1211 : ℤ) ≤ (T l : ℤ) := by exact_mod_cast hTge
  nlinarith


#print axioms W_pos
#print axioms L_card_eq_2133

end NumericalSemigroup.FamilyQ12N5
