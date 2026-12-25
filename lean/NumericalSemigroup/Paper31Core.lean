import NumericalSemigroup.Basic

/-!
# Paper 31 core: notation, formal rows, recalled inputs, helper lemmas

This module implements `def:notation`, `def:formal-row` and the four recalled
source statements (`rec:source-remark`, `rec:kliem`, `rec:eliahou`,
`rec:svoray`) as explicit named predicates (never axioms), together with the
basic numerical-semigroup helper lemmas shared by the other Paper 31 modules.

The paper is `papers/wilf-universal-genus.tex` (slug `wilf-universal-genus`,
v2, 2026-12-24).  The base layer is `NumericalSemigroup.NS` (`Basic.lean`).
-/

namespace NumericalSemigroup
namespace Paper31

open scoped BigOperators

/-! ## `def:notation`: numerical-semigroup invariants -/

/-- `m(S)`: multiplicity. -/
noncomputable abbrev m (S : NS) : ℕ := S.mult
/-- `F(S)`: Frobenius number. -/
noncomputable abbrev F (S : NS) : ℕ := S.frob
/-- `c = F(S) + 1`: conductor. -/
noncomputable abbrev c (S : NS) : ℕ := S.conductor
/-- `L = S ∩ [0, c)`: the left part. -/
noncomputable abbrev L (S : NS) : Finset ℕ := S.L
/-- `ℓ = |L|`. -/
noncomputable abbrev ell (S : NS) : ℕ := S.L.card
/-- `P`: the minimal generating set (positive primitive elements). -/
noncomputable abbrev P (S : NS) : Finset ℕ := S.primitives
/-- `e = |P|`: embedding dimension. -/
noncomputable abbrev e (S : NS) : ℕ := S.embeddingDim
/-- `n = |P ∩ L|`: number of primitives below the conductor. -/
noncomputable abbrev n (S : NS) : ℕ := S.Pleft.card
/-- `g`: genus. -/
noncomputable abbrev g (S : NS) : ℕ := S.genus
/-- `q = ⌈c/m⌉`: depth. -/
noncomputable abbrev q (S : NS) : ℕ := S.q
/-- `ρ = q m - c`. -/
noncomputable abbrev rho (S : NS) : ℕ := S.rho
/-- `p_j = |P ∩ I_j|` (profile entry). -/
noncomputable abbrev p (S : NS) (j : ℕ) : ℕ := S.p j
/-- `p_q = |P ∩ [c, c+m)|`. -/
noncomputable abbrev p_q (S : NS) : ℕ := S.p S.q
/-- `d_q = m - p_q`. -/
noncomputable abbrev d_q (S : NS) : ℕ := S.dq
/-- `W(S) = e ℓ - c`, as an integer. -/
noncomputable abbrev W (S : NS) : ℤ := S.W
/-- `W_0(S) = n ℓ - q d_q + ρ`, as an integer. -/
noncomputable abbrev W0 (S : NS) : ℤ := S.W0

@[simp] lemma m_eq (S : NS) : m S = S.mult := rfl
@[simp] lemma F_eq (S : NS) : F S = S.frob := rfl
@[simp] lemma c_eq (S : NS) : c S = S.conductor := rfl
@[simp] lemma L_eq (S : NS) : L S = S.L := rfl
@[simp] lemma ell_eq (S : NS) : ell S = S.L.card := rfl
@[simp] lemma P_eq (S : NS) : P S = S.primitives := rfl
@[simp] lemma e_eq (S : NS) : e S = S.embeddingDim := rfl
@[simp] lemma n_eq (S : NS) : n S = S.Pleft.card := rfl
@[simp] lemma g_eq (S : NS) : g S = S.genus := rfl
@[simp] lemma q_eq (S : NS) : q S = S.q := rfl
@[simp] lemma rho_eq (S : NS) : rho S = S.rho := rfl
@[simp] lemma p_eq (S : NS) (j : ℕ) : p S j = S.p j := rfl
@[simp] lemma p_q_eq (S : NS) : p_q S = S.p S.q := rfl
@[simp] lemma d_q_eq (S : NS) : d_q S = S.dq := rfl
@[simp] lemma W_eq (S : NS) : W S = S.W := rfl
@[simp] lemma W0_eq (S : NS) : W0 S = S.W0 := rfl

/-! ## Basic numerical-semigroup helper lemmas -/

/-- Every numerical semigroup has multiplicity at least `2`. -/
theorem two_le_mult (S : NS) : 2 ≤ S.mult := by
  have hpos : 0 < S.mult := S.mult_pos
  by_contra h
  have h1 : S.mult = 1 := by omega
  rcases S.exists_gap with ⟨x, hx⟩
  have hmem : x ∈ S := by
    have h := S.mul_mult_mem x
    simpa [h1] using h
  exact hx hmem

/-- The multiplicity is a primitive element. -/
theorem mult_isPrimitive (S : NS) : S.IsPrimitive S.mult := by
  refine ⟨S.mult_mem, S.mult_pos, ?_⟩
  intro y z hy hz hypos hzpos heq
  have h1 : S.mult ≤ y := S.mult_le hy hypos
  have h2 : S.mult ≤ z := S.mult_le hz hzpos
  omega

/-- The multiplicity belongs to the primitive set. -/
theorem mult_mem_primitives (S : NS) : S.mult ∈ S.primitives :=
  (S.mem_primitives).2 (mult_isPrimitive S)

/-- The embedding dimension is at least `1`. -/
theorem one_le_embeddingDim (S : NS) : 1 ≤ S.embeddingDim := by
  have h : S.primitives.Nonempty := ⟨S.mult, mult_mem_primitives S⟩
  have hpos : 0 < S.embeddingDim := by
    unfold NS.embeddingDim
    exact Finset.card_pos.mpr h
  omega

/-- `S.L` and the gap set are disjoint. -/
theorem disjoint_L_gaps (S : NS) : Disjoint S.L S.gapsFinset := by
  rw [Finset.disjoint_left]
  intro x hxL hxg
  exact (S.mem_gapsFinset).1 hxg ((S.mem_L).1 hxL).1

/-- `[0, c)` is the disjoint union of `L` and the gap set. -/
theorem range_conductor_eq_L_union_gaps (S : NS) :
    Finset.range S.conductor = S.L ∪ S.gapsFinset := by
  ext x
  simp only [Finset.mem_range, Finset.mem_union, NS.mem_L, NS.mem_gapsFinset]
  constructor
  · intro hx
    by_cases h : x ∈ S
    · exact Or.inl ⟨h, hx⟩
    · exact Or.inr h
  · rintro (⟨h, hx⟩ | h)
    · exact hx
    · by_contra hge
      exact h (S.mem_of_conductor_le (Nat.le_of_not_gt hge))

/-- `g + ℓ = c`: genus plus left-part cardinality equals the conductor. -/
theorem genus_add_ell (S : NS) : S.genus + S.L.card = S.conductor := by
  have hcard := Finset.card_union_of_disjoint (disjoint_L_gaps S)
  rw [← range_conductor_eq_L_union_gaps S, Finset.card_range] at hcard
  unfold NS.genus
  omega

/-- `g = c - ℓ`. -/
theorem genus_eq_conductor_sub_ell (S : NS) : S.genus = S.conductor - S.L.card := by
  have h := genus_add_ell S
  omega

/-- `ℓ = c - g`. -/
theorem ell_eq_conductor_sub_genus (S : NS) : S.L.card = S.conductor - S.genus := by
  have h := genus_add_ell S
  omega

/-- Every positive element of `S` is a multiple of `m` if the only primitive
element is `m`. -/
private lemma exists_multiple_of_primitives_singleton
    (S : NS) (hprim : ∀ x ∈ S.primitives, x = S.mult) :
    ∀ x : ℕ, x ∈ S → x ≠ 0 → ∃ k : ℕ, x = k * S.mult := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hx hx0
    by_cases hpx : S.IsPrimitive x
    · refine ⟨1, ?_⟩
      rw [hprim x ((S.mem_primitives).2 hpx), Nat.one_mul]
    · have hex : ∃ y z : ℕ,
          y ∈ S ∧ z ∈ S ∧ 0 < y ∧ 0 < z ∧ x = y + z := by
        by_contra h
        apply hpx
        refine ⟨hx, Nat.pos_of_ne_zero hx0, ?_⟩
        intro y z hy hz hy0 hz0 hxy
        exact h ⟨y, z, hy, hz, hy0, hz0, hxy⟩
      rcases hex with ⟨y, z, hy, hz, hy0, hz0, hxyz⟩
      have hy_lt : y < x := by omega
      have hz_lt : z < x := by omega
      rcases ih y hy_lt hy (Nat.ne_of_gt hy0) with ⟨k, hk⟩
      rcases ih z hz_lt hz (Nat.ne_of_gt hz0) with ⟨l, hl⟩
      refine ⟨k + l, ?_⟩
      rw [hxyz, hk, hl, Nat.add_mul]

/-- The embedding dimension is at least `2`. -/
theorem two_le_embeddingDim (S : NS) : 2 ≤ S.embeddingDim := by
  by_contra h
  have hle1 : S.embeddingDim ≤ 1 := by omega
  have hcard_le : S.primitives.card ≤ 1 := by
    simpa [NS.embeddingDim] using hle1
  have hsing : ∀ x ∈ S.primitives, x = S.mult := by
    intro x hx
    exact Finset.card_le_one.mp hcard_le x hx S.mult (mult_mem_primitives S)
  have hmult := exists_multiple_of_primitives_singleton S hsing
  have hc_mem : S.conductor ∈ S := S.conductor_mem
  have hc_pos : S.conductor ≠ 0 := Nat.ne_of_gt S.conductor_pos
  have hc1_mem : S.conductor + 1 ∈ S := S.mem_of_conductor_le (by omega)
  have hc1_pos : S.conductor + 1 ≠ 0 := by omega
  rcases hmult S.conductor hc_mem hc_pos with ⟨k, hk⟩
  rcases hmult (S.conductor + 1) hc1_mem hc1_pos with ⟨l, hl⟩
  have hm2 := two_le_mult S
  have hlt : k * S.mult < l * S.mult := by omega
  have hkl : k < l := by
    by_contra hnot
    have hle : l ≤ k := by omega
    have hle' : l * S.mult ≤ k * S.mult := Nat.mul_le_mul_right S.mult hle
    omega
  have hd : 1 ≤ l - k := by omega
  have hdecomp : l = k + (l - k) := by omega
  have hmulEq : l * S.mult = k * S.mult + 1 := by omega
  have hprod : (l - k) * S.mult = 1 := by
    have h' : (k + (l - k)) * S.mult = k * S.mult + 1 := by
      rw [← hdecomp]
      exact hmulEq
    rw [Nat.add_mul] at h'
    omega
  have hge2 : 2 ≤ (l - k) * S.mult := by
    calc 2 = 1 * 2 := by norm_num
      _ ≤ (l - k) * S.mult := Nat.mul_le_mul hd hm2
  omega

/-- Distinct primitive elements have distinct residues modulo `m`. -/
theorem primitive_mod_inj {S : NS} {x y : ℕ}
    (hx : S.IsPrimitive x) (hy : S.IsPrimitive y)
    (hmod : x % S.mult = y % S.mult) : x = y := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmodEq : x ≡ y [MOD S.mult] := hmod
    have hdvd : S.mult ∣ y - x := (Nat.modEq_iff_dvd' (le_of_lt hlt)).mp hmodEq
    rcases hdvd with ⟨k, hk⟩
    have hpos : 0 < y - x := Nat.sub_pos_of_lt hlt
    have hkpos : 0 < k := by
      by_contra hk0
      have hkz : k = 0 := by omega
      rw [hkz, Nat.mul_zero] at hk
      omega
    have hy_eq : y = x + (S.mult * k) := by omega
    have hmem : S.mult * k ∈ S := by
      simpa [Nat.mul_comm] using S.mul_mult_mem k
    have hpos2 : 0 < S.mult * k := by
      have hm := S.mult_pos
      nlinarith
    exact hy.2.2 x (S.mult * k) hx.1 hmem hx.2.1 hpos2 hy_eq
  · have hmodEq : y ≡ x [MOD S.mult] := hmod.symm
    have hdvd : S.mult ∣ x - y := (Nat.modEq_iff_dvd' (le_of_lt hgt)).mp hmodEq
    rcases hdvd with ⟨k, hk⟩
    have hpos : 0 < x - y := Nat.sub_pos_of_lt hgt
    have hkpos : 0 < k := by
      by_contra hk0
      have hkz : k = 0 := by omega
      rw [hkz, Nat.mul_zero] at hk
      omega
    have hx_eq : x = y + (S.mult * k) := by omega
    have hmem : S.mult * k ∈ S := by
      simpa [Nat.mul_comm] using S.mul_mult_mem k
    have hpos2 : 0 < S.mult * k := by
      have hm := S.mult_pos
      nlinarith
    exact hx.2.2 y (S.mult * k) hy.1 hmem hy.2.1 hpos2 hx_eq

/-- `e ≤ m`: the embedding dimension is at most the multiplicity. -/
theorem embeddingDim_le_mult (S : NS) : S.embeddingDim ≤ S.mult := by
  classical
  let f : {x // x ∈ S.primitives} → Fin S.mult :=
    fun x => ⟨x.1 % S.mult, Nat.mod_lt x.1 S.mult_pos⟩
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    have ha : S.IsPrimitive a.1 := (S.mem_primitives).1 a.2
    have hb : S.IsPrimitive b.1 := (S.mem_primitives).1 b.2
    have hmod : a.1 % S.mult = b.1 % S.mult := congrArg Fin.val hab
    exact primitive_mod_inj ha hb hmod
  have hcard := Fintype.card_le_of_injective f hf
  simpa [NS.embeddingDim, Fintype.card_coe] using hcard

/-- `ρ ≤ m - 2` for every numerical semigroup: `ρ = m - 1` would put the
Frobenius number `F = (q - 1) m` in `S`. -/
theorem rho_le_mult_sub_two (S : NS) : S.rho ≤ S.mult - 2 := by
  have hlt := S.rho_lt_mult
  have hm2 := two_le_mult S
  by_contra h
  have hrho : S.rho = S.mult - 1 := by omega
  have hc : S.frob + 1 + S.rho = S.q * S.mult := by
    simpa [NS.conductor] using S.conductor_add_rho
  have hqpos := S.q_pos
  have hFadd : S.frob + S.mult = S.q * S.mult := by omega
  have hqdec : S.q = (S.q - 1) + 1 := by omega
  have hmul : S.q * S.mult = (S.q - 1) * S.mult + S.mult := by
    conv_lhs => rw [hqdec]
    rw [Nat.add_mul, Nat.one_mul]
  have hF : S.frob = (S.q - 1) * S.mult := by omega
  have hmem : S.frob ∈ S := by
    rw [hF]
    exact S.mul_mult_mem (S.q - 1)
  exact S.frob_not_mem hmem

/-- No numerical semigroup has `F(S) = m(S)`: `m ∈ S` while `F ∉ S`. -/
theorem no_frob_eq_mult (S : NS) : S.frob ≠ S.mult := by
  intro h
  have hmem : S.frob ∈ S := by
    rw [h]
    exact S.mult_mem
  exact S.frob_not_mem hmem

/-- The ordinary numerical semigroup `{0} ∪ [m, ∞)`. -/
def IsOrdinaryNS (S : NS) : Prop :=
  ∀ x : ℕ, x ∈ S ↔ x = 0 ∨ S.mult ≤ x

/-- `F < m` is equivalent to `S = {0} ∪ [m, ∞)`. -/
theorem ordinary_iff_frob_lt_mult (S : NS) :
    S.frob < S.mult ↔ IsOrdinaryNS S := by
  constructor
  · intro hF
    have hc : S.conductor ≤ S.mult := by
      have : S.conductor = S.frob + 1 := rfl
      omega
    intro x
    constructor
    · intro hx
      by_cases hx0 : x = 0
      · exact Or.inl hx0
      · exact Or.inr (S.mult_le hx (Nat.pos_of_ne_zero hx0))
    · rintro (rfl | hmle)
      · exact S.zero_mem
      · exact S.mem_of_conductor_le (Nat.le_trans hc hmle)
  · intro hord
    by_contra hnot
    have hmle : S.mult ≤ S.frob := Nat.le_of_not_gt hnot
    have hmem : S.frob ∈ S := (hord S.frob).2 (Or.inr hmle)
    exact S.frob_not_mem hmem

/-- If `F < m`, then `F = m - 1`. -/
theorem frob_eq_mult_sub_one_of_frob_lt_mult (S : NS) (hF : S.frob < S.mult) :
    S.frob = S.mult - 1 := by
  have hm2 := two_le_mult S
  have hnp : S.mult - 1 ∉ S := by
    intro hmem
    have hpos : 0 < S.mult - 1 := by omega
    have hle := S.mult_le hmem hpos
    omega
  have hle : S.mult - 1 ≤ S.frob := S.le_frob hnp
  omega

/-- If `F < m`, then `c = m`. -/
theorem conductor_eq_mult_of_frob_lt_mult (S : NS) (hF : S.frob < S.mult) :
    S.conductor = S.mult := by
  have h := frob_eq_mult_sub_one_of_frob_lt_mult S hF
  show S.frob + 1 = S.mult
  omega

/-- If `F < m`, then `L = {0}`. -/
theorem L_eq_singleton_zero_of_frob_lt_mult (S : NS) (hF : S.frob < S.mult) :
    S.L = ({0} : Finset ℕ) := by
  have hord := (ordinary_iff_frob_lt_mult S).1 hF
  have hc := conductor_eq_mult_of_frob_lt_mult S hF
  ext x
  simp only [NS.mem_L, Finset.mem_singleton]
  constructor
  · rintro ⟨hx, hxlt⟩
    have hxlt' : x < S.mult := by omega
    rcases (hord x).1 hx with hx0 | hmle
    · exact hx0
    · omega
  · rintro rfl
    exact ⟨S.zero_mem, by rw [hc]; exact S.mult_pos⟩

/-- If `F < m`, then `ℓ = 1`. -/
theorem ell_eq_one_of_frob_lt_mult (S : NS) (hF : S.frob < S.mult) :
    S.L.card = 1 := by
  rw [L_eq_singleton_zero_of_frob_lt_mult S hF]
  simp

/-- If `F < m`, then `g = m - 1`. -/
theorem genus_eq_mult_sub_one_of_frob_lt_mult (S : NS) (hF : S.frob < S.mult) :
    S.genus = S.mult - 1 := by
  have h := genus_add_ell S
  have h1 := ell_eq_one_of_frob_lt_mult S hF
  have hc := conductor_eq_mult_of_frob_lt_mult S hF
  omega

/-- If `F < m`, the primitive set is exactly `{m, m+1, ..., 2m-1}`. -/
theorem primitives_eq_Icc_of_frob_lt_mult (S : NS) (hF : S.frob < S.mult) :
    S.primitives = Finset.Icc S.mult (2 * S.mult - 1) := by
  have hord := (ordinary_iff_frob_lt_mult S).1 hF
  have hm2 := two_le_mult S
  ext x
  constructor
  · intro hx
    have hpx := (S.mem_primitives).1 hx
    have hxpos : 0 < x := hpx.2.1
    rcases (hord x).1 hpx.1 with hx0 | hmle
    · omega
    · refine Finset.mem_Icc.mpr ⟨hmle, ?_⟩
      by_contra hgt
      have hge : 2 * S.mult ≤ x := by omega
      have hsubmem : x - S.mult ∈ S := by
        apply (hord (x - S.mult)).2
        right
        omega
      have hsubpos : 0 < x - S.mult := by omega
      have hdecomp : x = S.mult + (x - S.mult) := by omega
      exact hpx.2.2 S.mult (x - S.mult) S.mult_mem hsubmem S.mult_pos hsubpos hdecomp
  · intro hx
    rw [Finset.mem_Icc] at hx
    rcases hx with ⟨hmle, hle⟩
    have hmem : x ∈ S := (hord x).2 (Or.inr hmle)
    refine (S.mem_primitives).2 ⟨hmem, by omega, ?_⟩
    intro y z hy hz hypos hzpos hxy
    have hyge : S.mult ≤ y := by
      rcases (hord y).1 hy with h0 | hge
      · omega
      · exact hge
    have hzge : S.mult ≤ z := by
      rcases (hord z).1 hz with h0 | hge
      · omega
      · exact hge
    omega

/-- If `F < m`, then `e = m`. -/
theorem embeddingDim_eq_mult_of_frob_lt_mult (S : NS) (hF : S.frob < S.mult) :
    S.embeddingDim = S.mult := by
  unfold NS.embeddingDim
  rw [primitives_eq_Icc_of_frob_lt_mult S hF]
  rw [Nat.card_Icc]
  have hm2 := two_le_mult S
  omega

/-- If `F < m`, then `q = 1`. -/
theorem q_eq_one_of_frob_lt_mult (S : NS) (hF : S.frob < S.mult) :
    S.q = 1 := by
  unfold NS.q
  rw [conductor_eq_mult_of_frob_lt_mult S hF]
  have hm2 := two_le_mult S
  have hlo : 1 * S.mult ≤ S.mult + S.mult - 1 := by omega
  have hhi : S.mult + S.mult - 1 < (1 + 1) * S.mult := by omega
  exact Nat.div_eq_of_lt_le hlo hhi

/-- If `F < m`, then `ρ = 0`. -/
theorem rho_eq_zero_of_frob_lt_mult (S : NS) (hF : S.frob < S.mult) :
    S.rho = 0 := by
  unfold NS.rho
  rw [q_eq_one_of_frob_lt_mult S hF, conductor_eq_mult_of_frob_lt_mult S hF]
  simp

/-- If `F < m`, equality holds in `thm:universal-counting`. -/
theorem equality_of_frob_lt_mult (S : NS) (hF : S.frob < S.mult) :
    S.embeddingDim + S.genus = 2 * S.mult - 1 ∧
    S.frob ≤ 2 * S.mult - 1 ∧
    ∀ x ∈ S.primitives, x ≤ 2 * S.mult - 1 := by
  have he := embeddingDim_eq_mult_of_frob_lt_mult S hF
  have hg := genus_eq_mult_sub_one_of_frob_lt_mult S hF
  have hm2 := two_le_mult S
  refine ⟨by omega, by omega, ?_⟩
  intro x hx
  rw [primitives_eq_Icc_of_frob_lt_mult S hF, Finset.mem_Icc] at hx
  omega

/-- In the ordinary boundary case `F < m`, the fractional bound holds with
equality only at `m = 2` and fails for `m ≥ 3`. -/
theorem fractional_bound_boundary_case (S : NS) (hF : S.frob < S.mult) :
    (S.mult = 2 ∧
      ((S.genus : ℤ) - 1) * ((S.embeddingDim : ℤ) - 1) =
        ((S.mult : ℤ) - 2) * (S.embeddingDim : ℤ)) ∨
    (3 ≤ S.mult ∧
      ¬ (((S.genus : ℤ) - 1) * ((S.embeddingDim : ℤ) - 1) ≥
        ((S.mult : ℤ) - 2) * (S.embeddingDim : ℤ))) := by
  have he := embeddingDim_eq_mult_of_frob_lt_mult S hF
  have hg := genus_eq_mult_sub_one_of_frob_lt_mult S hF
  have hm2 := two_le_mult S
  by_cases h2 : S.mult = 2
  · left
    refine ⟨h2, ?_⟩
    have hge2 : (S.embeddingDim : ℤ) = 2 := by
      rw [he, h2]; norm_num
    have hgz2 : (S.genus : ℤ) = 1 := by
      rw [hg, h2]; norm_num
    have hm2z : (S.mult : ℤ) = 2 := by exact_mod_cast h2
    rw [hge2, hgz2, hm2z]
    norm_num
  · right
    have hm3 : 3 ≤ S.mult := by omega
    refine ⟨hm3, ?_⟩
    have hge : (S.embeddingDim : ℤ) = (S.mult : ℤ) := by exact_mod_cast he
    have hgz : (S.genus : ℤ) = (S.mult : ℤ) - 1 := by
      rw [hg]
      exact Int.natCast_sub (by omega : 1 ≤ S.mult)
    rw [hge, hgz]
    have hdiff : (0 : ℤ) < (S.mult : ℤ) - 2 := by
      have : (3 : ℤ) ≤ S.mult := by exact_mod_cast hm3
      omega
    have h1 : (0 : ℤ) < (S.mult : ℤ) - 1 := by
      have : (3 : ℤ) ≤ S.mult := by exact_mod_cast hm3
      omega
    nlinarith

/-- If `W(S) < 0`, then `q ≥ 2`: `q = 1` is the ordinary case and has
`W = 0`. -/
theorem two_le_q_of_W_neg (S : NS) (hW : S.W < 0) : 2 ≤ S.q := by
  by_contra h
  have hqpos := S.q_pos
  have hq1 : S.q = 1 := by omega
  have hc : S.conductor = S.q * S.mult - S.rho :=
    S.conductor_eq_q_mul_sub_rho
  have hc_le : S.conductor ≤ S.mult := by
    rw [hq1] at hc
    have hrho := S.rho_lt_mult
    rw [hc]
    have h1 : 1 * S.mult = S.mult := Nat.one_mul _
    omega
  have hF : S.frob < S.mult := by
    have : S.conductor = S.frob + 1 := rfl
    omega
  have he := embeddingDim_eq_mult_of_frob_lt_mult S hF
  have hell := ell_eq_one_of_frob_lt_mult S hF
  have hc' := conductor_eq_mult_of_frob_lt_mult S hF
  have hW0 : S.W = 0 := by
    unfold NS.W
    rw [he, hell, hc']
    norm_num
  omega

/-- `q ≤ ℓ`: the `q` multiples `0, m, ..., (q-1)m` all lie in `L`. -/
theorem q_le_L_card (S : NS) : S.q ≤ S.L.card := by
  classical
  have hm := S.mult_pos
  let f : ℕ → ℕ := fun k => k * S.mult
  have hinj : Function.Injective f := by
    intro a b hab
    exact Nat.eq_of_mul_eq_mul_right hm hab
  have hsub : (Finset.range S.q).image f ⊆ S.L := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
    rw [Finset.mem_range] at hk
    have hk_le : k ≤ S.q - 1 := by omega
    have hcm : (S.q - 1) * S.mult < S.conductor := by
      have hqpos := S.q_pos
      have hc : S.frob + 1 + S.rho = S.q * S.mult := by
        simpa [NS.conductor] using S.conductor_add_rho
      have hrho := S.rho_lt_mult
      have hqdec : S.q = (S.q - 1) + 1 := by omega
      have hmul : S.q * S.mult = (S.q - 1) * S.mult + S.mult := by
        conv_lhs => rw [hqdec]
        rw [Nat.add_mul, Nat.one_mul]
      have : S.conductor = S.frob + 1 := rfl
      omega
    have hle : f k ≤ (S.q - 1) * S.mult := Nat.mul_le_mul_right S.mult hk_le
    have hlt : f k < S.conductor := lt_of_le_of_lt hle hcm
    exact (S.mem_L).2 ⟨S.mul_mult_mem k, hlt⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at hcard
  exact hcard

/-! ## `def:formal-row`: formal rows and their arithmetic -/

/-- A formal row of depth `q` and length `L`:
`(L, α_1, ..., α_{q-1}, p_2, ..., p_{q-1}, n, D, δ, α_q, p_q, m, e, ρ)`.
The arrays `α` and `p` are indexed by `ℕ`; only `α_1, ..., α_{q-1}` and
`p_2, ..., p_{q-1}` are constrained by the level and profile identities.
All entries are natural numbers (so nonnegativity is automatic). -/
structure FormalRow where
  q : ℕ
  L : ℕ
  alpha : ℕ → ℕ
  p : ℕ → ℕ
  n : ℕ
  D : ℕ
  delta : ℕ
  alphaQ : ℕ
  pQ : ℕ
  m : ℕ
  e : ℕ
  rho : ℕ

/-- `∑_{i=1}^{q-1} α_i`. -/
def sumAlpha (R : FormalRow) : ℕ :=
  ∑ i ∈ Finset.range (R.q - 1), R.alpha (i + 1)

/-- `∑_{i=1}^{q-1} (q - i) α_i`. -/
def sumLevelAlpha (R : FormalRow) : ℕ :=
  ∑ i ∈ Finset.range (R.q - 1), (R.q - (i + 1)) * R.alpha (i + 1)

/-- The profile identity `e = n + p_q` and `m = 1 + ∑ α_i + α_q + p_q`. -/
def profileIdentity (R : FormalRow) : Prop :=
  R.e = R.n + R.pQ ∧ R.m = 1 + sumAlpha R + R.alphaQ + R.pQ

/-- The level identity `L = q + ∑_{i=1}^{q-1} (q - i) α_i`. -/
def levelIdentity (R : FormalRow) : Prop :=
  R.L = R.q + sumLevelAlpha R

/-- A formal row of depth `q` and length `L` as in `def:formal-row`:
`q ≥ 1`, `L ≥ 1`, the level and profile identities, and `0 ≤ ρ ≤ m - 1`
(the lower bound is automatic in `ℕ`). -/
def IsFormalRow (R : FormalRow) : Prop :=
  1 ≤ R.q ∧ 1 ≤ R.L ∧ profileIdentity R ∧ levelIdentity R ∧ R.rho ≤ R.m - 1

lemma IsFormalRow.q_pos {R : FormalRow} (h : IsFormalRow R) : 1 ≤ R.q := h.1
lemma IsFormalRow.L_pos {R : FormalRow} (h : IsFormalRow R) : 1 ≤ R.L := h.2.1
lemma IsFormalRow.profile {R : FormalRow} (h : IsFormalRow R) : profileIdentity R := h.2.2.1
lemma IsFormalRow.level {R : FormalRow} (h : IsFormalRow R) : levelIdentity R := h.2.2.2.1
lemma IsFormalRow.rho_le {R : FormalRow} (h : IsFormalRow R) : R.rho ≤ R.m - 1 := h.2.2.2.2

lemma IsFormalRow.e_eq {R : FormalRow} (h : IsFormalRow R) : R.e = R.n + R.pQ :=
  h.profile.1

lemma IsFormalRow.m_eq {R : FormalRow} (h : IsFormalRow R) :
    R.m = 1 + sumAlpha R + R.alphaQ + R.pQ := h.profile.2

lemma IsFormalRow.L_eq {R : FormalRow} (h : IsFormalRow R) :
    R.L = R.q + sumLevelAlpha R := h.level

lemma IsFormalRow.n_le_e {R : FormalRow} (h : IsFormalRow R) : R.n ≤ R.e := by
  rw [h.e_eq]; omega

/-- Every `α_i` term in the level sum is nonnegative, hence `q ≤ L`. -/
lemma IsFormalRow.q_le_L {R : FormalRow} (h : IsFormalRow R) : R.q ≤ R.L := by
  rw [h.L_eq]
  exact Nat.le_add_right R.q (sumLevelAlpha R)

/-- `c = q m - ρ` for a formal row. -/
def FormalRow.c (R : FormalRow) : ℤ := (R.q : ℤ) * (R.m : ℤ) - (R.rho : ℤ)

/-- `d_q = m - p_q` for a formal row. -/
def FormalRow.dQ (R : FormalRow) : ℕ := R.m - R.pQ

/-- The universal slack `Δ_U = (q - 2) m + e + 1 - ρ - L`, as an integer. -/
def FormalRow.slack (R : FormalRow) : ℤ :=
  ((R.q : ℤ) - 2) * (R.m : ℤ) + (R.e : ℤ) + 1 - (R.rho : ℤ) - (R.L : ℤ)

/-- The formal `W_0 = n L - q d_q + ρ`, as an integer. -/
def FormalRow.W0 (R : FormalRow) : ℤ :=
  (R.n : ℤ) * (R.L : ℤ) - (R.q : ℤ) * (R.dQ : ℤ) + (R.rho : ℤ)

/-- The formal Wilf number `W = e L - (q m - ρ)`, as an integer. -/
def FormalRow.W (R : FormalRow) : ℤ := (R.e : ℤ) * (R.L : ℤ) - R.c

lemma FormalRow.c_eq (R : FormalRow) : R.c = (R.q : ℤ) * R.m - R.rho := rfl
lemma FormalRow.dQ_eq (R : FormalRow) : R.dQ = R.m - R.pQ := rfl
lemma FormalRow.slack_eq (R : FormalRow) :
    R.slack = ((R.q : ℤ) - 2) * R.m + R.e + 1 - R.rho - R.L := rfl
lemma FormalRow.W0_eq (R : FormalRow) :
    R.W0 = (R.n : ℤ) * R.L - (R.q : ℤ) * R.dQ + R.rho := rfl
lemma FormalRow.W_eq (R : FormalRow) :
    R.W = (R.e : ℤ) * R.L - R.c := rfl

/-- `Δ_U = c - L - 2m + e + 1`. -/
lemma FormalRow.slack_eq_c (R : FormalRow) :
    R.slack = R.c - (R.L : ℤ) - 2 * (R.m : ℤ) + (R.e : ℤ) + 1 := by
  unfold FormalRow.slack FormalRow.c
  ring

/-- `W = W_0 + p_q (L - q)` for every formal row satisfying `e = n + p_q`. -/
lemma IsFormalRow.W_eq_W0_add {R : FormalRow} (h : IsFormalRow R) :
    R.W = R.W0 + (R.pQ : ℤ) * ((R.L : ℤ) - (R.q : ℤ)) := by
  have he : R.e = R.n + R.pQ := h.e_eq
  have hpQm : R.pQ ≤ R.m := by
    have := h.m_eq
    omega
  have hcast : ((R.m - R.pQ : ℕ) : ℤ) = (R.m : ℤ) - (R.pQ : ℤ) :=
    Int.natCast_sub hpQm
  unfold FormalRow.W FormalRow.W0 FormalRow.c FormalRow.dQ
  rw [he, hcast]
  push_cast
  ring

/-- `W_0 = n L - c + q p_q` for every formal row satisfying the profile
identity. -/
lemma IsFormalRow.W0_eq_nL_sub_c_add {R : FormalRow} (h : IsFormalRow R) :
    R.W0 = (R.n : ℤ) * (R.L : ℤ) - R.c + (R.q : ℤ) * (R.pQ : ℤ) := by
  have hpQm : R.pQ ≤ R.m := by
    have := h.m_eq
    omega
  have hcast : ((R.m - R.pQ : ℕ) : ℤ) = (R.m : ℤ) - (R.pQ : ℤ) :=
    Int.natCast_sub hpQm
  unfold FormalRow.W0 FormalRow.c FormalRow.dQ
  rw [hcast]
  ring

/-! ## Recalled source statements as explicit named predicates (hypotheses) -/

/-- `rec:source-remark` (Hellus--Hübl--Rechenauer, Remark 4.2), recorded as
an explicit hypothesis.  It packages the counting estimate for `F > m`, its
fractional strengthening, the middle comparison sign when `m > e`, and the
ordinary boundary case `F < m` (where the fractional bound fails for
`m ≥ 3`).  Nothing asserts this proposition as an axiom. -/
def RecSourceRemark : Prop :=
  (∀ T : NS, T.frob > T.mult → 2 ≤ T.mult →
    T.embeddingDim + T.genus ≥ 2 * T.mult - 1 ∧
    T.embeddingDim ≤ T.mult ∧
    ((T.genus : ℤ) - 1) * ((T.embeddingDim : ℤ) - 1) ≥
      ((T.mult : ℤ) - 2) * (T.embeddingDim : ℤ)) ∧
  (∀ T : NS, T.frob > T.mult → 2 ≤ T.mult → T.mult > T.embeddingDim →
    ((T.embeddingDim : ℤ) - 2) *
      ((T.mult : ℤ) - (T.embeddingDim : ℤ) - 1) ≥ 0) ∧
  (∀ T : NS, T.frob < T.mult →
    IsOrdinaryNS T ∧
    (3 ≤ T.mult →
      ¬ (((T.genus : ℤ) - 1) * ((T.embeddingDim : ℤ) - 1) ≥
        ((T.mult : ℤ) - 2) * (T.embeddingDim : ℤ))))

/-- `rec:kliem` (Delgado--Eliahou--Fromentin, Theorem 1.1), recorded as an
explicit hypothesis: Wilf's conjecture holds under any of the five
conditions. -/
def RecKliem : Prop :=
  ∀ S : NS,
    S.embeddingDim ≤ 3 ∨ S.conductor ≤ 3 * S.mult ∨
      3 * S.embeddingDim ≥ S.mult ∨ S.L.card ≤ 12 ∨ S.mult ≤ 19 →
    S.W ≥ 0

/-- `rec:eliahou` (Eliahou 2020, Theorem 1), recorded as an explicit
hypothesis. -/
def RecEliahou : Prop :=
  ∀ S : NS, 3 * S.embeddingDim ≥ S.mult → S.W ≥ 0

/-- `rec:svoray` (Svoray, Theorem A(3)), recorded as an explicit hypothesis. -/
def RecSvoray : Prop :=
  ∀ S : NS, S.Pleft.card ≤ 4 → S.W ≥ 0

/-! ### Immediate contrapositive consequences of the recalled predicates -/

/-- Under `rec:kliem`, a counterexample has `m ≥ 20`. -/
theorem RecKliem.mult_ge_twenty (hK : RecKliem) {S : NS} (hW : S.W < 0) :
    20 ≤ S.mult := by
  by_contra h
  have h5 : S.mult ≤ 19 := by omega
  have hnonneg : S.W ≥ 0 := hK S (Or.inr (Or.inr (Or.inr (Or.inr h5))))
  omega

/-- Under `rec:eliahou`, a counterexample has `e < m / 3` (multiplicatively
`3 e < m`). -/
theorem RecEliahou.three_mul_lt (hE : RecEliahou) {S : NS} (hW : S.W < 0) :
    3 * S.embeddingDim < S.mult := by
  by_contra h
  have hge : 3 * S.embeddingDim ≥ S.mult := by omega
  have hnonneg : S.W ≥ 0 := hE S hge
  omega

/-- Under `rec:svoray`, a counterexample has `n = |P ∩ L| ≥ 5`. -/
theorem RecSvoray.five_le_n (hS : RecSvoray) {S : NS} (hW : S.W < 0) :
    5 ≤ S.Pleft.card := by
  by_contra h
  have h4 : S.Pleft.card ≤ 4 := by omega
  have hnonneg : S.W ≥ 0 := hS S h4
  omega

/-- Combined consequences for a counterexample: `m ≥ 20`, `3 e < m`, `n ≥ 5`,
`q ≥ 2`, and `ρ ≤ m - 2`. -/
theorem counterexample_invariants (hK : RecKliem) (hE : RecEliahou)
    (hS : RecSvoray) {S : NS} (hW : S.W < 0) :
    20 ≤ S.mult ∧ 3 * S.embeddingDim < S.mult ∧ 5 ≤ S.Pleft.card ∧
      2 ≤ S.q ∧ S.rho ≤ S.mult - 2 := by
  refine ⟨hK.mult_ge_twenty hW, hE.three_mul_lt hW, hS.five_le_n hW,
    two_le_q_of_W_neg S hW, rho_le_mult_sub_two S⟩

end Paper31
end NumericalSemigroup
