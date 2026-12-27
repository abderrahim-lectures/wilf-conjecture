import NumericalSemigroup.Paper9Core
import NumericalSemigroup.Paper9LevelPair
import NumericalSemigroup.Paper7GapJ
import NumericalSemigroup.Paper28Section2

open scoped BigOperators

namespace NumericalSemigroup
namespace Paper9

/-! ## Basic Paper 9 definitions and helpers -/

lemma inLevel_iff (S : NS) (j x : ℕ) :
    S.inLevel j x ↔
      j * S.mult - S.rho ≤ x ∧ x < (j + 1) * S.mult - S.rho := Iff.rfl

lemma Xlevel_pos_of_one_le {S : NS} {i x : ℕ} (hi : 1 ≤ i)
    (hx : x ∈ S.Xlevel i) : 0 < x := by
  have hlo := (S.mem_Xlevel.mp hx).2.1
  have hmul : S.mult ≤ i * S.mult := by
    simpa using Nat.mul_le_mul_right S.mult hi
  have hrho : S.rho < i * S.mult := lt_of_lt_of_le S.rho_lt_mult hmul
  have hpos : 0 < i * S.mult - S.rho := Nat.sub_pos_of_lt hrho
  omega

lemma Xlevel_subset_S {S : NS} {i x : ℕ} (hx : x ∈ S.Xlevel i) : x ∈ S :=
  ((S.mem_apery).mp (S.mem_Xlevel.mp hx).1).1

lemma Xlevel_subset_apery {S : NS} {i x : ℕ} (hx : x ∈ S.Xlevel i) : x ∈ S.apery :=
  (S.mem_Xlevel.mp hx).1

lemma primitive_mem_apery_of_ne_mult {S : NS} {p : ℕ}
    (hp : p ∈ S.primitives) (hne : p ≠ S.mult) : p ∈ S.apery := by
  have hp' := (S.mem_primitives).mp hp
  have hS : p ∈ S := hp'.1
  have hpos : 0 < p := hp'.2.1
  have hm_le : S.mult ≤ p := S.mult_le hS hpos
  have hgt : S.mult < p := lt_of_le_of_ne hm_le (Ne.symm hne)
  refine (S.mem_apery).mpr ⟨hS, Or.inr ?_⟩
  intro hsub
  have hpos_sub : 0 < p - S.mult := Nat.sub_pos_of_lt hgt
  exact hp'.2.2 S.mult (p - S.mult) S.mult_mem hsub S.mult_pos hpos_sub
    (Nat.add_sub_of_le hm_le).symm

lemma mult_mem_primitives (S : NS) : S.mult ∈ S.primitives := by
  rw [S.mem_primitives]
  refine ⟨S.mult_mem, S.mult_pos, ?_⟩
  intro y z hy hz hyp hzp heq
  have hyge : S.mult ≤ y := S.mult_le hy hyp
  have hzge : S.mult ≤ z := S.mult_le hz hzp
  omega

lemma mult_inLevel_one (S : NS) : S.inLevel 1 S.mult := by
  unfold NS.inLevel
  have hrho := S.rho_lt_mult
  constructor <;> omega

lemma mult_mem_Plevel_one (S : NS) : S.mult ∈ S.Plevel 1 := by
  rw [S.mem_Plevel]
  exact ⟨S.mult_mem, mult_inLevel_one S, mult_mem_primitives S⟩

lemma mult_not_mem_Plevel_of_ne_one {S : NS} {i : ℕ} (hi : 1 ≤ i) (hne : i ≠ 1) :
    S.mult ∉ S.Plevel i := by
  intro h
  have hle : 2 ≤ i := by omega
  have hlo := (S.mem_Plevel.mp h).2.1.1
  have hmul : 2 * S.mult ≤ i * S.mult := Nat.mul_le_mul_right S.mult hle
  have hrho := S.rho_lt_mult
  have hlt : S.mult < i * S.mult - S.rho := by
    have h2 : 2 * S.mult - S.rho ≤ i * S.mult - S.rho :=
      Nat.sub_le_sub_right hmul S.rho
    omega
  omega

lemma Plevel_one_eq_union (S : NS) :
    S.Plevel 1 = insert S.mult (S.Xlevel 1) := by
  ext x
  constructor
  · intro hx
    rcases S.mem_Plevel.mp hx with ⟨hxS, hxlev, hxprim⟩
    by_cases hxm : x = S.mult
    · subst x; exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      have hxap : x ∈ S.apery := primitive_mem_apery_of_ne_mult hxprim hxm
      exact (S.mem_Xlevel).mpr ⟨hxap, hxlev⟩
  · intro hx
    rcases Finset.mem_insert.mp hx with rfl | hxX
    · exact mult_mem_Plevel_one S
    · have hxX' := S.mem_Xlevel.mp hxX
      have hxS : x ∈ S := ((S.mem_apery).mp hxX'.1).1
      have hxlev : S.inLevel 1 x := hxX'.2
      have hxpos : 0 < x := Xlevel_pos_of_one_le (by omega) hxX
      have hnotD : x ∉ Paper7.Dset S := by
        rintro ⟨a, b, ha, hb, hap, hbp, rfl⟩
        have hage : S.mult ≤ a := S.mult_le ha hap
        have hbge : S.mult ≤ b := S.mult_le hb hbp
        have hupper : a + b < 2 * S.mult := by
          have hu := hxlev.2
          have hrho := S.rho_lt_mult
          have h1 : (1 + 1) * S.mult = 2 * S.mult := by omega
          omega
        omega
      have hprim : x ∈ S.primitives := by
        rw [S.mem_primitives]
        refine ⟨hxS, hxpos, ?_⟩
        intro a b ha hb hap hbp heq
        exact hnotD ⟨a, b, ha, hb, hap, hbp, heq⟩
      rw [S.mem_Plevel]
      exact ⟨hxS, hxlev, hprim⟩

lemma p_one_eq_alpha_one_add_one (S : NS) (hq : 2 ≤ S.q) :
    S.p 1 = S.alpha 1 + 1 := by
  have hnot : S.mult ∉ S.Xlevel 1 := by
    intro hm
    have h := (S.mem_Xlevel.mp hm).1
    have hnot := ((S.mem_apery).mp h).2
    rcases hnot with hlt | hns
    · exact absurd S.mult_pos (by omega)
    · have h0 : S.mult - S.mult = 0 := Nat.sub_self _
      rw [h0] at hns
      exact hns S.zero_mem
  have hcard : S.p 1 = (S.Xlevel 1).card + 1 := by
    unfold NS.p
    rw [Plevel_one_eq_union S, Finset.card_insert_of_notMem hnot]
  unfold NS.alpha
  rw [ite_eq_left (by omega : 1 < S.q)]
  omega

lemma p_one_sub_one_eq_alpha_one (S : NS) (hq : 2 ≤ S.q) :
    S.p 1 - 1 = S.alpha 1 := by
  rw [p_one_eq_alpha_one_add_one S hq]
  omega


/-! ## The boxCarry operation on the shifted box -/

noncomputable def boxCarry (S : NS) (a b : ℤ) : ℤ :=
  (a + b + (S.rho : ℤ)) / (S.mult : ℤ)

noncomputable def boxCarryOp (S : NS) (a b : ℤ) : ℤ :=
  a + b - boxCarry S a b * (S.mult : ℤ)

lemma mult_pos_int (S : NS) : (0 : ℤ) < (S.mult : ℤ) := by
  exact_mod_cast S.mult_pos

lemma mult_ne_zero_int (S : NS) : (S.mult : ℤ) ≠ 0 := by
  exact_mod_cast (Nat.pos_iff_ne_zero.mp S.mult_pos)

lemma carry_mem {S : NS} {a b : ℤ}
    (ha : a ∈ Paper7.W0box S) (hb : b ∈ Paper7.W0box S) :
    boxCarry S a b = -1 ∨ boxCarry S a b = 0 ∨ boxCarry S a b = 1 := by
  unfold boxCarry
  set N : ℤ := a + b + (S.rho : ℤ)
  set m : ℤ := (S.mult : ℤ)
  have hm : 0 < m := mult_pos_int S
  have hrho_lt : (S.rho : ℤ) < m := by
    unfold m
    exact_mod_cast S.rho_lt_mult
  have hNlo : -m ≤ N := by
    have hra : -((S.rho : ℤ)) ≤ a := ha.1
    have hrb : -((S.rho : ℤ)) ≤ b := hb.1
    unfold N
    linarith
  have hNhi : N < 2 * m := by
    have ha2 := ha.2
    have hb2 := hb.2
    have hrho0 : 0 ≤ (S.rho : ℤ) := by positivity
    unfold N
    unfold m at ha2 hb2 ⊢
    linarith
  have hle : -1 ≤ N / m := by
    rw [Int.le_ediv_iff_mul_le hm]
    linarith
  have hlt : N / m < 2 := by
    rw [Int.ediv_lt_iff_lt_mul hm]
    linarith
  omega

lemma carryOp_mem_W0box {S : NS} {a b : ℤ}
    (ha : a ∈ Paper7.W0box S) (hb : b ∈ Paper7.W0box S) :
    boxCarryOp S a b ∈ Paper7.W0box S := by
  unfold boxCarryOp boxCarry
  set N : ℤ := a + b + (S.rho : ℤ)
  set m : ℤ := (S.mult : ℤ)
  have hm : 0 < m := mult_pos_int S
  have hmne : m ≠ 0 := by linarith
  have hmod_nn : 0 ≤ N % m := Int.emod_nonneg N hmne
  have hmod_lt : N % m < m := Int.emod_lt_of_pos N hm
  have hdiv : N % m + m * (N / m) = N := Int.emod_add_mul_ediv N m
  have hNdef : N = a + b + (S.rho : ℤ) := rfl
  have hcomm : (N / m) * m = m * (N / m) := by ring
  have hrel : a + b - N / m * m = N % m - (S.rho : ℤ) := by
    rw [hcomm]
    linarith
  rw [hrel]
  constructor <;> linarith

lemma carry_eq_of_boxed_sum {S : NS} {a b r d : ℤ}
    (ha : a ∈ Paper7.W0box S) (hb : b ∈ Paper7.W0box S)
    (hr : r ∈ Paper7.W0box S)
    (h : a + b = d * (S.mult : ℤ) + r) : boxCarry S a b = d := by
  unfold boxCarry
  set N : ℤ := a + b + (S.rho : ℤ)
  set m : ℤ := (S.mult : ℤ)
  have hm : 0 < m := mult_pos_int S
  have hmne : m ≠ 0 := by linarith
  have hN : N = (r + (S.rho : ℤ)) + m * d := by
    unfold N
    rw [show m = (S.mult : ℤ) from rfl]
    rw [h]
    ring
  have hrem_nn : 0 ≤ r + (S.rho : ℤ) := by linarith [hr.1]
  have hrem_lt : r + (S.rho : ℤ) < |m| := by
    have hrm := hr.2
    have habs : |m| = m := abs_of_pos hm
    rw [habs]
    linarith
  have huniq :=
    (Int.ediv_emod_unique'' (a := N) (b := m) (r := r + (S.rho : ℤ))
      (q := d) hmne).mpr ⟨hN.symm, hrem_nn, hrem_lt⟩
  exact huniq.1

lemma carryOp_eq_of_boxed_sum {S : NS} {a b r d : ℤ}
    (ha : a ∈ Paper7.W0box S) (hb : b ∈ Paper7.W0box S)
    (hr : r ∈ Paper7.W0box S)
    (h : a + b = d * (S.mult : ℤ) + r) : boxCarryOp S a b = r := by
  unfold boxCarryOp
  rw [carry_eq_of_boxed_sum ha hb hr h]
  linarith

lemma W0box_sub_mult_eq_zero {S : NS} {z z' : ℤ}
    (hz : z ∈ Paper7.W0box S) (hz' : z' ∈ Paper7.W0box S) {d : ℤ}
    (h : z' - z = d * (S.mult : ℤ)) : d = 0 := by
  by_contra hne
  have hm0 : 0 ≤ (S.mult : ℤ) := le_of_lt (mult_pos_int S)
  rcases lt_or_gt_of_ne hne with hdneg | hdpos
  · have hdle : d ≤ -1 := by omega
    have hmul : d * (S.mult : ℤ) ≤ (-1 : ℤ) * (S.mult : ℤ) :=
      mul_le_mul_of_nonneg_right hdle hm0
    have hz2 := hz.2
    have hz1' := hz'.1
    linarith
  · have hdge : 1 ≤ d := by omega
    have hmul : (1 : ℤ) * (S.mult : ℤ) ≤ d * (S.mult : ℤ) :=
      mul_le_mul_of_nonneg_right hdge hm0
    have hz1 := hz.1
    have hz2' := hz'.2
    linarith

/-! ## Shifted Apéry levels -/

/-- The shifted top decomposable Apéry level `A_q = (X_q ∩ D) - q m`. -/
def Aqbox (S : NS) : Set ℤ :=
  {z | ∃ x ∈ S.XqMinusP, z = (x : ℤ) - (S.q : ℤ) * (S.mult : ℤ)}

/-- `A_k` for `0 ≤ k ≤ q`: `X_k - k m` for `k < q`, and
`(X_q ∩ D) - q m` for `k = q`. -/
noncomputable def Alevel (S : NS) (k : ℕ) : Set ℤ :=
  if k < S.q then Paper7.Ashift S k
  else if k = S.q then Aqbox S
  else ∅

/-- The decomposable part `A_k^{dec}` of `A_k`. -/
def Adec (S : NS) (k : ℕ) : Set ℤ :=
  {z | z ∈ Alevel S k ∧
    ∃ x ∈ S.Xlevel k, x ∈ Paper7.Dset S ∧
      (x : ℤ) = (k : ℤ) * (S.mult : ℤ) + z}

lemma mem_Alevel_of_lt {S : NS} {k : ℕ} (hk : k < S.q) {z : ℤ} :
    z ∈ Alevel S k ↔
      ∃ x ∈ S.Xlevel k, z = (x : ℤ) - (k : ℤ) * (S.mult : ℤ) := by
  unfold Alevel
  rw [ite_eq_left hk]
  rfl

lemma mem_Alevel_q {S : NS} {z : ℤ} :
    z ∈ Alevel S S.q ↔
      ∃ x ∈ S.XqMinusP, z = (x : ℤ) - (S.q : ℤ) * (S.mult : ℤ) := by
  unfold Alevel
  rw [ite_eq_right (lt_irrefl S.q)]
  rw [ite_eq_left rfl]
  rfl

lemma Alevel_subset_W0box {S : NS} {k : ℕ} (hk : k ≤ S.q) :
    Alevel S k ⊆ Paper7.W0box S := by
  intro z hz
  by_cases hlt : k < S.q
  · rw [mem_Alevel_of_lt hlt] at hz
    rcases hz with ⟨x, hx, rfl⟩
    exact Paper7.shift_mem_W0box_of_inLevel (S.mem_Xlevel.mp hx).2 rfl
  · have hkq : k = S.q := by omega
    subst k
    rw [mem_Alevel_q] at hz
    rcases hz with ⟨x, hx, rfl⟩
    have hxX := (Paper7.mem_XqMinusP_iff_Xlevel_inter_Dset.mp hx).1
    exact Paper7.shift_mem_W0box_of_inLevel (S.mem_Xlevel.mp hxX).2 rfl

lemma exists_witness_of_mem_Alevel {S : NS} {k : ℕ} (hk : k ≤ S.q) {z : ℤ}
    (hz : z ∈ Alevel S k) :
    ∃ x ∈ S.apery, S.inLevel k x ∧
      (x : ℤ) = (k : ℤ) * (S.mult : ℤ) + z ∧
      (k = S.q → x ∈ Paper7.Dset S) := by
  by_cases hlt : k < S.q
  · rw [mem_Alevel_of_lt hlt] at hz
    rcases hz with ⟨x, hx, rfl⟩
    have hxX := S.mem_Xlevel.mp hx
    refine ⟨x, hxX.1, hxX.2, ?_, ?_⟩
    · ring
    · intro hkq; omega
  · have hkq : k = S.q := by omega
    subst k
    rw [mem_Alevel_q] at hz
    rcases hz with ⟨x, hx, rfl⟩
    have hxI := Paper7.mem_XqMinusP_iff_Xlevel_inter_Dset.mp hx
    have hxX := S.mem_Xlevel.mp hxI.1
    refine ⟨x, hxX.1, hxX.2, ?_, ?_⟩
    · ring
    · intro _; exact hxI.2

lemma Alevel_disjoint {S : NS} {k l : ℕ} (hk : k ≤ S.q) (hl : l ≤ S.q)
    (hkl : k ≠ l) : Disjoint (Alevel S k) (Alevel S l) := by
  rw [Set.disjoint_left]
  intro z hzk hzl
  obtain ⟨x, hx, -, hxeq, -⟩ := exists_witness_of_mem_Alevel hk hzk
  obtain ⟨y, hy, -, hyeq, -⟩ := exists_witness_of_mem_Alevel hl hzl
  have hZ : (x : ℤ) + (l : ℤ) * (S.mult : ℤ) =
      (y : ℤ) + (k : ℤ) * (S.mult : ℤ) := by
    rw [hxeq, hyeq]
    ring
  have hxy : x + l * S.mult = y + k * S.mult := by exact_mod_cast hZ
  have key := Paper28Section2.apery_decomp_eq (S := S) hx hy hxy
  omega

lemma Adec_q_eq_Alevel_q (S : NS) : Adec S S.q = Alevel S S.q := by
  ext z
  constructor
  · intro hz; exact hz.1
  · intro hz
    refine ⟨hz, ?_⟩
    rcases mem_Alevel_q.mp hz with ⟨x, hx, rfl⟩
    have hxI := Paper7.mem_XqMinusP_iff_Xlevel_inter_Dset.mp hx
    refine ⟨x, hxI.1, hxI.2, ?_⟩
    ring

lemma exists_apery_box_of_eq {S : NS} {N k : ℕ} {z : ℤ}
    (hN : N ∈ S) (hz : z ∈ Paper7.W0box S)
    (heq : (N : ℤ) = (k : ℤ) * (S.mult : ℤ) + z) :
    ∃ s ≤ k, ∃ x ∈ S.apery, S.inLevel s x ∧
      (x : ℤ) = (s : ℤ) * (S.mult : ℤ) + z ∧ x ≤ N := by
  obtain ⟨x, t, hx, hNx⟩ :=
    Paper28Section2.exists_apery_decomp (S := S) hN
  obtain ⟨s, hsq, hslev⟩ :=
    Paper28Section2.exists_level_of_apery (S := S) hx
  set z' : ℤ := (x : ℤ) - (s : ℤ) * (S.mult : ℤ)
  have hz' : z' ∈ Paper7.W0box S :=
    Paper7.shift_mem_W0box_of_inLevel hslev rfl
  have hNxZ : (N : ℤ) = (x : ℤ) + (t : ℤ) * (S.mult : ℤ) := by
    exact_mod_cast hNx
  have hxZ : (x : ℤ) = (s : ℤ) * (S.mult : ℤ) + z' := by
    unfold z'; ring
  set d : ℤ := (k : ℤ) - (s : ℤ) - (t : ℤ)
  have hrel : z' - z = d * (S.mult : ℤ) := by
    have h1 : (N : ℤ) = ((s : ℤ) + (t : ℤ)) * (S.mult : ℤ) + z' := by
      rw [hNxZ, hxZ]
      ring
    have h2 : ((s : ℤ) + (t : ℤ)) * (S.mult : ℤ) + z' =
        (k : ℤ) * (S.mult : ℤ) + z := by
      rw [← h1]
      exact heq
    have hdist : d * (S.mult : ℤ) =
        (k : ℤ) * (S.mult : ℤ) -
          ((s : ℤ) + (t : ℤ)) * (S.mult : ℤ) := by
      unfold d
      ring
    linarith
  have hd0 : d = 0 := W0box_sub_mult_eq_zero hz hz' hrel
  have hz'eq : z' = z := by
    have h0 : z' - z = 0 := by rw [hrel, hd0, zero_mul]
    linarith
  have h1 : (N : ℤ) = ((s : ℤ) + (t : ℤ)) * (S.mult : ℤ) + z' := by
    rw [hNxZ, hxZ]
    ring
  rw [hz'eq] at h1
  have hstZ : (s : ℤ) + (t : ℤ) = (k : ℤ) := by
    have h2 : ((s : ℤ) + (t : ℤ)) * (S.mult : ℤ) =
        (k : ℤ) * (S.mult : ℤ) := by
      linarith [h1, heq]
    have hmne : (S.mult : ℤ) ≠ 0 := mult_ne_zero_int S
    have h3 : ((s : ℤ) + (t : ℤ)) - (k : ℤ) = 0 := by
      have hmul : (((s : ℤ) + (t : ℤ)) - (k : ℤ)) * (S.mult : ℤ) = 0 := by
        rw [sub_mul, h2, sub_self]
      exact (mul_eq_zero.mp hmul).resolve_right hmne
    linarith
  have hst : s + t = k := by exact_mod_cast hstZ
  have hsle : s ≤ k := by omega
  refine ⟨s, hsle, x, hx, hslev, ?_, ?_⟩
  · rw [hxZ, hz'eq]
  · omega

/-! ## Level-pair sumset decomposition (`thm:levelpair`) -/

/-- The level-pair union term: `a` is `b ⊕ c` with `b ∈ A_i`, `c ∈ A_j`
and `i + j + κ(b,c) = k`. -/
def LevelPairTerm (S : NS) (k : ℕ) (a : ℤ) : Prop :=
  ∃ i j : ℕ, 1 ≤ i ∧ i ≤ S.q - 1 ∧ 1 ≤ j ∧ j ≤ S.q - 1 ∧
    ∃ b ∈ Alevel S i, ∃ c ∈ Alevel S j,
      (i : ℤ) + (j : ℤ) + boxCarry S b c = (k : ℤ) ∧ a = boxCarryOp S b c

lemma level_pair_term_mem_W0box {S : NS} {k : ℕ} {a : ℤ}
    (ha : LevelPairTerm S k a) : a ∈ Paper7.W0box S := by
  rcases ha with ⟨i, j, hi1, hiq, hj1, hjq, b, hb, c, hc, hk, rfl⟩
  exact carryOp_mem_W0box (Alevel_subset_W0box (by omega) hb)
    (Alevel_subset_W0box (by omega) hc)


lemma inLevel_lt_conductor_add_mult {S : NS} {k x : ℕ} (hk : k ≤ S.q)
    (hx : S.inLevel k x) : x < S.conductor + S.mult := by
  have hup := hx.2
  have hk1 : k + 1 ≤ S.q + 1 := Nat.succ_le_succ hk
  have hle : (k + 1) * S.mult - S.rho ≤ (S.q + 1) * S.mult - S.rho :=
    Nat.sub_le_sub_right (Nat.mul_le_mul_right S.mult hk1) S.rho
  have hupper : (S.q + 1) * S.mult - S.rho = S.conductor + S.mult :=
    S.q_succ_mul_sub_rho
  omega

lemma Xlevel_lt_conductor_add_mult {S : NS} {k x : ℕ} (hk : k ≤ S.q)
    (hx : x ∈ S.Xlevel k) : x < S.conductor + S.mult :=
  inLevel_lt_conductor_add_mult hk (S.mem_Xlevel.mp hx).2

lemma Adec_forward {S : NS} {k : ℕ} (hk2 : 2 ≤ k) (hkq : k ≤ S.q)
    {a : ℤ} (ha : a ∈ Adec S k) :
    LevelPairTerm S k a ∧ a ∈ Alevel S k := by
  have haA := ha.1
  rcases ha.2 with ⟨x, hxX, hxD, hxeq⟩
  have hxap : x ∈ S.apery := Xlevel_subset_apery hxX
  rcases hxD with ⟨u, v, huS, hvS, hupos, hvpos, hxuv⟩
  have hupos' : 0 < u := hupos
  have hvpos' : 0 < v := hvpos
  have hsum_ap := lem_apersum hxap huS hvS hupos' hvpos' hxuv
  obtain ⟨u_ap, v_ap⟩ := hsum_ap
  obtain ⟨i, hiq, hiu⟩ :=
    Paper28Section2.exists_level_of_apery (S := S) u_ap
  obtain ⟨j, hjq, hjv⟩ :=
    Paper28Section2.exists_level_of_apery (S := S) v_ap
  have hi1 : 1 ≤ i := by
    by_contra h0
    have hi0 : i = 0 := by omega
    have hup := hiu.2
    have hule : S.mult ≤ u := S.mult_le huS hupos'
    rw [hi0] at hup
    simp only [Nat.zero_mul, Nat.zero_add] at hup
    omega
  have hj1 : 1 ≤ j := by
    by_contra h0
    have hj0 : j = 0 := by omega
    have hup := hjv.2
    have hvle : S.mult ≤ v := S.mult_le hvS hvpos'
    rw [hj0] at hup
    simp only [Nat.zero_mul, Nat.zero_add] at hup
    omega
  have hi_lt_q : i < S.q := by
    by_contra hnot
    have hi_eq : i = S.q := by omega
    have huX : u ∈ S.Xlevel i := (S.mem_Xlevel).mpr ⟨u_ap, hiu⟩
    have hu_lt : u < S.conductor + S.mult :=
      Xlevel_lt_conductor_add_mult (by omega) huX
    have hx_lt : x < S.conductor + S.mult :=
      Xlevel_lt_conductor_add_mult hkq hxX
    have hulow : S.conductor ≤ u := by
      have hq : S.inLevel S.q u := by simpa [hi_eq] using hiu
      exact (S.inLevel_q_iff.mp hq).1
    have hvlow : S.mult ≤ v := S.mult_le hvS hvpos'
    omega
  have hj_lt_q : j < S.q := by
    by_contra hnot
    have hj_eq : j = S.q := by omega
    have hvX : v ∈ S.Xlevel j := (S.mem_Xlevel).mpr ⟨v_ap, hjv⟩
    have hv_lt : v < S.conductor + S.mult :=
      Xlevel_lt_conductor_add_mult (by omega) hvX
    have hx_lt : x < S.conductor + S.mult :=
      Xlevel_lt_conductor_add_mult hkq hxX
    have hvlow : S.conductor ≤ v := by
      have hq : S.inLevel S.q v := by simpa [hj_eq] using hjv
      exact (S.inLevel_q_iff.mp hq).1
    have hulow : S.mult ≤ u := S.mult_le huS hupos'
    omega
  let b : ℤ := (u : ℤ) - (i : ℤ) * (S.mult : ℤ)
  let c : ℤ := (v : ℤ) - (j : ℤ) * (S.mult : ℤ)
  have hb : b ∈ Alevel S i := by
    rw [mem_Alevel_of_lt hi_lt_q]
    exact ⟨u, (S.mem_Xlevel).mpr ⟨u_ap, hiu⟩, rfl⟩
  have hc : c ∈ Alevel S j := by
    rw [mem_Alevel_of_lt hj_lt_q]
    exact ⟨v, (S.mem_Xlevel).mpr ⟨v_ap, hjv⟩, rfl⟩
  have hbZ : (u : ℤ) = (i : ℤ) * (S.mult : ℤ) + b := by
    unfold b; ring
  have hcZ : (v : ℤ) = (j : ℤ) * (S.mult : ℤ) + c := by
    unfold c; ring
  let κ : ℤ := boxCarry S b c
  let r : ℤ := boxCarryOp S b c
  have hb_box : b ∈ Paper7.W0box S :=
    Alevel_subset_W0box (by omega) hb
  have hc_box : c ∈ Paper7.W0box S :=
    Alevel_subset_W0box (by omega) hc
  have hr_box : r ∈ Paper7.W0box S := carryOp_mem_W0box hb_box hc_box
  have ha_box : a ∈ Paper7.W0box S := Alevel_subset_W0box hkq haA
  have hxZ : (x : ℤ) = (k : ℤ) * (S.mult : ℤ) + a := hxeq
  have huvZ : ((u + v : ℕ) : ℤ) = (u : ℤ) + (v : ℤ) := by push_cast; ring
  have hxuvZ : (x : ℤ) = (u : ℤ) + (v : ℤ) := by
    rw [hxuv]
    push_cast
    ring
  have heq : (k : ℤ) * (S.mult : ℤ) + a =
      ((i : ℤ) + (j : ℤ) + κ) * (S.mult : ℤ) + r := by
    rw [← hxZ, hxuvZ, hbZ, hcZ]
    unfold κ r boxCarryOp
    ring
  set d : ℤ := ((i : ℤ) + (j : ℤ) + κ) - (k : ℤ)
  have hd_eq : a - r = d * (S.mult : ℤ) := by
    have hdist : d * (S.mult : ℤ) =
        ((i : ℤ) + (j : ℤ) + κ) * (S.mult : ℤ) -
          (k : ℤ) * (S.mult : ℤ) := by
      unfold d; ring
    linarith
  have hd0 : d = 0 := W0box_sub_mult_eq_zero hr_box ha_box hd_eq
  have har : a = r := by
    have : a - r = 0 := by rw [hd_eq, hd0, zero_mul]
    linarith
  have hk_eq : (i : ℤ) + (j : ℤ) + κ = (k : ℤ) := by
    unfold d at hd0
    linarith
  refine ⟨?_, haA⟩
  refine ⟨i, j, hi1, by omega, hj1, by omega, b, hb, c, hc, hk_eq, ?_⟩
  exact har

lemma Adec_backward {S : NS} {k : ℕ} (hkq : k ≤ S.q)
    {a : ℤ} (haA : a ∈ Alevel S k) (hterm : LevelPairTerm S k a) :
    a ∈ Adec S k := by
  rcases hterm with ⟨i, j, hi1, hiq, hj1, hjq, b, hb, c, hc, hk, rfl⟩
  have hi_lt : i < S.q := by omega
  have hj_lt : j < S.q := by omega
  -- witnesses for b and c
  rcases (mem_Alevel_of_lt hi_lt).mp hb with ⟨x1, hx1, hb_eq⟩
  rcases (mem_Alevel_of_lt hj_lt).mp hc with ⟨x2, hx2, hc_eq⟩
  have hx1S : x1 ∈ S := Xlevel_subset_S hx1
  have hx2S : x2 ∈ S := Xlevel_subset_S hx2
  have hx1pos : 0 < x1 := Paper7.Xlevel_pos_of_one_le hi1 hx1
  have hx2pos : 0 < x2 := Paper7.Xlevel_pos_of_one_le hj1 hx2
  -- witness for a in A_k
  obtain ⟨x, hxap, hxlev, hxeq, -⟩ := exists_witness_of_mem_Alevel hkq haA
  have hxX : x ∈ S.Xlevel k := (S.mem_Xlevel).mpr ⟨hxap, hxlev⟩
  -- compare x and x1 + x2
  have hx12Z : ((x1 + x2 : ℕ) : ℤ) = (k : ℤ) * (S.mult : ℤ) +
      boxCarryOp S b c := by
    have hx1eq : (x1 : ℤ) = (i : ℤ) * (S.mult : ℤ) + b := by
      rw [hb_eq]; ring
    have hx2eq : (x2 : ℤ) = (j : ℤ) * (S.mult : ℤ) + c := by
      rw [hc_eq]; ring
    have hk' : (k : ℤ) = (i : ℤ) + (j : ℤ) + boxCarry S b c := by
      linarith [hk]
    rw [Nat.cast_add, hx1eq, hx2eq]
    unfold boxCarryOp
    rw [hk']
    ring
  have hx12eq : ((x1 + x2 : ℕ) : ℤ) = (x : ℤ) := by
    rw [hx12Z, ← hxeq]
  have hx12 : x1 + x2 = x := by exact_mod_cast hx12eq
  have hxD : x ∈ Paper7.Dset S :=
    ⟨x1, x2, hx1S, hx2S, hx1pos, hx2pos, hx12.symm⟩
  exact ⟨haA, x, hxX, hxD, hxeq⟩

lemma LevelPairTerm_mem_Alevel_sum {S : NS} {k : ℕ} (hk2 : 2 ≤ k) (hkq : k ≤ S.q)
    {a : ℤ} (hterm : LevelPairTerm S k a) :
    ∃ s ≤ k, a ∈ Alevel S s := by
  rcases hterm with ⟨i, j, hi1, hiq, hj1, hjq, b, hb, c, hc, hk, rfl⟩
  have hi_lt : i < S.q := by omega
  have hj_lt : j < S.q := by omega
  rcases (mem_Alevel_of_lt hi_lt).mp hb with ⟨x1, hx1, hb_eq⟩
  rcases (mem_Alevel_of_lt hj_lt).mp hc with ⟨x2, hx2, hc_eq⟩
  have hx1S : x1 ∈ S := Xlevel_subset_S hx1
  have hx2S : x2 ∈ S := Xlevel_subset_S hx2
  have hx1pos : 0 < x1 := Paper7.Xlevel_pos_of_one_le hi1 hx1
  have hx2pos : 0 < x2 := Paper7.Xlevel_pos_of_one_le hj1 hx2
  let N : ℕ := x1 + x2
  have hNS : N ∈ S := S.add_mem hx1S hx2S
  have hx1eq : (x1 : ℤ) = (i : ℤ) * (S.mult : ℤ) + b := by
    rw [hb_eq]; ring
  have hx2eq : (x2 : ℤ) = (j : ℤ) * (S.mult : ℤ) + c := by
    rw [hc_eq]; ring
  have hk' : (k : ℤ) = (i : ℤ) + (j : ℤ) + boxCarry S b c := by
    linarith [hk]
  have hN_eq : (N : ℤ) = (k : ℤ) * (S.mult : ℤ) + boxCarryOp S b c := by
    unfold N
    rw [Nat.cast_add, hx1eq, hx2eq]
    unfold boxCarryOp
    rw [hk']
    ring
  have hbox : boxCarryOp S b c ∈ Paper7.W0box S :=
    carryOp_mem_W0box (Alevel_subset_W0box (by omega) hb)
      (Alevel_subset_W0box (by omega) hc)
  obtain ⟨s, hsle, x, hxap, hslev, hxeq, hxleN⟩ :=
    exists_apery_box_of_eq hNS hbox hN_eq
  refine ⟨s, hsle, ?_⟩
  by_cases hslt : s < S.q
  · rw [mem_Alevel_of_lt hslt]
    have hxX : x ∈ S.Xlevel s := (S.mem_Xlevel).mpr ⟨hxap, hslev⟩
    refine ⟨x, hxX, ?_⟩
    linarith [hxeq]
  · have hsq : s = S.q := by omega
    have hkq' : k = S.q := by omega
    -- then x = N, so x is decomposable
    have hxN : x = N := by
      have hxZ : (x : ℤ) = (N : ℤ) := by
        rw [hxeq, hN_eq, hsq, hkq']
      exact_mod_cast hxZ
    have hNdec : N ∈ Paper7.Dset S :=
      ⟨x1, x2, hx1S, hx2S, hx1pos, hx2pos, rfl⟩
    have hxD : x ∈ Paper7.Dset S := by rwa [hxN]
    have hxXq : x ∈ S.Xlevel S.q := by
      rw [← hsq]
      exact (S.mem_Xlevel).mpr ⟨hxap, hslev⟩
    have hxXqP : x ∈ S.XqMinusP :=
      Paper7.mem_XqMinusP_iff_Xlevel_inter_Dset.mpr ⟨hxXq, hxD⟩
    rw [hsq, mem_Alevel_q]
    have hxeq' : (x : ℤ) = (S.q : ℤ) * (S.mult : ℤ) +
        boxCarryOp S b c := by
      rw [← hsq]
      exact hxeq
    exact ⟨x, hxXqP, by linarith [hxeq']⟩

theorem thm_levelpair (S : NS) (hq : 2 ≤ S.q) :
    (∀ k, 2 ≤ k → k ≤ S.q →
      Adec S k = {a : ℤ | LevelPairTerm S k a ∧ a ∈ Alevel S k}) ∧
    (∀ a : ℤ, a ∈ Alevel S S.q ↔
      (LevelPairTerm S S.q a ∧ ∀ s, s < S.q → a ∉ Alevel S s)) ∧
    (∀ k, 2 ≤ k → k ≤ S.q → ∀ a : ℤ, LevelPairTerm S k a →
      ∃ s ≤ k, a ∈ Alevel S s) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk2 hkq
    ext a
    constructor
    · intro ha
      exact Adec_forward hk2 hkq ha
    · rintro ⟨hterm, haA⟩
      exact Adec_backward hkq haA hterm
  · intro a
    constructor
    · intro ha
      have ha_dec : a ∈ Adec S S.q := by
        rw [Adec_q_eq_Alevel_q]
        exact ha
      have hres := Adec_forward (by omega) (le_refl S.q) ha_dec
      refine ⟨hres.1, ?_⟩
      intro s hs
      have hdisj := Alevel_disjoint (S := S) (k := S.q) (l := s)
        (le_refl S.q) (by omega) (by omega)
      intro ha_s
      exact (Set.disjoint_left.mp hdisj) ha ha_s
    · rintro ⟨hterm, hnotlower⟩
      obtain ⟨s, hsle, haA⟩ :=
        LevelPairTerm_mem_Alevel_sum (by omega) (le_refl S.q) hterm
      by_cases hsq : s = S.q
      · simpa [hsq] using haA
      · exfalso
        exact hnotlower s (by omega) haA
  · intro k hk2 hkq a hterm
    exact LevelPairTerm_mem_Alevel_sum hk2 hkq hterm


/-! ## Primitive decompositions and the level window -/

lemma multiset_sum_mem_S {S : NS} {m : Multiset ℕ}
    (h : ∀ p ∈ m, p ∈ S) : m.sum ∈ S := by
  induction m using Multiset.induction_on with
  | empty =>
      rw [Multiset.sum_zero]
      exact S.zero_mem
  | cons a s ih =>
      rw [Multiset.sum_cons]
      exact S.add_mem (h a (Multiset.mem_cons_self a s))
        (ih (fun p hp => h p (Multiset.mem_cons_of_mem hp)))

lemma exists_primitive_multiset (S : NS) {x : ℕ} (hx : x ∈ S) (hpos : 0 < x) :
    ∃ m : Multiset ℕ, (∀ p ∈ m, p ∈ S.primitives) ∧ m.sum = x := by
  classical
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases hp : S.IsPrimitive x
    · refine ⟨{x}, ?_, ?_⟩
      · intro p hp'
        have : p = x := Multiset.mem_singleton.mp hp'
        subst p
        exact (S.mem_primitives).mpr hp
      · simp
    · have hxD : x ∈ Paper7.Dset S :=
        (Paper7.mem_Dset_iff_not_isPrimitive hx hpos).mpr hp
      rcases hxD with ⟨y, z, hyS, hzS, hyp, hzp, hxyz⟩
      have hypos : 0 < y := hyp
      have hzpos : 0 < z := hzp
      have hyx : y < x := by omega
      have hzx : z < x := by omega
      obtain ⟨my, hmyP, hmyS⟩ := ih y hyx hyS hypos
      obtain ⟨mz, hmzP, hmzS⟩ := ih z hzx hzS hzpos
      refine ⟨my + mz, ?_, ?_⟩
      · intro p hp'
        rw [Multiset.mem_add] at hp'
        rcases hp' with h | h
        · exact hmyP p h
        · exact hmzP p h
      · rw [Multiset.sum_add, hmyS, hmzS, hxyz]

lemma exists_left_primitive_multiset {S : NS} {x : ℕ}
    (hx : x ∈ S.apery) (hxD : x ∈ Paper7.Dset S) :
    ∃ m : Multiset ℕ,
      (∀ p ∈ m, p ∈ S.Pleft ∧ p ≠ S.mult) ∧ 2 ≤ m.card ∧ m.sum = x := by
  have hxS : x ∈ S := (S.mem_apery.mp hx).1
  have hxpos : 0 < x := by
    rcases hxD with ⟨a, b, ha, hb, hap, hbp, hsum⟩
    omega
  have hnotprim : ¬ S.IsPrimitive x :=
    (Paper7.mem_Dset_iff_not_isPrimitive hxS hxpos).mp hxD
  obtain ⟨m, hmP, hmsum⟩ := exists_primitive_multiset S hxS hxpos
  have hcard : 2 ≤ m.card := by
    by_contra hlt
    have hle : m.card ≤ 1 := by omega
    by_cases h0 : m.card = 0
    · have hm0 : m = 0 := Multiset.card_eq_zero.mp h0
      rw [hm0] at hmsum
      simp at hmsum
      omega
    · have h1 : m.card = 1 := by omega
      obtain ⟨p, hp_eq⟩ := Multiset.card_eq_one.mp h1
      rw [hp_eq] at hmsum
      simp at hmsum
      have hpP : p ∈ S.primitives := hmP p (by rw [hp_eq]; simp)
      have hpprim := (S.mem_primitives).mp hpP
      exact hnotprim (hmsum ▸ hpprim)
  refine ⟨m, ?_, hcard, hmsum⟩
  intro p hp
  have hpP : p ∈ S.primitives := hmP p hp
  have hpprim := (S.mem_primitives).mp hpP
  have hpS : p ∈ S := hpprim.1
  have hppos : 0 < p := hpprim.2.1
  have hcons := Multiset.cons_erase hp
  have hcard_erase : (m.erase p).card + 1 = m.card :=
    Multiset.card_erase_add_one hp
  have hrest_card_pos : 0 < (m.erase p).card := by omega
  have hrestS : (m.erase p).sum ∈ S := by
    apply multiset_sum_mem_S
    intro q hq
    exact ((S.mem_primitives).mp (hmP q (Multiset.mem_of_mem_erase hq))).1
  have hsum_split : x = p + (m.erase p).sum := by
    calc
      x = m.sum := hmsum.symm
      _ = (p ::ₘ m.erase p).sum := by rw [hcons]
      _ = p + (m.erase p).sum := by rw [Multiset.sum_cons]
  have hrest_pos : 0 < (m.erase p).sum := by
    rcases Multiset.card_pos_iff_exists_mem.mp hrest_card_pos with ⟨q, hq⟩
    have hqP : q ∈ S.primitives := hmP q (Multiset.mem_of_mem_erase hq)
    have hqpos : 0 < q := ((S.mem_primitives).mp hqP).2.1
    have hqle : q ≤ (m.erase p).sum := by
      have hmem := Multiset.le_sum_of_mem hq
      exact hmem
    omega
  have hp_lt_c : p < S.conductor := by
    have hx_lt : x < S.conductor + S.mult :=
      S.apery_lt_conductor_add_mult (S.mem_apery.mp hx)
    have hp_ge_m : S.mult ≤ p := S.mult_le hpS hppos
    have hrest_ge_m : S.mult ≤ (m.erase p).sum := by
      have hrestS' : (m.erase p).sum ∈ S := hrestS
      have := S.mult_le hrestS' hrest_pos
      exact this
    by_contra hge
    have hc_le_p : S.conductor ≤ p := le_of_not_gt hge
    omega
  have hp_ne_m : p ≠ S.mult := by
    intro hpm
    have hxsub : x - S.mult ∈ S := by
      have hxge : S.mult ≤ x := by
        rw [hsum_split, hpm]
        omega
      have hxsub_eq : x - S.mult = (m.erase p).sum := by
        rw [hsum_split, hpm]
        omega
      rw [hxsub_eq]
      exact hrestS
    rcases (S.mem_apery.mp hx).2 with hlt | hnot
    · have hxge : S.mult ≤ x := by rw [hsum_split, hpm]; omega
      omega
    · exact hnot hxsub
  exact ⟨(S.mem_Pleft).mpr ⟨hpP, hp_lt_c⟩, hp_ne_m⟩

lemma Pleft_mem_Plevel_levelOf {S : NS} {p : ℕ} (hp : p ∈ S.Pleft) :
    1 ≤ Paper28Section2.levelOf S p ∧
      Paper28Section2.levelOf S p ≤ S.q - 1 ∧
      p ∈ S.Plevel (Paper28Section2.levelOf S p) := by
  rcases S.mem_Pleft.mp hp with ⟨hpP, hp_lt_c⟩
  rcases S.mem_primitives.mp hpP with ⟨hpS, hppos, -⟩
  have hp_ge_m : S.mult ≤ p := S.mult_le hpS hppos
  have hcρ := S.conductor_add_rho
  have hltq : (Paper28Section2.levelOf S p) < S.q := by
    unfold Paper28Section2.levelOf
    rw [Nat.div_lt_iff_lt_mul S.mult_pos]
    omega
  have hge1 : 1 ≤ (Paper28Section2.levelOf S p) := by
    unfold Paper28Section2.levelOf
    rw [Nat.le_div_iff_mul_le S.mult_pos]
    omega
  refine ⟨hge1, by omega, ?_⟩
  rw [S.mem_Plevel]
  exact ⟨hpS, (Paper28Section2.inLevel_iff_levelOf S _ p).mpr rfl,
    (S.mem_primitives).mpr ⟨hpS, hppos, by
      intro y z hy hz hyp hzp heq
      exact (S.mem_primitives.mp hpP).2.2 y z hy hz hyp hzp heq⟩⟩

lemma sum_map_natCast (m : Multiset ℕ) :
    (m.map (fun p : ℕ => (p : ℤ))).sum = (m.sum : ℤ) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, ih]
      push_cast
      ring

lemma card_mul_le_multiset_sum (m : Multiset ℤ) {c : ℤ}
    (h : ∀ a ∈ m, c ≤ a) : (m.card : ℤ) * c ≤ m.sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
      have ha : c ≤ a := h a (Multiset.mem_cons_self a s)
      have hs : (s.card : ℤ) * c ≤ s.sum := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
      rw [Multiset.sum_cons, Multiset.card_cons]
      push_cast
      linarith

lemma multiset_sum_le_card_mul (m : Multiset ℤ) {c : ℤ}
    (h : ∀ a ∈ m, a ≤ c) : m.sum ≤ (m.card : ℤ) * c := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
      have ha : a ≤ c := h a (Multiset.mem_cons_self a s)
      have hs : s.sum ≤ (s.card : ℤ) * c := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
      rw [Multiset.sum_cons, Multiset.card_cons]
      push_cast
      linarith

lemma multiset_sum_lt_card_mul (m : Multiset ℤ) {c : ℤ} (hpos : 0 < m.card)
    (h : ∀ a ∈ m, a < c) : m.sum < (m.card : ℤ) * c := by
  induction m using Multiset.induction_on with
  | empty => simp at hpos
  | cons a s ih =>
      have ha : a < c := h a (Multiset.mem_cons_self a s)
      by_cases hs0 : s.card = 0
      · have hsempty : s = 0 := Multiset.card_eq_zero.mp hs0
        rw [hsempty]
        simp only [Multiset.sum_cons, Multiset.sum_zero, Multiset.card_cons,
          Multiset.card_zero, Nat.cast_one, zero_add, one_mul]
        simpa using ha
      · have hspos : 0 < s.card := Nat.pos_of_ne_zero hs0
        have hs := ih hspos (fun x hx => h x (Multiset.mem_cons_of_mem hx))
        rw [Multiset.sum_cons, Multiset.card_cons]
        push_cast
        linarith

lemma sum_shift_decomp (m : Multiset ℕ) (l : ℕ → ℤ) (c : ℤ) :
    (m.map (fun p : ℕ => (p : ℤ) - l p * c)).sum =
      (m.map (fun p : ℕ => (p : ℤ))).sum - (m.map l).sum * c := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, ih]
      ring

lemma multiset_map_levelOf_sum_eq {S : NS} {m : Multiset ℕ}
    (hm : ∀ p ∈ m, p ∈ S.Pleft) (i : ℕ → ℕ)
    (hlev : ∀ p ∈ m, Paper28Section2.levelOf S p = i p) :
    (m.map (fun p => (Paper28Section2.levelOf S p : ℤ))).sum =
      (m.map (fun p => (i p : ℤ))).sum := by
  congr 1
  exact Multiset.map_congr rfl (by
    intro p hp
    rw [hlev p hp])

lemma inLevel_int_bounds {S : NS} {j x : ℕ} (hx : S.inLevel j x) :
    (j : ℤ) * (S.mult : ℤ) - (S.rho : ℤ) ≤ (x : ℤ) ∧
      (x : ℤ) < ((j : ℤ) + 1) * (S.mult : ℤ) - (S.rho : ℤ) := by
  constructor
  · have h := Nat.sub_le_iff_le_add.mp hx.1
    have hz : ((j * S.mult : ℕ) : ℤ) ≤ ((x + S.rho : ℕ) : ℤ) := by exact_mod_cast h
    push_cast at hz
    linarith
  · have h := Nat.lt_sub_iff_add_lt.mp hx.2
    have hz : ((x + S.rho : ℕ) : ℤ) < (((j + 1) * S.mult : ℕ) : ℤ) := by
      exact_mod_cast h
    push_cast at hz
    linarith

lemma window_multiset {S : NS} {j : ℕ} (hjq : j ≤ S.q) {x : ℕ}
    (hx : x ∈ S.Xlevel j) (hxD : x ∈ Paper7.Dset S)
    {m : Multiset ℕ} (hmP : ∀ p ∈ m, p ∈ S.Pleft) (hmcard : 2 ≤ m.card)
    (hmsum : m.sum = x) :
    (j : ℤ) + 1 - (m.card : ℤ) ≤
        (m.map (fun p => (Paper28Section2.levelOf S p : ℤ))).sum ∧
      (m.map (fun p => (Paper28Section2.levelOf S p : ℤ))).sum ≤
        (j : ℤ) + (m.card : ℤ) - 1 ∧
      m.card ≤ j := by
  let mI : ℤ := (S.mult : ℤ)
  let rhoI : ℤ := (S.rho : ℤ)
  let l : ℕ → ℤ := fun p => (Paper28Section2.levelOf S p : ℤ)
  let I : ℤ := (m.map l).sum
  let A : ℤ := (m.map (fun p : ℕ => (p : ℤ) - l p * mI)).sum
  have hmI : 0 < mI := mult_pos_int S
  have hrho_lt_m : rhoI < mI := by
    change (S.rho : ℤ) < (S.mult : ℤ)
    exact_mod_cast S.rho_lt_mult
  have hrho_nonneg : 0 ≤ rhoI := by
    change (0 : ℤ) ≤ (S.rho : ℤ)
    positivity
  have hcardpos_nat : 0 < m.card := by omega
  have hcardpos : (0 : ℤ) < (m.card : ℤ) := by exact_mod_cast hcardpos_nat
  have hcard_ge2 : (2 : ℤ) ≤ (m.card : ℤ) := by exact_mod_cast hmcard
  -- each shifted summand lies in W0box
  have hbox : ∀ p ∈ m, ((p : ℤ) - l p * mI) ∈ Paper7.W0box S := by
    intro p hp
    have hpP := hmP p hp
    have hplev := (Pleft_mem_Plevel_levelOf hpP).2.2
    have hin : S.inLevel (Paper28Section2.levelOf S p) p :=
      (Paper28Section2.inLevel_iff_levelOf S _ p).mpr rfl
    exact Paper7.shift_mem_W0box_of_inLevel hin rfl
  -- bounds on each shifted summand
  have hlo_each : ∀ a ∈ m.map (fun p : ℕ => (p : ℤ) - l p * mI),
      -rhoI ≤ a := by
    intro a ha
    rw [Multiset.mem_map] at ha
    rcases ha with ⟨p, hp, rfl⟩
    exact (hbox p hp).1
  have hhi_each : ∀ a ∈ m.map (fun p : ℕ => (p : ℤ) - l p * mI),
      a < mI - rhoI := by
    intro a ha
    rw [Multiset.mem_map] at ha
    rcases ha with ⟨p, hp, rfl⟩
    exact (hbox p hp).2
  have hA_lower0 : (m.map (fun p : ℕ => (p : ℤ) - l p * mI)).card * (-rhoI) ≤
      A := card_mul_le_multiset_sum _ hlo_each
  have hA_lower : -((m.card : ℤ) * rhoI) ≤ A := by
    have hcardmap : (m.map (fun p : ℕ => (p : ℤ) - l p * mI)).card = m.card :=
      Multiset.card_map _ _
    rw [hcardmap] at hA_lower0
    have hneg : (m.card : ℤ) * (-rhoI) = -((m.card : ℤ) * rhoI) := by ring
    linarith
  have hA_upper0 : A <
      (m.map (fun p : ℕ => (p : ℤ) - l p * mI)).card * (mI - rhoI) := by
    apply multiset_sum_lt_card_mul
    · rw [Multiset.card_map]; exact hcardpos_nat
    · exact hhi_each
  have hcardmap : (m.map (fun p : ℕ => (p : ℤ) - l p * mI)).card = m.card :=
    Multiset.card_map _ _
  have hA_upper : A < (m.card : ℤ) * (mI - rhoI) := by
    simpa [A, hcardmap] using hA_upper0
  -- integer identity
  have hAshift := sum_shift_decomp m l mI
  have hpCast := sum_map_natCast m
  have hx_eq : (x : ℤ) = I * mI + A := by
    have hmsumZ : (m.sum : ℤ) = (x : ℤ) := by exact_mod_cast hmsum
    have h1 : A = (m.map (fun p : ℕ => (p : ℤ))).sum - I * mI := by
      simpa [A, I, l] using hAshift
    rw [hpCast, hmsumZ] at h1
    linarith
  -- level inequalities
  have hlev := inLevel_int_bounds (S := S) (j := j) (x := x) (S.mem_Xlevel.mp hx).2
  have hx_lo : (j : ℤ) * mI - rhoI ≤ (x : ℤ) := hlev.1
  have hx_hi : (x : ℤ) < ((j : ℤ) + 1) * mI - rhoI := hlev.2
  -- upper bound on I
  have hI_le : I * mI ≤ (x : ℤ) + (m.card : ℤ) * rhoI := by
    linarith
  have hprod_lt : ((m.card : ℤ) - 1) * rhoI < ((m.card : ℤ) - 1) * mI := by
    apply mul_lt_mul_of_pos_left hrho_lt_m
    linarith
  have hstep : (x : ℤ) + (m.card : ℤ) * rhoI <
      ((j : ℤ) + (m.card : ℤ)) * mI := by
    have hjplus : ((j : ℤ) + 1) * mI = (j : ℤ) * mI + mI := by ring
    have hcard_rho : (m.card : ℤ) * rhoI = rhoI + ((m.card : ℤ) - 1) * rhoI := by ring
    have hcard_m : (m.card : ℤ) * mI = mI + ((m.card : ℤ) - 1) * mI := by ring
    have hsum_m : ((j : ℤ) + (m.card : ℤ)) * mI =
        (j : ℤ) * mI + (m.card : ℤ) * mI := by ring
    linarith
  have hIm_lt : I * mI < ((j : ℤ) + (m.card : ℤ)) * mI :=
    lt_of_le_of_lt hI_le hstep
  have hI_upper : I < (j : ℤ) + (m.card : ℤ) :=
    lt_of_mul_lt_mul_right hIm_lt hmI.le
  have hI_upper' : I ≤ (j : ℤ) + (m.card : ℤ) - 1 := by omega
  -- lower bound on I
  have hnonneg_rho : 0 ≤ ((m.card : ℤ) - 1) * rhoI :=
    mul_nonneg (by linarith) hrho_nonneg
  have hA_upper' : A < (m.card : ℤ) * mI - (m.card : ℤ) * rhoI := by
    have hring : (m.card : ℤ) * (mI - rhoI) =
        (m.card : ℤ) * mI - (m.card : ℤ) * rhoI := by ring
    linarith
  have hchain : (j : ℤ) * mI - rhoI <
      I * mI + (m.card : ℤ) * mI - (m.card : ℤ) * rhoI := by
    linarith
  have hIm_gt : ((j : ℤ) - (m.card : ℤ)) * mI < I * mI := by
    have hdist : (I + (m.card : ℤ)) * mI = I * mI + (m.card : ℤ) * mI := by ring
    have hdist2 : ((j : ℤ) - (m.card : ℤ)) * mI =
        (j : ℤ) * mI - (m.card : ℤ) * mI := by ring
    have hdist3 : (m.card : ℤ) * rhoI = rhoI + ((m.card : ℤ) - 1) * rhoI := by ring
    linarith
  have hI_lower : (j : ℤ) - (m.card : ℤ) < I :=
    lt_of_mul_lt_mul_right hIm_gt hmI.le
  have hI_lower' : (j : ℤ) + 1 - (m.card : ℤ) ≤ I := by omega
  -- card ≤ j
  have hsum_ge : (m.card : ℤ) * mI ≤ (x : ℤ) := by
    have hle_each : ∀ a ∈ m.map (fun p : ℕ => (p : ℤ)), mI ≤ a := by
      intro a ha
      rw [Multiset.mem_map] at ha
      rcases ha with ⟨p, hp, rfl⟩
      have hpP := hmP p hp
      rcases S.mem_Pleft.mp hpP with ⟨hpP', -⟩
      rcases S.mem_primitives.mp hpP' with ⟨hpS, hppos, -⟩
      have hle : (S.mult : ℤ) ≤ (p : ℤ) := by exact_mod_cast S.mult_le hpS hppos
      simpa [mI] using hle
    have h := card_mul_le_multiset_sum (m.map (fun p : ℕ => (p : ℤ))) hle_each
    have hcardmap2 : (m.map (fun p : ℕ => (p : ℤ))).card = m.card :=
      Multiset.card_map _ _
    rw [hcardmap2, sum_map_natCast] at h
    have hmsumZ : (m.sum : ℤ) = (x : ℤ) := by exact_mod_cast hmsum
    linarith
  have hx_hi' : (x : ℤ) < ((j : ℤ) + 1) * mI := by linarith
  have hcard_lt : (m.card : ℤ) < (j : ℤ) + 1 := by
    have hmul_lt : (m.card : ℤ) * mI < ((j : ℤ) + 1) * mI := by linarith
    exact lt_of_mul_lt_mul_right hmul_lt hmI.le
  have hcard_le : m.card ≤ j := by
    have hcard_lt_nat : m.card < j + 1 := by exact_mod_cast hcard_lt
    omega
  exact ⟨by simpa [I, l] using hI_lower', by simpa [I, l] using hI_upper', hcard_le⟩


/-! ## Paper-facing corollaries `cor:support` and `cor:window` -/

/-- Under `α_q > 0`, some nonempty levels `1 ≤ i,j ≤ q-1` satisfy
`i+j ∈ {q-1,q,q+1}`. -/
theorem cor_support (S : NS) (hq : 2 ≤ S.q) (hα : 0 < S.alpha S.q) :
    (∃ i j : ℕ, 1 ≤ i ∧ i ≤ S.q - 1 ∧ 1 ≤ j ∧ j ≤ S.q - 1 ∧
      0 < S.alpha i ∧ 0 < S.alpha j ∧
      S.q - 1 ≤ i + j ∧ i + j ≤ S.q + 1) ∧
    (∀ i j : ℕ, ∀ κ : ℤ, (κ = -1 ∨ κ = 0 ∨ κ = 1) →
      (i : ℤ) + (j : ℤ) + κ = 4 → 1 ≤ i → i ≤ 3 → 1 ≤ j → j ≤ 3 →
      (i = 1 ∧ j = 2 ∧ κ = 1) ∨ (i = 2 ∧ j = 1 ∧ κ = 1) ∨
      (i = 1 ∧ j = 3 ∧ κ = 0) ∨ (i = 3 ∧ j = 1 ∧ κ = 0) ∨
      (i = 2 ∧ j = 2 ∧ κ = 0) ∨ (i = 2 ∧ j = 3 ∧ κ = -1) ∨
      (i = 3 ∧ j = 2 ∧ κ = -1)) := by
  constructor
  · -- `α_q > 0` gives a level-pair term at level `q`.
    have hcard : 0 < S.XqMinusP.card := by
      simpa [Paper7.alpha_q_eq_XqMinusP_card S] using hα
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hcard
    let z : ℤ := (x : ℤ) - (S.q : ℤ) * (S.mult : ℤ)
    have hzq : z ∈ Alevel S S.q := by
      rw [mem_Alevel_q]
      exact ⟨x, hx, rfl⟩
    have hterm := ((thm_levelpair S hq).2.1 z).mp hzq |>.1
    rcases hterm with ⟨i, j, hi1, hiq, hj1, hjq, b, hb, c, hc, hk, _⟩
    have hκ := carry_mem (Alevel_subset_W0box (by omega) hb)
      (Alevel_subset_W0box (by omega) hc)
    -- Positivity of `α_i` and `α_j`.
    have hαi : 0 < S.alpha i := by
      have hi_lt : i < S.q := by omega
      have hbi := hb
      rw [mem_Alevel_of_lt hi_lt] at hbi
      rcases hbi with ⟨y, hy, _⟩
      have hcardpos : 0 < (S.Xlevel i).card := Finset.card_pos.mpr ⟨y, hy⟩
      rwa [Paper7.alpha_eq_Xlevel_card S hi_lt]
    have hαj : 0 < S.alpha j := by
      have hj_lt : j < S.q := by omega
      have hbj := hc
      rw [mem_Alevel_of_lt hj_lt] at hbj
      rcases hbj with ⟨y, hy, _⟩
      have hcardpos : 0 < (S.Xlevel j).card := Finset.card_pos.mpr ⟨y, hy⟩
      rwa [Paper7.alpha_eq_Xlevel_card S hj_lt]
    refine ⟨i, j, hi1, hiq, hj1, hjq, hαi, hαj, ?_, ?_⟩
    · -- `q-1 ≤ i+j`.
      have hleZ : (S.q : ℤ) - 1 ≤ (i : ℤ) + (j : ℤ) := by
        rcases hκ with h | h | h <;> linarith
      have hcast : ((S.q - 1 : ℕ) : ℤ) = (S.q : ℤ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ S.q)]
        norm_num
      rw [← hcast] at hleZ
      exact_mod_cast hleZ
    · -- `i+j ≤ q+1`.
      have hleZ : (i : ℤ) + (j : ℤ) ≤ (S.q : ℤ) + 1 := by
        rcases hκ with h | h | h <;> linarith
      exact_mod_cast hleZ
  · -- The q=4 carry table (pure arithmetic).
    intro i j κ hκ heq hi1 hi3 hj1 hj3
    have hi : i = 1 ∨ i = 2 ∨ i = 3 := by omega
    have hj : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;> omega


end Paper9
end NumericalSemigroup
