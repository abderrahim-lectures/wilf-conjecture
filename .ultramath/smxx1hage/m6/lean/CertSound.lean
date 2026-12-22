import NumericalSemigroup.Basic
import Mathlib
import FiniteCert

/-!
# Finite certificate soundness for concrete numerical semigroups

`CertData` packages the claimed invariants of a concrete semigroup
`S = L ∪ [c,∞)`.  `Check d` is a decidable predicate whose finite checks
are evaluated in the kernel by `native_decide`.  `Check.sound` proves that
`Check d` implies all the `NS`-level invariants (`W0`, `W`, profile,
alpha, dq, ...) from the definitions.
-/

namespace Support12Cert

open NumericalSemigroup

structure CertData where
  c : ℕ
  m : ℕ
  q : ℕ
  rho : ℕ
  L : Finset ℕ
  A : Finset ℕ
  P : Finset ℕ
  p : List ℕ
  pq : ℕ
  dq : ℕ
  Lcard : ℕ
  W0 : ℤ
  W : ℤ

/-- Explicit predicate: `x` is an Apéry element for conductor `c`,
multiplicity `m`, below-conductor set `L`. -/
def IsAperyCheck (L : Finset ℕ) (c m x : ℕ) : Prop :=
  (x ∈ L ∨ c ≤ x) ∧ (x < m ∨ ¬ (x - m ∈ L ∨ c ≤ x - m))

/-- Explicit predicate: `x` is primitive for `S = L ∪ [c,∞)`. -/
def IsPrimCheck (L : Finset ℕ) (c x : ℕ) : Prop :=
  (x ∈ L ∨ c ≤ x) ∧ 0 < x ∧
    ∀ y ∈ L, 0 < y → y < x →
      (x - y ∈ L ∨ c ≤ x - y) → 0 < x - y → False

def pLevelCount (m rho : ℕ) (P : Finset ℕ) (j : ℕ) : ℕ :=
  (P.filter (fun x => j * m - rho ≤ x ∧ x < (j + 1) * m - rho)).card

def pListComp (m rho q : ℕ) (P : Finset ℕ) : List ℕ :=
  (List.range' 1 (q - 1)).map (fun j => pLevelCount m rho P j)

def aLevelCount (m rho : ℕ) (A : Finset ℕ) (j : ℕ) : ℕ :=
  (A.filter (fun x => j * m - rho ≤ x ∧ x < (j + 1) * m - rho)).card

def alphaQComp (m rho q : ℕ) (A P : Finset ℕ) : ℕ :=
  ((A.filter (fun x => q * m - rho ≤ x ∧ x < (q + 1) * m - rho)).filter
    (fun x => x ∉ P)).card

def dqComp (c m : ℕ) (P : Finset ℕ) : ℕ :=
  ((Finset.Ico c (c + m)).filter (fun x => x ∉ P)).card

def nComp (c : ℕ) (P : Finset ℕ) : ℕ :=
  (P.filter (fun x => x < c)).card

def CheckBasic (d : CertData) : Prop :=
  0 < d.c ∧ 0 < d.m ∧ 1 ≤ d.q ∧ d.rho < d.m ∧ d.c + d.rho = d.q * d.m ∧
  (d.c + d.m - 1) / d.m = d.q

def CheckL (d : CertData) : Prop :=
  (∀ x ∈ d.L, x < d.c) ∧ 0 ∈ d.L ∧
  (∀ x ∈ d.L, ∀ y ∈ d.L, x + y ∈ d.L ∨ d.c ≤ x + y) ∧
  d.c - 1 ∉ d.L ∧ d.m ∈ d.L ∧ (∀ x ∈ d.L, x = 0 ∨ d.m ≤ x)

def CheckA (d : CertData) : Prop :=
  (∀ x ∈ d.A, x < d.c + d.m) ∧
  (∀ x ∈ Finset.range (d.c + d.m), IsAperyCheck d.L d.c d.m x ↔ x ∈ d.A)

def CheckP (d : CertData) : Prop :=
  (∀ x ∈ d.P, x < d.c + d.m) ∧
  (∀ x ∈ Finset.range (d.c + d.m), IsPrimCheck d.L d.c x ↔ x ∈ d.P)

def CheckCounts (d : CertData) : Prop :=
  pListComp d.m d.rho d.q d.P = d.p ∧ d.p.length = d.q - 1 ∧
  d.pq = pLevelCount d.m d.rho d.P d.q ∧
  d.dq = dqComp d.c d.m d.P ∧
  d.Lcard = d.L.card ∧
  d.p.sum = nComp d.c d.P

def CheckW (d : CertData) : Prop :=
  d.W0 = (d.p.sum : ℤ) * (d.L.card : ℤ) - (d.q : ℤ) * (d.dq : ℤ) + (d.rho : ℤ) ∧
  d.W = (d.P.card : ℤ) * (d.L.card : ℤ) - (d.c : ℤ)

def Check (d : CertData) : Prop :=
  CheckBasic d ∧ CheckL d ∧ CheckA d ∧ CheckP d ∧ CheckCounts d ∧ CheckW d

instance CertData.decidableCheck (d : CertData) : Decidable (Check d) := by
  haveI h1 : Decidable (CheckBasic d) := by unfold CheckBasic; infer_instance
  haveI h2 : Decidable (CheckL d) := by unfold CheckL; infer_instance
  haveI h3 : Decidable (CheckA d) := by unfold CheckA IsAperyCheck; infer_instance
  haveI h4 : Decidable (CheckP d) := by unfold CheckP IsPrimCheck; infer_instance
  haveI h5 : Decidable (CheckCounts d) := by
    unfold CheckCounts pListComp pLevelCount dqComp nComp; infer_instance
  haveI h6 : Decidable (CheckW d) := by unfold CheckW; infer_instance
  unfold Check
  infer_instance

lemma Check.c_pos {d : CertData} (h : Check d) : 0 < d.c := h.1.1
lemma Check.m_pos {d : CertData} (h : Check d) : 0 < d.m := h.1.2.1
lemma Check.q_pos {d : CertData} (h : Check d) : 1 ≤ d.q := h.1.2.2.1
lemma Check.rho_lt_m {d : CertData} (h : Check d) : d.rho < d.m := h.1.2.2.2.1
lemma Check.c_add_rho {d : CertData} (h : Check d) : d.c + d.rho = d.q * d.m := h.1.2.2.2.2.1
lemma Check.div_eq_q {d : CertData} (h : Check d) : (d.c + d.m - 1) / d.m = d.q := h.1.2.2.2.2.2
lemma Check.L_lt {d : CertData} (h : Check d) : ∀ x ∈ d.L, x < d.c := h.2.1.1
lemma Check.L_zero {d : CertData} (h : Check d) : 0 ∈ d.L := h.2.1.2.1
lemma Check.L_closure {d : CertData} (h : Check d) :
    ∀ x ∈ d.L, ∀ y ∈ d.L, x + y ∈ d.L ∨ d.c ≤ x + y := h.2.1.2.2.1
lemma Check.c_sub_one_notin_L {d : CertData} (h : Check d) : d.c - 1 ∉ d.L := h.2.1.2.2.2.1
lemma Check.m_mem_L {d : CertData} (h : Check d) : d.m ∈ d.L := h.2.1.2.2.2.2.1
lemma Check.L_min {d : CertData} (h : Check d) :
    ∀ x ∈ d.L, x = 0 ∨ d.m ≤ x := h.2.1.2.2.2.2.2
lemma Check.A_lt {d : CertData} (h : Check d) : ∀ x ∈ d.A, x < d.c + d.m := h.2.2.1.1
lemma Check.A_check {d : CertData} (h : Check d) :
    ∀ x ∈ Finset.range (d.c + d.m), IsAperyCheck d.L d.c d.m x ↔ x ∈ d.A := h.2.2.1.2
lemma Check.P_lt {d : CertData} (h : Check d) : ∀ x ∈ d.P, x < d.c + d.m := h.2.2.2.1.1
lemma Check.P_check {d : CertData} (h : Check d) :
    ∀ x ∈ Finset.range (d.c + d.m), IsPrimCheck d.L d.c x ↔ x ∈ d.P := h.2.2.2.1.2
lemma Check.pList_eq {d : CertData} (h : Check d) :
    pListComp d.m d.rho d.q d.P = d.p := h.2.2.2.2.1.1
lemma Check.pList_len {d : CertData} (h : Check d) : d.p.length = d.q - 1 := h.2.2.2.2.1.2.1
lemma Check.pq_eq {d : CertData} (h : Check d) :
    d.pq = pLevelCount d.m d.rho d.P d.q := h.2.2.2.2.1.2.2.1
lemma Check.dq_eq {d : CertData} (h : Check d) :
    d.dq = dqComp d.c d.m d.P := h.2.2.2.2.1.2.2.2.1
lemma Check.Lcard_eq {d : CertData} (h : Check d) : d.Lcard = d.L.card := h.2.2.2.2.1.2.2.2.2.1
lemma Check.p_sum_eq_n {d : CertData} (h : Check d) :
    d.p.sum = nComp d.c d.P := h.2.2.2.2.1.2.2.2.2.2
lemma Check.W0_eq {d : CertData} (h : Check d) :
    d.W0 = (d.p.sum : ℤ) * (d.L.card : ℤ) - (d.q : ℤ) * (d.dq : ℤ) + (d.rho : ℤ) :=
  h.2.2.2.2.2.1
lemma Check.W_eq {d : CertData} (h : Check d) :
    d.W = (d.P.card : ℤ) * (d.L.card : ℤ) - (d.c : ℤ) := h.2.2.2.2.2.2

/-- The semigroup attached to a verified certificate. -/
noncomputable def certNS (d : CertData) (h : Check d) : NS :=
  mkNS d.c d.L
    (h.L_lt)
    (h.L_zero)
    (h.L_closure)
    ⟨d.c - 1, by have := h.c_pos; omega, h.c_sub_one_notin_L⟩

lemma certNS_mem (d : CertData) (h : Check d) (n : ℕ) :
    n ∈ certNS d h ↔ n ∈ d.L ∨ d.c ≤ n := Iff.rfl

lemma mult_check (d : CertData) (h : Check d) : (certNS d h).mult = d.m := by
  apply mult_eq_of_below
    (S := certNS d h) (c := d.c) (m := d.m) (L := d.L)
  · intro n; rfl
  · exact h.m_mem_L
  · exact h.m_pos
  · exact h.L_lt d.m h.m_mem_L
  · intro x hx hxpos
    rcases h.L_min x hx with hzero | hge
    · omega
    · exact hge

lemma frob_conductor_check (d : CertData) (h : Check d) :
    (certNS d h).frob = d.c - 1 ∧ (certNS d h).conductor = d.c := by
  apply frob_conductor_eq
    (S := certNS d h) (c := d.c) (L := d.L)
  · intro n; rfl
  · exact h.c_pos
  · exact h.c_sub_one_notin_L

lemma L_eq_check (d : CertData) (h : Check d) : (certNS d h).L = d.L :=
  L_eq_of_below (S := certNS d h) (c := d.c) (L := d.L)
    (fun n => Iff.rfl) (frob_conductor_check d h).2 h.L_lt

lemma q_eq_check (d : CertData) (h : Check d) : (certNS d h).q = d.q := by
  unfold NS.q
  rw [(frob_conductor_check d h).2, mult_check d h]
  exact h.div_eq_q

lemma rho_eq_check (d : CertData) (h : Check d) : (certNS d h).rho = d.rho := by
  unfold NS.rho
  rw [q_eq_check d h, mult_check d h, (frob_conductor_check d h).2]
  have hsum : d.c + d.rho = d.q * d.m := h.c_add_rho
  omega

/-- The check predicate matches `NS.IsApery`. -/
lemma isApery_iff_check {d : CertData} {h : Check d} {x : ℕ} :
    (certNS d h).IsApery x ↔ IsAperyCheck d.L d.c d.m x := by
  unfold NS.IsApery IsAperyCheck
  rw [certNS_mem, mult_check]
  simp [certNS_mem]

/-- The check predicate matches `NS.IsPrimitive`. -/
lemma isPrimitive_iff_check {d : CertData} {h : Check d} {x : ℕ}
    (hcm : d.m < d.c) :
    (certNS d h).IsPrimitive x ↔ IsPrimCheck d.L d.c x := by
  unfold NS.IsPrimitive IsPrimCheck
  constructor
  · rintro ⟨hxS, hxpos, hno⟩
    refine ⟨by simpa [certNS_mem] using hxS, hxpos, ?_⟩
    intro y hyL hyp hyx hxyS hxypos
    have hyS : y ∈ certNS d h := by
      rw [certNS_mem]; exact Or.inl hyL
    have hxeq : x = y + (x - y) := by omega
    exact hno y (x - y) hyS (by simpa [certNS_mem] using hxyS) hyp hxypos hxeq
  · rintro ⟨hxS, hxpos, hno⟩
    have hxcm : x < d.c + d.m := by
      by_contra hge
      have hge' : d.c + d.m ≤ x := Nat.le_of_not_lt hge
      exact hno d.m h.m_mem_L h.m_pos (by omega) (Or.inr (by omega)) (by omega)
    refine ⟨by simpa [certNS_mem] using hxS, hxpos, ?_⟩
    intro y z hyS hzS hyp hzp heq
    by_cases hyc : y < d.c
    · have hyL : y ∈ d.L := by
        rcases (certNS_mem d h y).mp hyS with h | h
        · exact h
        · omega
      have hxy : x - y = z := by omega
      have hzL : x - y ∈ d.L ∨ d.c ≤ x - y := by
        rw [hxy]
        exact (certNS_mem d h z).mp hzS
      exact hno y hyL hyp (by omega) hzL (by omega)
    · have hyc' : d.c ≤ y := Nat.le_of_not_lt hyc
      have hzc : z < d.c := by
        by_contra hzge
        have hzc' : d.c ≤ z := Nat.le_of_not_lt hzge
        have : 2 * d.c ≤ x := by omega
        omega
      have hzL : z ∈ d.L := by
        rcases (certNS_mem d h z).mp hzS with h | h
        · exact h
        · omega
      have hxz : x - z = y := by omega
      have hyL : x - z ∈ d.L ∨ d.c ≤ x - z := by
        rw [hxz]
        exact (certNS_mem d h y).mp hyS
      exact hno z hzL hzp (by omega) hyL (by omega)

lemma apery_eq_check (d : CertData) (h : Check d) :
    (certNS d h).apery = d.A := by
  ext x
  rw [(certNS d h).mem_apery]
  by_cases hx : x < d.c + d.m
  · have hxr : x ∈ Finset.range (d.c + d.m) := by simpa using hx
    rw [isApery_iff_check, h.A_check x hxr]
  · have hxge : d.c + d.m ≤ x := Nat.le_of_not_gt hx
    have hnotA : x ∉ d.A := by
      intro hxA
      exact (Nat.not_lt_of_ge hxge) (h.A_lt x hxA)
    have hnotAp : ¬ (certNS d h).IsApery x := by
      intro hap
      have hlt := (certNS d h).apery_lt_conductor_add_mult hap
      rw [frob_conductor_check d h |>.2, mult_check d h] at hlt
      exact (Nat.not_lt_of_ge hxge) hlt
    simp [hnotA, hnotAp]

lemma primitives_eq_check (d : CertData) (h : Check d) :
    (certNS d h).primitives = d.P := by
  have hcm : d.m < d.c := h.L_lt d.m h.m_mem_L
  ext x
  rw [(certNS d h).mem_primitives]
  by_cases hx : x < d.c + d.m
  · have hxr : x ∈ Finset.range (d.c + d.m) := by simpa using hx
    rw [isPrimitive_iff_check hcm, h.P_check x hxr]
  · have hxge : d.c + d.m ≤ x := Nat.le_of_not_gt hx
    have hnotP : x ∉ d.P := by
      intro hxP
      exact (Nat.not_lt_of_ge hxge) (h.P_lt x hxP)
    have hnotPrim : ¬ (certNS d h).IsPrimitive x := by
      intro hp
      have hlt := (certNS d h).primitive_lt_conductor_add_mult hp
      rw [frob_conductor_check d h |>.2, mult_check d h] at hlt
      exact (Nat.not_lt_of_ge hxge) hlt
    simp [hnotP, hnotPrim]

lemma Pleft_eq_check (d : CertData) (h : Check d) :
    (certNS d h).Pleft = d.P.filter (fun x => x < d.c) := by
  ext x
  rw [(certNS d h).mem_Pleft, primitives_eq_check d h, (frob_conductor_check d h).2]
  simp [Finset.mem_filter]

lemma p_eq_count (d : CertData) (h : Check d) (j : ℕ) :
    (certNS d h).p j = pLevelCount d.m d.rho d.P j := by
  unfold NS.p pLevelCount
  congr 1
  ext x
  rw [(certNS d h).mem_Plevel, primitives_eq_check d h, Finset.mem_filter]
  constructor
  · rintro ⟨hS, hlev, hPrim⟩
    refine ⟨hPrim, ?_⟩
    unfold NS.inLevel at hlev
    rwa [mult_check d h, rho_eq_check d h] at hlev
  · rintro ⟨hPrim, hlev⟩
    have hPS : x ∈ (certNS d h).primitives := by
      rw [primitives_eq_check d h]
      exact hPrim
    have hPS' := (certNS d h).mem_primitives.mp hPS
    have hPSd : x ∈ d.P := by
      rw [← primitives_eq_check d h]
      exact hPS
    refine ⟨hPS'.1, ?_, hPSd⟩
    unfold NS.inLevel
    rwa [mult_check d h, rho_eq_check d h]

lemma alpha_eq_count (d : CertData) (h : Check d) (i : ℕ) (hi : i < d.q) :
    (certNS d h).alpha i = aLevelCount d.m d.rho d.A i := by
  have hiq : i < (certNS d h).q := by rwa [q_eq_check d h]
  unfold NS.alpha aLevelCount
  rw [if_pos hiq]
  congr 1
  ext x
  simp only [Finset.mem_filter]
  rw [(certNS d h).mem_Xlevel, apery_eq_check d h]
  constructor
  · rintro ⟨hA, hlev⟩
    refine ⟨hA, ?_⟩
    unfold NS.inLevel at hlev
    rw [mult_check d h, rho_eq_check d h] at hlev
    exact hlev
  · rintro ⟨hA, hlev⟩
    refine ⟨hA, ?_⟩
    unfold NS.inLevel
    rw [mult_check d h, rho_eq_check d h]
    exact hlev

lemma alpha_q_eq_count (d : CertData) (h : Check d) :
    (certNS d h).alpha d.q = alphaQComp d.m d.rho d.q d.A d.P := by
  unfold NS.alpha alphaQComp
  rw [q_eq_check d h]
  simp only [lt_self_iff_false, ite_false, ite_true]
  unfold NS.XqMinusP
  congr 1
  ext x
  simp only [Finset.mem_filter]
  rw [(certNS d h).mem_Xlevel, apery_eq_check d h, primitives_eq_check d h]
  constructor
  · rintro ⟨⟨hA, hlev⟩, hnotP⟩
    refine ⟨⟨hA, ?_⟩, hnotP⟩
    unfold NS.inLevel at hlev
    rwa [q_eq_check d h, mult_check d h, rho_eq_check d h] at hlev
  · rintro ⟨⟨hA, hlev⟩, hnotP⟩
    refine ⟨⟨hA, ?_⟩, hnotP⟩
    unfold NS.inLevel
    rw [q_eq_check d h, mult_check d h, rho_eq_check d h]
    exact hlev

lemma dq_eq_check (d : CertData) (h : Check d) : (certNS d h).dq = d.dq := by
  rw [h.dq_eq]
  unfold NS.dq NS.Dq dqComp
  rw [(certNS d h).levelFinset_q_eq, (frob_conductor_check d h).2,
    mult_check d h, primitives_eq_check d h]

lemma W0_eq_check (d : CertData) (h : Check d) : (certNS d h).W0 = d.W0 := by
  unfold NS.W0
  rw [Pleft_eq_check d h, L_eq_check d h, q_eq_check d h, dq_eq_check d h, rho_eq_check d h]
  have hPleft : (d.P.filter (fun x => x < d.c)).card = d.p.sum := by
    rw [h.p_sum_eq_n]
    rfl
  rw [hPleft]
  exact (h.W0_eq).symm

lemma W_eq_check (d : CertData) (h : Check d) : (certNS d h).W = d.W := by
  unfold NS.W
  rw [NS.embeddingDim, primitives_eq_check d h, L_eq_check d h,
    (frob_conductor_check d h).2]
  exact (h.W_eq).symm

/-- Bundled soundness conclusion. -/
structure Invariants (d : CertData) (S : NS) : Prop where
  mult_eq : S.mult = d.m
  cond_eq : S.conductor = d.c
  q_eq : S.q = d.q
  rho_eq : S.rho = d.rho
  L_eq : S.L = d.L
  apery_eq : S.apery = d.A
  prim_eq : S.primitives = d.P
  Pleft_eq : S.Pleft = d.P.filter (fun x => x < d.c)
  p_eq : ∀ j, 1 ≤ j → j ≤ d.q - 1 → S.p j = pLevelCount d.m d.rho d.P j
  pq_eq : S.p d.q = d.pq
  alpha_eq : ∀ i, 1 ≤ i → i < d.q → S.alpha i = aLevelCount d.m d.rho d.A i
  alphaq_eq : S.alpha d.q = alphaQComp d.m d.rho d.q d.A d.P
  dq_eq : S.dq = d.dq
  W0_eq : S.W0 = d.W0
  W_eq : S.W = d.W

theorem Check.sound (d : CertData) (h : Check d) : Invariants d (certNS d h) where
  mult_eq := mult_check d h
  cond_eq := (frob_conductor_check d h).2
  q_eq := q_eq_check d h
  rho_eq := rho_eq_check d h
  L_eq := L_eq_check d h
  apery_eq := apery_eq_check d h
  prim_eq := primitives_eq_check d h
  Pleft_eq := Pleft_eq_check d h
  p_eq := fun j _ _ => p_eq_count d h j
  pq_eq := by
    rw [p_eq_count d h d.q]
    exact h.pq_eq.symm
  alpha_eq := fun i _ hi => alpha_eq_count d h i hi
  alphaq_eq := alpha_q_eq_count d h
  dq_eq := dq_eq_check d h
  W0_eq := W0_eq_check d h
  W_eq := W_eq_check d h

end Support12Cert
