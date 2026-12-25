import Mathlib

/-!
# Recalled source inequalities for zero-dimensional monomial ideals

This file discharges the recalled Section 4 inputs of Paper 30
(`papers/wilf-monomial-apery.tex`, labels `rec:s4-lem45`, `rec:s4-thm47`,
`rec:s4-lem48`, `rec:s4-prop410`, `rec:s4-prop71`) in the combinatorial
model of exponent vectors of monomials of `k[x_1,...,x_d]`.

A zero-dimensional monomial ideal `I` is represented by its upward-closed
exponent set `I : Set (Fin d → ℕ)` with pure bounds `a : Fin d → ℕ`
(`a i`-th pure power of variable `i` lies in `I`).  The colength `ℓ(R/I)` is
the number of standard monomials (`stdCard`), and `ℓ(I/I²)` is the number of
monomials in `I` but not in `I²` (`ell2Card`).

The main results are the monomial form of Theorem 4.7
(`d * ℓ(R/I) ≤ ℓ(I/I²)`), the colon-ideal injection of Lemma 4.8, and the
supporting exact-sequence cardinality identities, all proved by finite
combinatorics with no axioms beyond the standard three.
-/

open scoped BigOperators

namespace Paper30Recalled

noncomputable section

variable {d : ℕ}

/-- Exponent vectors in `d` variables. -/
abbrev Vec (d : ℕ) := Fin d → ℕ

/-- The box `[0, a_1) × ... × [0, a_d)`. -/
def box (a : Vec d) : Finset (Vec d) :=
  Fintype.piFinset fun i => Finset.range (a i)

@[simp] lemma mem_box {a u : Vec d} : u ∈ box a ↔ ∀ i, u i < a i := by
  simp [box]

/-- Coordinatewise doubling. -/
def dbl (a : Vec d) : Vec d := fun i => 2 * a i

/-- Upward closedness of an exponent set (monomial ideal). -/
def Up (I : Set (Vec d)) : Prop := ∀ u v : Vec d, u ≤ v → u ∈ I → v ∈ I

/-- Pure bounds: every pure power `a i` of variable `i` lies in `I`. -/
def PureBound (I : Set (Vec d)) (a : Vec d) : Prop :=
  ∀ i, (Pi.single i (a i) : Vec d) ∈ I

/-- The exponent set of `I²`. -/
def I2 (I : Set (Vec d)) : Set (Vec d) :=
  {u | ∃ v w : Vec d, v ∈ I ∧ w ∈ I ∧ v + w = u}

/-- Standard monomials of `R/I` represented inside the box. -/
def stdSet (I : Set (Vec d)) (a : Vec d) : Finset (Vec d) := by
  classical
  exact (box a).filter (fun u => u ∉ I)

/-- Monomials of `I \ I²` represented inside the doubled box. -/
def ell2Set (I : Set (Vec d)) (a : Vec d) : Finset (Vec d) := by
  classical
  exact (box (dbl a)).filter (fun u => u ∈ I ∧ u ∉ I2 I)

def stdCard (I : Set (Vec d)) (a : Vec d) : ℕ := (stdSet I a).card

def ell2Card (I : Set (Vec d)) (a : Vec d) : ℕ := (ell2Set I a).card

lemma I2_up {I : Set (Vec d)} (hup : Up I) : Up (I2 I) := by
  rintro u v huv ⟨p, q, hp, hq, rfl⟩
  refine ⟨p, fun i => q i + (v i - (p i + q i)), hp, ?_, ?_⟩
  · apply hup q
    · intro i
      exact Nat.le_add_right _ _
    · exact hq
  · funext i
    have h : p i + q i ≤ v i := huv i
    show p i + (q i + (v i - (p i + q i))) = v i
    omega

lemma I2_subset {I : Set (Vec d)} (hup : Up I) : I2 I ⊆ I := by
  rintro u ⟨p, q, hp, -, rfl⟩
  exact hup p (p + q) (fun i => Nat.le_add_right _ _) hp

lemma Up_mem_of_pure {I : Set (Vec d)} (hup : Up I) {a : Vec d} (hp : PureBound I a)
    {i₀ : Fin d} {u : Vec d} (h : ∀ i, a i ≤ u i) : u ∈ I := by
  have hle : (Pi.single i₀ (a i₀) : Vec d) ≤ u := by
    intro j
    by_cases hji : j = i₀
    · subst hji; simpa using h j
    · simp [Pi.single_eq_of_ne hji]
  exact hup _ _ hle (hp i₀)

lemma mem_stdSet_iff {I : Set (Vec d)} (hup : Up I) {a : Vec d} (hp : PureBound I a)
    {u : Vec d} : u ∈ stdSet I a ↔ u ∉ I := by
  classical
  unfold stdSet
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro hu
    refine Finset.mem_filter.mpr ⟨?_, hu⟩
    rw [mem_box]
    intro i
    by_contra hlt
    have hlt' : a i ≤ u i := Nat.le_of_not_lt hlt
    have hle : (Pi.single i (a i) : Vec d) ≤ u := by
      intro j
      by_cases hji : j = i
      · subst hji; simp only [Pi.single_eq_same]; exact hlt'
      · simp [Pi.single_eq_of_ne hji]
    exact hu (hup _ _ hle (hp i))

lemma mem_I2_of_pure_ge {I : Set (Vec d)} (hup : Up I) {a : Vec d} (hp : PureBound I a)
    {u : Vec d} (i : Fin d) (hi : 2 * a i ≤ u i) : u ∈ I2 I := by
  refine ⟨Pi.single i (a i), u - Pi.single i (a i), hp i, ?_, ?_⟩
  · apply hup (Pi.single i (a i))
    · intro j
      by_cases hji : j = i
      · subst hji
        simp only [Pi.sub_apply, Pi.single_eq_same]
        omega
      · simp [Pi.single_eq_of_ne hji]
    · exact hp i
  · funext j
    by_cases hji : j = i
    · subst hji
      simp only [Pi.add_apply, Pi.single_eq_same, Pi.sub_apply]
      omega
    · simp [Pi.single_eq_of_ne hji]

lemma lt_dbl_of_not_mem_I2 {I : Set (Vec d)} (hup : Up I) {a : Vec d} (hp : PureBound I a)
    {u : Vec d} (hu : u ∉ I2 I) : ∀ i, u i < 2 * a i := by
  intro i
  by_contra hlt
  exact hu (mem_I2_of_pure_ge hup hp i (Nat.le_of_not_lt hlt))

lemma mem_ell2Set_iff {I : Set (Vec d)} (hup : Up I) {a : Vec d} (hp : PureBound I a)
    {u : Vec d} : u ∈ ell2Set I a ↔ u ∈ I ∧ u ∉ I2 I := by
  classical
  unfold ell2Set
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · rintro ⟨huI, hu2⟩
    refine Finset.mem_filter.mpr ⟨?_, huI, hu2⟩
    rw [mem_box]
    intro i
    exact lt_dbl_of_not_mem_I2 hup hp hu2 i

lemma stdCard_eq_zero_of_mem_zero {I : Set (Vec d)} (hup : Up I) {a : Vec d}
    (h0 : (0 : Vec d) ∈ I) : stdCard I a = 0 := by
  classical
  unfold stdCard stdSet
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro u _ hu
  exact hu (hup 0 u (fun i => Nat.zero_le _) h0)

lemma ell2Card_eq_zero_of_mem_zero {I : Set (Vec d)} (hup : Up I) {a : Vec d}
    (h0 : (0 : Vec d) ∈ I) : ell2Card I a = 0 := by
  classical
  unfold ell2Card ell2Set
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro u _ ⟨huI, hu2⟩
  exact hu2 ⟨u, 0, huI, h0, by simp⟩

/-! ## Splitting off the last variable -/

/-- The last coordinate unit vector. -/
def eLast (d : ℕ) : Vec (d+1) := Pi.single (Fin.last d) 1

/-- Extend a `d`-vector by a last coordinate. -/
def snocVec {d : ℕ} (v : Vec d) (k : ℕ) : Vec (d+1) := Fin.snoc (α := fun _ => ℕ) v k

@[simp] lemma snocVec_castSucc {d : ℕ} (v : Vec d) (k : ℕ) (i : Fin d) :
    snocVec v k i.castSucc = v i := by
  simp [snocVec]

@[simp] lemma snocVec_last {d : ℕ} (v : Vec d) (k : ℕ) : snocVec v k (Fin.last d) = k := by
  simp [snocVec]

lemma snocVec_init {d : ℕ} (u : Vec (d+1)) :
    snocVec (Fin.init u) (u (Fin.last d)) = u := by
  ext j
  refine Fin.lastCases ?_ ?_ j
  · simp
  · intro i
    rw [snocVec_castSucc]
    rfl

lemma snocVec_init_zero {d : ℕ} (u : Vec (d+1)) (h : u (Fin.last d) = 0) :
    snocVec (Fin.init u) 0 = u := by
  ext j
  refine Fin.lastCases ?_ ?_ j
  · simp [h]
  · intro i; simp only [snocVec_castSucc]; rfl

lemma snocVec_le {d : ℕ} {v v' : Vec d} {k k' : ℕ} (hv : v ≤ v') (hk : k ≤ k') :
    snocVec v k ≤ snocVec v' k' := by
  intro j
  refine Fin.lastCases ?_ ?_ j
  · simp [hk]
  · intro i
    simp [hv i]

lemma snocVec_single_castSucc {d : ℕ} (i : Fin d) (x : ℕ) :
    snocVec (Pi.single i x : Vec d) 0 = (Pi.single i.castSucc x : Vec (d+1)) := by
  ext j
  refine Fin.lastCases ?_ ?_ j
  · simp
  · intro i'
    by_cases h : i' = i
    · subst h; simp
    · have h' : i'.castSucc ≠ i.castSucc := fun hh => h (Fin.castSucc_inj.mp hh)
      simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h']

@[simp] lemma eLast_last (d : ℕ) : eLast d (Fin.last d) = 1 := by
  simp [eLast]

@[simp] lemma eLast_castSucc (d : ℕ) (i : Fin d) : eLast d i.castSucc = 0 := by
  simp [eLast]

lemma add_eLast_last {d : ℕ} (u : Vec (d+1)) :
    (u + eLast d) (Fin.last d) = u (Fin.last d) + 1 := by
  simp [eLast]

/-- Drop the last variable. -/
def cutInit (I : Set (Vec (d+1))) : Set (Vec d) := {v | snocVec v 0 ∈ I}

/-- Colon ideal `I : y` where `y` is the last variable. -/
def cutColon (I : Set (Vec (d+1))) : Set (Vec (d+1)) := {w | w + eLast d ∈ I}

lemma cutInit_up {I : Set (Vec (d+1))} (hup : Up I) : Up (cutInit I) := by
  intro v v' hvv hv
  exact hup _ _ (snocVec_le hvv (Nat.le_refl 0)) hv

lemma cutInit_pure {I : Set (Vec (d+1))} {a : Vec (d+1)} (hp : PureBound I a) :
    PureBound (cutInit I) (Fin.init a) := by
  intro i
  change snocVec (Pi.single i (Fin.init a i) : Vec d) 0 ∈ I
  rw [show (Fin.init a) i = a i.castSucc from rfl]
  rw [snocVec_single_castSucc]
  exact hp i.castSucc

lemma cutColon_up {I : Set (Vec (d+1))} (hup : Up I) : Up (cutColon I) := by
  intro u v huv hu
  change (u + eLast d) ∈ I at hu
  change (v + eLast d) ∈ I
  exact hup _ _ (fun i => by
    show u i + eLast d i ≤ v i + eLast d i
    exact Nat.add_le_add_right (huv i) (eLast d i)) hu

lemma cutColon_pure {I : Set (Vec (d+1))} {a : Vec (d+1)} (hup : Up I) (hp : PureBound I a) :
    PureBound (cutColon I) a := by
  intro i
  change (Pi.single i (a i) : Vec (d+1)) + eLast d ∈ I
  apply hup (Pi.single i (a i))
  · intro j
    exact Nat.le_add_right _ _
  · exact hp i

/-- **Exact sequence cardinality identity**: `ℓ(R/I) = ℓ(R/(I:y)) + ℓ(R/I')`. -/
theorem stdCard_decomp (I : Set (Vec (d+1))) (a : Vec (d+1))
    (hup : Up I) (hp : PureBound I a) :
    stdCard I a = stdCard (cutColon I) a + stdCard (cutInit I) (Fin.init a) := by
  classical
  let p : Vec (d+1) → Prop := fun u => 1 ≤ u (Fin.last d)
  have hsplit : ((stdSet I a).filter p).card + ((stdSet I a).filter (fun u => ¬ p u)).card
      = (stdSet I a).card :=
    Finset.card_filter_add_card_filter_not (s := stdSet I a) p
  have hC1 : ((stdSet I a).filter p).card = stdCard (cutColon I) a := by
    unfold stdCard
    refine Finset.card_bij (fun u _ => u - eLast d) ?_ ?_ ?_
    · intro u hu
      rw [Finset.mem_filter] at hu
      obtain ⟨huS, hu1⟩ := hu
      have hIu : u ∉ I := (mem_stdSet_iff hup hp).mp huS
      have hlast : u (Fin.last d) ≠ 0 := by omega
      rw [mem_stdSet_iff (cutColon_up hup) (cutColon_pure hup hp)]
      change ¬ ((u - eLast d) + eLast d ∈ I)
      have hsub : (u - eLast d) + eLast d = u := by
        funext j
        refine Fin.lastCases ?_ ?_ j
        · simp; omega
        · intro i; simp
      rw [hsub]
      exact hIu
    · intro u₁ hu₁ u₂ hu₂ heq
      rw [Finset.mem_filter] at hu₁ hu₂
      have h1 : 1 ≤ u₁ (Fin.last d) := hu₁.2
      have h2 : 1 ≤ u₂ (Fin.last d) := hu₂.2
      funext j
      have h := congrFun heq j
      by_cases hjl : j = Fin.last d
      · subst hjl
        simp only [Pi.sub_apply, eLast_last] at h ⊢
        omega
      · simp [eLast, hjl] at h
        exact h
    · intro w hw
      rw [mem_stdSet_iff (cutColon_up hup) (cutColon_pure hup hp)] at hw
      have hI : w + eLast d ∉ I := hw
      have hmem : w + eLast d ∈ stdSet I a := (mem_stdSet_iff hup hp).mpr hI
      refine ⟨w + eLast d, ?_, ?_⟩
      · rw [Finset.mem_filter]
        exact ⟨hmem, by simp [p]⟩
      · funext j
        refine Fin.lastCases ?_ ?_ j
        · simp
        · intro i; simp
  have hC0 : ((stdSet I a).filter (fun u => ¬ p u)).card
      = stdCard (cutInit I) (Fin.init a) := by
    unfold stdCard
    refine Finset.card_bij (fun u _ => Fin.init u) ?_ ?_ ?_
    · intro u hu
      rw [Finset.mem_filter] at hu
      obtain ⟨huS, hu0⟩ := hu
      have hIu : u ∉ I := (mem_stdSet_iff hup hp).mp huS
      have hlast : u (Fin.last d) = 0 := by
        simp only [p] at hu0
        omega
      rw [mem_stdSet_iff (cutInit_up hup) (cutInit_pure hp)]
      change ¬ snocVec (Fin.init u) 0 ∈ I
      have hEq : snocVec (Fin.init u) 0 = u := by
        ext j
        refine Fin.lastCases ?_ ?_ j
        · simp [hlast]
        · intro i
          simp only [snocVec_castSucc]
          rfl
      rw [hEq]
      exact hIu
    · intro u₁ hu₁ u₂ hu₂ heq
      rw [Finset.mem_filter] at hu₁ hu₂
      have h1 : u₁ (Fin.last d) = 0 := by
        have := hu₁.2; simp only [p] at this; omega
      have h2 : u₂ (Fin.last d) = 0 := by
        have := hu₂.2; simp only [p] at this; omega
      funext j
      refine Fin.lastCases ?_ ?_ j
      · simp [h1, h2]
      · intro i
        change u₁ i.castSucc = u₂ i.castSucc
        exact congrFun heq i
    · intro v hv
      rw [mem_stdSet_iff (cutInit_up hup) (cutInit_pure hp)] at hv
      have hI : snocVec v 0 ∉ I := hv
      have hmem : snocVec v 0 ∈ stdSet I a := (mem_stdSet_iff hup hp).mpr hI
      refine ⟨snocVec v 0, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨hmem, ?_⟩
        show ¬ (1 ≤ (snocVec v 0) (Fin.last d))
        simp
      · ext j
        change snocVec v 0 j.castSucc = v j
        simp
  rw [stdCard, ← hsplit, hC1, hC0]


/-! ## Colon ideal identities and the doubled-box counts -/

/-- `D = I² : y` as an exponent set. -/
def cutD (I : Set (Vec (d+1))) : Set (Vec (d+1)) :=
  {w | w + eLast d ∈ I2 I}

@[simp] lemma snocVec_add_eLast {d : ℕ} (m : Vec d) (k : ℕ) :
    snocVec m k + eLast d = snocVec m (k + 1) := by
  ext j
  refine Fin.lastCases ?_ ?_ j
  · simp
  · intro i; simp

@[simp] lemma snocVec_sub_eLast {d : ℕ} (m : Vec d) {k : ℕ} (hk : 1 ≤ k) :
    snocVec m k - eLast d = snocVec m (k - 1) := by
  ext j
  refine Fin.lastCases ?_ ?_ j
  · simp
  · intro i; simp

lemma I_subset_cutColon {I : Set (Vec (d+1))} (hup : Up I) : I ⊆ cutColon I := by
  intro p hp
  change p + eLast d ∈ I
  refine hup p (p + eLast d) ?_ hp
  intro i
  show p i ≤ p i + eLast d i
  exact Nat.le_add_right _ _

/-- `(I² : y) = I · (I : y)` for monomial ideals. -/
theorem cutD_eq_add (I : Set (Vec (d+1))) :
    cutD I = {w | ∃ p q : Vec (d+1), p ∈ I ∧ q ∈ cutColon I ∧ p + q = w} := by
  ext w
  constructor
  · intro hw
    have hw2 : w + eLast d ∈ I2 I := hw
    rcases hw2 with ⟨p, q, hp, hq, hsum⟩
    have hwlast : p (Fin.last d) + q (Fin.last d) = w (Fin.last d) + 1 := by
      have h := congrFun hsum (Fin.last d)
      simpa [eLast] using h
    by_cases hp1 : 1 ≤ p (Fin.last d)
    · have hpC : p - eLast d ∈ cutColon I := by
        change (p - eLast d) + eLast d ∈ I
        have hsub : (p - eLast d) + eLast d = p := by
          ext j
          refine Fin.lastCases ?_ ?_ j
          · simp; omega
          · intro i; simp
        rw [hsub]; exact hp
      have hsum' : q + (p - eLast d) = w := by
        funext j
        refine Fin.lastCases ?_ ?_ j
        · simp only [Pi.add_apply, Pi.sub_apply, eLast_last]
          omega
        · intro i
          have h := congrFun hsum i.castSucc
          simp only [Pi.add_apply, eLast_castSucc, add_zero] at h
          simp only [Pi.add_apply, Pi.sub_apply, eLast_castSucc, Nat.sub_zero]
          omega
      exact ⟨q, p - eLast d, hq, hpC, hsum'⟩
    · have hp0 : p (Fin.last d) = 0 := by omega
      have hq1 : 1 ≤ q (Fin.last d) := by omega
      have hqC : q - eLast d ∈ cutColon I := by
        change (q - eLast d) + eLast d ∈ I
        have hsub : (q - eLast d) + eLast d = q := by
          ext j
          refine Fin.lastCases ?_ ?_ j
          · simp; omega
          · intro i; simp
        rw [hsub]; exact hq
      have hsum' : p + (q - eLast d) = w := by
        funext j
        refine Fin.lastCases ?_ ?_ j
        · simp only [Pi.add_apply, Pi.sub_apply, eLast_last]
          omega
        · intro i
          have h := congrFun hsum i.castSucc
          simp only [Pi.add_apply, eLast_castSucc, add_zero] at h
          simp only [Pi.add_apply, Pi.sub_apply, eLast_castSucc, Nat.sub_zero]
          omega
      exact ⟨p, q - eLast d, hp, hqC, hsum'⟩
  · rintro ⟨p, q, hp, hq, rfl⟩
    change (p + q) + eLast d ∈ I2 I
    refine ⟨p, q + eLast d, hp, hq, ?_⟩
    funext j
    simp only [Pi.add_apply]
    omega

lemma cutD_subset_I {I : Set (Vec (d+1))} (hup : Up I) : cutD I ⊆ I := by
  intro w hw
  rw [cutD_eq_add] at hw
  rcases hw with ⟨p, q, hp, -, rfl⟩
  exact hup p (p + q) (fun i => Nat.le_add_right _ _) hp

lemma cutD_subset_sq {I : Set (Vec (d+1))} (hup : Up I) : cutD I ⊆ I2 (cutColon I) := by
  intro w hw
  rw [cutD_eq_add] at hw
  rcases hw with ⟨p, q, hp, hq, rfl⟩
  exact ⟨p, q, I_subset_cutColon hup hp, hq, rfl⟩

lemma cutSq_subset_colon {I : Set (Vec (d+1))} (hup : Up I) :
    I2 (cutColon I) ⊆ cutColon I := by
  rintro w ⟨p, q, hp, hq, rfl⟩
  change (p + q) + eLast d ∈ I
  have hpI : p + eLast d ∈ I := hp
  have hle : p + eLast d ≤ (p + q) + eLast d := by
    intro i
    have : p i + eLast d i ≤ p i + q i + eLast d i := by omega
    simpa only [Pi.add_apply] using this
  exact hup _ _ hle hpI

/-- Monomials `w ∈ (I:y) \ (I²:y)` inside the doubled box. -/
def cutDDiff (I : Set (Vec (d+1))) (a : Vec (d+1)) : Finset (Vec (d+1)) := by
  classical
  exact (box (dbl a)).filter (fun w => w ∈ cutColon I ∧ w ∉ cutD I)

/-- Monomials `w ∈ (I:y)² \ (I²:y)` inside the doubled box. -/
def cutC2D (I : Set (Vec (d+1))) (a : Vec (d+1)) : Finset (Vec (d+1)) := by
  classical
  exact (box (dbl a)).filter (fun w => w ∈ I2 (cutColon I) ∧ w ∉ cutD I)

lemma mem_cutDDiff_iff {I : Set (Vec (d+1))} (hup : Up I) {a : Vec (d+1)}
    (hp : PureBound I a) {w : Vec (d+1)} :
    w ∈ cutDDiff I a ↔ w ∈ cutColon I ∧ w ∉ cutD I := by
  classical
  unfold cutDDiff
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · rintro ⟨hwC, hwD⟩
    refine Finset.mem_filter.mpr ⟨?_, hwC, hwD⟩
    rw [mem_box]
    intro i
    have hlt := lt_dbl_of_not_mem_I2 hup hp (u := w + eLast d) hwD i
    by_cases hi : i = Fin.last d
    · subst hi
      have hlt' : w (Fin.last d) + 1 < 2 * a (Fin.last d) := by simpa [eLast] using hlt
      show w (Fin.last d) < 2 * a (Fin.last d)
      omega
    · have hlt' : w i < 2 * a i := by simpa [eLast, hi] using hlt
      show w i < 2 * a i
      exact hlt'

lemma mem_cutC2D_iff {I : Set (Vec (d+1))} (hup : Up I) {a : Vec (d+1)}
    (hp : PureBound I a) {w : Vec (d+1)} :
    w ∈ cutC2D I a ↔ w ∈ I2 (cutColon I) ∧ w ∉ cutD I := by
  classical
  unfold cutC2D
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · rintro ⟨hwC, hwD⟩
    refine Finset.mem_filter.mpr ⟨?_, hwC, hwD⟩
    rw [mem_box]
    intro i
    have hlt := lt_dbl_of_not_mem_I2 hup hp (u := w + eLast d) hwD i
    by_cases hi : i = Fin.last d
    · subst hi
      have hlt' : w (Fin.last d) + 1 < 2 * a (Fin.last d) := by simpa [eLast] using hlt
      show w (Fin.last d) < 2 * a (Fin.last d)
      omega
    · have hlt' : w i < 2 * a i := by simpa [eLast, hi] using hlt
      show w i < 2 * a i
      exact hlt'

lemma cutInit_I2_iff {d : ℕ} (I : Set (Vec (d+1))) (v : Vec d) :
    snocVec v 0 ∈ I2 I ↔ v ∈ I2 (cutInit I) := by
  constructor
  · rintro ⟨p, q, hp, hq, hsum⟩
    have hlast := congrFun hsum (Fin.last d)
    simp at hlast
    have hp0 : p (Fin.last d) = 0 := by omega
    have hq0 : q (Fin.last d) = 0 := by omega
    have hp' : p = snocVec (Fin.init p) 0 := by
      ext j
      refine Fin.lastCases ?_ ?_ j
      · simp [hp0]
      · intro i; simp only [snocVec_castSucc]; rfl
    have hq' : q = snocVec (Fin.init q) 0 := by
      ext j
      refine Fin.lastCases ?_ ?_ j
      · simp [hq0]
      · intro i; simp only [snocVec_castSucc]; rfl
    refine ⟨Fin.init p, Fin.init q, ?_, ?_, ?_⟩
    · change snocVec (Fin.init p) 0 ∈ I
      rw [← hp']; exact hp
    · change snocVec (Fin.init q) 0 ∈ I
      rw [← hq']; exact hq
    · have hv : v = Fin.init (snocVec v 0) := by
        ext i
        change v i = snocVec v 0 i.castSucc
        simp
      rw [hv, ← congrArg Fin.init hsum]
      ext i
      simp [Fin.init, Pi.add_apply]
  · rintro ⟨p, q, hp, hq, rfl⟩
    refine ⟨snocVec p 0, snocVec q 0, hp, hq, ?_⟩
    ext j
    refine Fin.lastCases ?_ ?_ j
    · simp
    · intro i; simp

/-- **Exact sequence identity** for the doubled-box counts:
`ℓ(I/I²) = ℓ(I'/I'²) + ℓ((I:y)/(I²:y))`. -/
theorem ell2Card_decomp (I : Set (Vec (d+1))) (a : Vec (d+1))
    (hup : Up I) (hp : PureBound I a) :
    ell2Card I a = ell2Card (cutInit I) (Fin.init a) + (cutDDiff I a).card := by
  classical
  let p : Vec (d+1) → Prop := fun u => 1 ≤ u (Fin.last d)
  have hsplit : ((ell2Set I a).filter p).card + ((ell2Set I a).filter (fun u => ¬ p u)).card
      = (ell2Set I a).card :=
    Finset.card_filter_add_card_filter_not (s := ell2Set I a) p
  have h1 : ((ell2Set I a).filter (fun u => ¬ p u)).card
      = ell2Card (cutInit I) (Fin.init a) := by
    unfold ell2Card
    refine Finset.card_bij (fun u _ => Fin.init u) ?_ ?_ ?_
    · intro u hu
      rw [Finset.mem_filter] at hu
      obtain ⟨huE, hu0⟩ := hu
      obtain ⟨huI, huI2⟩ := (mem_ell2Set_iff hup hp).mp huE
      have hlast : u (Fin.last d) = 0 := by
        simp only [p] at hu0; omega
      have hEq : snocVec (Fin.init u) 0 = u := snocVec_init_zero u hlast
      rw [mem_ell2Set_iff (cutInit_up hup) (cutInit_pure hp)]
      refine ⟨?_, ?_⟩
      · change snocVec (Fin.init u) 0 ∈ I
        rw [hEq]; exact huI
      · rw [← cutInit_I2_iff, hEq]
        exact huI2
    · intro u₁ hu₁ u₂ hu₂ heq
      rw [Finset.mem_filter] at hu₁ hu₂
      funext j
      refine Fin.lastCases ?_ ?_ j
      · have h1 : u₁ (Fin.last d) = 0 := by
          have := hu₁.2; simp only [p] at this; omega
        have h2 : u₂ (Fin.last d) = 0 := by
          have := hu₂.2; simp only [p] at this; omega
        simp [h1, h2]
      · intro i
        change u₁ i.castSucc = u₂ i.castSucc
        exact congrFun heq i
    · intro v hv
      have hmem : snocVec v 0 ∈ ell2Set I a := by
        rw [mem_ell2Set_iff hup hp]
        have hv' := (mem_ell2Set_iff (cutInit_up hup) (cutInit_pure hp)).mp hv
        constructor
        · exact hv'.1
        · intro h
          apply hv'.2
          exact (cutInit_I2_iff I v).mp h
      refine ⟨snocVec v 0, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨hmem, ?_⟩
        show ¬ (1 ≤ (snocVec v 0) (Fin.last d))
        simp
      · ext i
        change snocVec v 0 i.castSucc = v i
        simp
  have h2 : ((ell2Set I a).filter p).card = (cutDDiff I a).card := by
    refine Finset.card_bij (fun u _ => u - eLast d) ?_ ?_ ?_
    · intro u hu
      rw [Finset.mem_filter] at hu
      obtain ⟨huE, hu1⟩ := hu
      obtain ⟨huI, huI2⟩ := (mem_ell2Set_iff hup hp).mp huE
      have hlast : 1 ≤ u (Fin.last d) := hu1
      rw [mem_cutDDiff_iff hup hp]
      constructor
      · change (u - eLast d) + eLast d ∈ I
        have hsub : (u - eLast d) + eLast d = u := by
          ext j
          refine Fin.lastCases ?_ ?_ j
          · simp; omega
          · intro i; simp
        rw [hsub]; exact huI
      · change ¬ ((u - eLast d) + eLast d ∈ I2 I)
        have hsub : (u - eLast d) + eLast d = u := by
          ext j
          refine Fin.lastCases ?_ ?_ j
          · simp; omega
          · intro i; simp
        rw [hsub]; exact huI2
    · intro u₁ hu₁ u₂ hu₂ heq
      rw [Finset.mem_filter] at hu₁ hu₂
      have h1 : 1 ≤ u₁ (Fin.last d) := hu₁.2
      have h2 : 1 ≤ u₂ (Fin.last d) := hu₂.2
      funext j
      have h := congrFun heq j
      by_cases hjl : j = Fin.last d
      · subst hjl
        simp only [Pi.sub_apply, eLast_last] at h ⊢
        omega
      · simp [eLast, hjl] at h
        exact h
    · intro w hw
      rw [mem_cutDDiff_iff hup hp] at hw
      obtain ⟨hwC, hwD⟩ := hw
      have hwC' : w + eLast d ∈ I := hwC
      have hwD' : w + eLast d ∉ I2 I := hwD
      have hmem : w + eLast d ∈ ell2Set I a :=
        (mem_ell2Set_iff hup hp).mpr ⟨hwC', hwD'⟩
      refine ⟨w + eLast d, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨hmem, ?_⟩
        show 1 ≤ (w + eLast d) (Fin.last d)
        simp
      · funext j
        refine Fin.lastCases ?_ ?_ j
        · simp
        · intro i; simp
  rw [ell2Card, ← hsplit, h1, h2, add_comm]

/-- **Partition identity**: `ℓ((I:y)/(I²:y)) = ℓ((I:y)/(I:y)²) + ℓ((I:y)²/(I²:y))`. -/
theorem cutDDiff_card_eq (I : Set (Vec (d+1))) (a : Vec (d+1))
    (hup : Up I) (hp : PureBound I a) :
    (cutDDiff I a).card = ell2Card (cutColon I) a + (cutC2D I a).card := by
  classical
  have hupC : Up (cutColon I) := cutColon_up hup
  have hpC : PureBound (cutColon I) a := cutColon_pure hup hp
  have hDsub : cutD I ⊆ I2 (cutColon I) := cutD_subset_sq hup
  have hsqsub : I2 (cutColon I) ⊆ cutColon I := cutSq_subset_colon hup
  have hset : cutDDiff I a = ell2Set (cutColon I) a ∪ cutC2D I a := by
    ext w
    simp only [Finset.mem_union]
    rw [mem_cutDDiff_iff hup hp, mem_ell2Set_iff hupC hpC, mem_cutC2D_iff hup hp]
    constructor
    · rintro ⟨hwC, hwD⟩
      by_cases hsq : w ∈ I2 (cutColon I)
      · exact Or.inr ⟨hsq, hwD⟩
      · exact Or.inl ⟨hwC, hsq⟩
    · rintro (⟨hwC, hwsq⟩ | ⟨hwsq, hwD⟩)
      · refine ⟨hwC, ?_⟩
        intro hD
        exact hwsq (hDsub hD)
      · exact ⟨hsqsub hwsq, hwD⟩
  have hdisj : Disjoint (ell2Set (cutColon I) a) (cutC2D I a) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    have h1 := (mem_ell2Set_iff hupC hpC).mp hw1
    have h2 := (mem_cutC2D_iff hup hp).mp hw2
    exact h1.2 h2.1
  rw [hset, Finset.card_union_of_disjoint hdisj]
  rfl



/-! ## Proposition 7.1: the box identity under `I² = I J` -/

/-- Exponent set of the pure-power ideal `J = <x_i^{a_i}>`. -/
def PureSet (a : Vec d) : Set (Vec d) := {u | ∃ i, a i ≤ u i}

lemma pureSet_up (a : Vec d) : Up (PureSet a) := by
  rintro u v huv ⟨i, hi⟩
  exact ⟨i, le_trans hi (huv i)⟩

lemma pureSet_pure (a : Vec d) : PureBound (PureSet a) a := by
  intro i
  exact ⟨i, by simp⟩

lemma box_card (a : Vec d) : (box a).card = ∏ i, a i := by
  simp [box]

lemma stdSet_pureSet (a : Vec d) : stdSet (PureSet a) a = box a := by
  classical
  ext u
  rw [mem_stdSet_iff (pureSet_up a) (pureSet_pure a)]
  constructor
  · intro h
    rw [mem_box]
    intro i
    by_contra hlt
    exact h ⟨i, Nat.le_of_not_lt hlt⟩
  · intro h hu
    rcases hu with ⟨i, hi⟩
    have := (mem_box.mp h) i
    omega

/-- **Proposition 7.1** (box identity): if `I² = I·J` for the pure-power
ideal `J` with bounds `a`, then
`ℓ(I/I²) + ℓ(R/I) = d · ℓ(R/I) + ∏ a_i` (equivalently
`ℓ(I/I²) - d ℓ(R/I) = ∏ a_i - ℓ(R/I)`). -/
theorem prop71_vec (I : Set (Vec d)) (a : Vec d)
    (hup : Up I) (hp : PureBound I a)
    (hIJ : I2 I = {u | ∃ p ∈ I, ∃ q ∈ PureSet a, p + q = u}) :
    ell2Card I a + stdCard I a = d * stdCard I a + ∏ i, a i := by
  classical
  let S : Finset (Vec d) := stdSet I a
  let B : Finset (Vec d) := box a
  let f : Fin d × Vec d → Vec d := fun p => p.2 + Pi.single p.1 (a p.1)
  let P : Finset (Fin d × Vec d) := (Finset.univ : Finset (Fin d)) ×ˢ S
  let X : Finset (Vec d) := P.image f
  -- every `f (i,m)` with `m` standard lies in `I \ I²`
  have hX_sub : X ⊆ ell2Set I a := by
    intro u hu
    rw [Finset.mem_image] at hu
    obtain ⟨⟨i, m⟩, hpm, rfl⟩ := hu
    rw [Finset.mem_product] at hpm
    obtain ⟨-, hmS⟩ := hpm
    have hm : m ∉ I := (mem_stdSet_iff hup hp).mp hmS
    rw [mem_ell2Set_iff hup hp]
    constructor
    · -- `f (i,m) ∈ I`
      refine hup (Pi.single i (a i) : Vec d) (f (i, m)) ?_ (hp i)
      intro j
      show (Pi.single i (a i) : Vec d) j ≤ m j + (Pi.single i (a i) : Vec d) j
      by_cases hji : j = i
      · subst hji
        simp only [Pi.single_eq_same]
        omega
      · simp [Pi.single_eq_of_ne hji]
    · -- `f (i,m) ∉ I²`
      intro hu2
      rw [hIJ] at hu2
      rcases hu2 with ⟨p, hpI, q, hqP, hsum⟩
      rcases hqP with ⟨j, hj⟩
      by_cases hji : j = i
      · subst hji
        -- subtract the pure power from `q`
        let r : Vec d := q - Pi.single j (a j)
        have hpm : p + r = m := by
          funext k
          by_cases hkj : k = j
          · subst hkj
            have hc := congrFun hsum k
            simp only [f, Pi.add_apply, Pi.single_eq_same] at hc ⊢
            have hr : r k = q k - a k := by simp [r]
            rw [hr]
            omega
          · have hc := congrFun hsum k
            simp only [f, Pi.add_apply, Pi.single_eq_of_ne hkj] at hc ⊢
            have hr : r k = q k := by simp [r, Pi.single_eq_of_ne hkj]
            rw [hr]
            omega
        have hle : p ≤ m := by
          intro k
          have hk := congrFun hpm k
          simp only [Pi.add_apply] at hk
          calc p k ≤ p k + r k := Nat.le_add_right _ _
            _ = m k := hk
        exact hm (hup p m hle hpI)
      · -- `j ≠ i`: the pure power `x_j^{a_j}` divides the standard monomial
        have hc := congrFun hsum j
        simp only [f, Pi.add_apply, Pi.single_eq_of_ne hji] at hc
        have hle : (Pi.single j (a j) : Vec d) ≤ m := by
          intro k
          by_cases hkj : k = j
          · subst hkj
            simp only [Pi.single_eq_same]
            omega
          · simp [Pi.single_eq_of_ne hkj]
        exact hm (hup (Pi.single j (a j) : Vec d) m hle (hp j))
  -- injectivity of `(i,m) ↦ m + a_i e_i` on the standard monomials
  have hf_inj : Set.InjOn f ↑P := by
    intro x hx y hy heq
    obtain ⟨⟨i, m⟩, ⟨i', m'⟩⟩ := x, y
    change (i, m) ∈ P at hx
    change (i', m') ∈ P at hy
    rw [Finset.mem_product] at hx hy
    obtain ⟨-, hmS⟩ := hx
    obtain ⟨-, hm'S⟩ := hy
    have hm : m ∉ I := (mem_stdSet_iff hup hp).mp hmS
    have hm' : m' ∉ I := (mem_stdSet_iff hup hp).mp hm'S
    by_cases hii : i = i'
    · subst hii
      congr 1
      funext k
      have hc := congrFun heq k
      simp only [f, Pi.add_apply] at hc
      exact Nat.add_right_cancel hc
    · exfalso
      have hc : m i + a i = m' i := by
        have h := congrFun heq i
        simp only [f, Pi.add_apply, Pi.single_eq_of_ne hii, Pi.single_eq_same, add_zero] at h
        exact h
      have hle : (Pi.single i (a i) : Vec d) ≤ m' := by
        intro k
        by_cases hki : k = i
        · subst hki
          simp only [Pi.single_eq_same]
          calc a k ≤ m k + a k := Nat.le_add_left _ _
            _ = m' k := hc
        · simp [Pi.single_eq_of_ne hki]
      exact hm' (hup (Pi.single i (a i)) m' hle (hp i))
  -- cardinality of X
  have hX_card : X.card = d * S.card := by
    have himg : X.card = P.card := by
      unfold X
      exact Finset.card_image_of_injOn hf_inj
    rw [himg, Finset.card_product]
    simp
  -- decomposition `I \ I² = X ⊔ (box a ∩ I)`
  have hX_disj_B : Disjoint X (B.filter (fun u => u ∈ I)) := by
    rw [Finset.disjoint_left]
    intro u huX huBI
    rw [Finset.mem_image] at huX
    obtain ⟨⟨i, m⟩, -, rfl⟩ := huX
    rw [Finset.mem_filter] at huBI
    obtain ⟨huB, -⟩ := huBI
    have hlt := (mem_box.mp huB) i
    simp only [f, Pi.add_apply, Pi.single_eq_same] at hlt
    omega
  have hE_eq : ell2Set I a = X ∪ B.filter (fun u => u ∈ I) := by
    ext u
    constructor
    · intro huE
      obtain ⟨huI, hu2⟩ := (mem_ell2Set_iff hup hp).mp huE
      by_cases huB : u ∈ B
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨huB, huI⟩)
      · apply Finset.mem_union_left
        simp only [B, mem_box] at huB
        have hnot := not_forall.mp huB
        obtain ⟨i, hi⟩ := hnot
        have hai : a i ≤ u i := Nat.le_of_not_lt hi
        let m : Vec d := u - Pi.single i (a i)
        have hveq : m + Pi.single i (a i) = u := by
          funext k
          by_cases hki : k = i
          · subst hki
            simp only [m, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
            omega
          · simp [m, Pi.single_eq_of_ne hki]
        have hmI : m ∉ I := by
          intro hmI
          apply hu2
          exact ⟨m, Pi.single i (a i), hmI, hp i, hveq⟩
        have hmS : m ∈ S := (mem_stdSet_iff hup hp).mpr hmI
        rw [Finset.mem_image]
        exact ⟨(i, m), by rw [Finset.mem_product]; exact ⟨Finset.mem_univ _, hmS⟩, by
          show m + Pi.single i (a i) = u
          exact hveq⟩
    · intro hu
      rw [Finset.mem_union] at hu
      rcases hu with hX | hBI
      · exact hX_sub hX
      · rw [Finset.mem_filter] at hBI
        obtain ⟨huB, huI⟩ := hBI
        rw [mem_ell2Set_iff hup hp]
        refine ⟨huI, ?_⟩
        intro hu2
        rw [hIJ] at hu2
        rcases hu2 with ⟨p, -, q, hqP, hsum⟩
        rcases hqP with ⟨j, hj⟩
        have hc := congrFun hsum j
        simp only [Pi.add_apply] at hc
        have hlt := (mem_box.mp huB) j
        omega
  -- the remaining box part has cardinality `∏ a - |std|`
  have hBI_card : (B.filter (fun u => u ∈ I)).card = ∏ i, a i - S.card := by
    have hsplit := Finset.card_filter_add_card_filter_not (s := B) (fun u => u ∈ I)
    have hnot : B.filter (fun u => ¬ u ∈ I) = S := by
      show B.filter (fun u => ¬ u ∈ I) = stdSet I a
      rfl
    have hBcard : B.card = ∏ i, a i := box_card a
    rw [hnot, hBcard] at hsplit
    have hSle : S.card ≤ ∏ i, a i := by
      rw [← hBcard]
      apply Finset.card_le_card
      intro u hu
      exact (Finset.mem_filter.mp hu).1
    omega
  have hE_card : (ell2Set I a).card =
      X.card + (B.filter (fun u => u ∈ I)).card := by
    rw [hE_eq, Finset.card_union_of_disjoint hX_disj_B]
  have hSle : S.card ≤ ∏ i, a i := by
    rw [← box_card a]
    apply Finset.card_le_card
    intro u hu
    exact (Finset.mem_filter.mp hu).1
  show (ell2Set I a).card + (stdSet I a).card = d * (stdSet I a).card + ∏ i, a i
  rw [hE_card, hX_card, hBI_card]
  have hScard : (stdSet I a).card = S.card := rfl
  rw [hScard]
  omega

/-! ## Lemma 4.8: the colon injection -/

section Lemma48

variable {d : ℕ}

lemma t_exists (I : Set (Vec (d+1))) (a : Vec (d+1)) (hup : Up I) (hp : PureBound I a)
    (m : Vec d) : ∃ k : ℕ, snocVec m (k + 1) ∈ I2 I := by
  refine ⟨2 * a (Fin.last d), ?_⟩
  have h := mem_I2_of_pure_ge hup hp (u := snocVec m (2 * a (Fin.last d) + 1))
    (Fin.last d) (by simp)
  simpa using h

/-- **Lemma 4.8** (colon injection): `ℓ(R/I') ≤ ℓ((I:y)²/(I²:y))`. -/
theorem stdCard_cutInit_le_cutC2D (I : Set (Vec (d+1))) (a : Vec (d+1))
    (hup : Up I) (hp : PureBound I a) :
    stdCard (cutInit I) (Fin.init a) ≤ (cutC2D I a).card := by
  classical
  let t : Vec d → ℕ := fun m => Nat.find (t_exists I a hup hp m)
  have htspec : ∀ m, snocVec m (t m + 1) ∈ I2 I := by
    intro m
    exact Nat.find_spec (t_exists I a hup hp m)
  have htmin : ∀ m j, j < t m → snocVec m (j + 1) ∉ I2 I := by
    intro m j hj
    exact Nat.find_min (t_exists I a hup hp m) hj
  refine Finset.card_le_card_of_injOn (fun m => snocVec m (t m - 1)) ?_ ?_
  · intro m hm
    have hmI : snocVec m 0 ∉ I :=
      (mem_stdSet_iff (cutInit_up hup) (cutInit_pure hp)).mp hm
    -- positivity of t m
    have htpos : 1 ≤ t m := by
      by_contra hlt
      have ht0 : t m = 0 := by omega
      have h1 : snocVec m (0 + 1) ∈ I2 I := by
        have := htspec m
        rw [ht0] at this
        simpa using this
      have hD : snocVec m 0 ∈ cutD I := by
        change snocVec m 0 + eLast d ∈ I2 I
        rw [snocVec_add_eLast]
        simpa using h1
      exact hmI (cutD_subset_I hup hD)
    change snocVec m (t m - 1) ∈ cutC2D I a
    rw [mem_cutC2D_iff hup hp]
    constructor
    · -- `snocVec m (t m - 1) ∈ (I:y)²`
      have hDmem : snocVec m (t m) ∈ cutD I := by
        change snocVec m (t m) + eLast d ∈ I2 I
        rw [snocVec_add_eLast]
        have h := htspec m
        rwa [show t m + 1 = t m + 1 from rfl]
      rw [cutD_eq_add] at hDmem
      rcases hDmem with ⟨p, q, hpI, hqC, hsum⟩
      -- p must have positive last coordinate
      have hp1 : 1 ≤ p (Fin.last d) := by
        by_contra hlt
        have hp0 : p (Fin.last d) = 0 := by omega
        have hp_le : p ≤ snocVec m 0 := by
          intro i
          refine Fin.lastCases ?_ ?_ i
          · simp [hp0]
          · intro j
            have h := congrFun hsum j.castSucc
            simp only [Pi.add_apply, snocVec_castSucc] at h
            simp only [snocVec_castSucc]
            omega
        exact hmI (hup p (snocVec m 0) hp_le hpI)
      have hpC : p - eLast d ∈ cutColon I := by
        change (p - eLast d) + eLast d ∈ I
        have hsub : (p - eLast d) + eLast d = p := by
          ext j
          refine Fin.lastCases ?_ ?_ j
          · simp; omega
          · intro i; simp
        rw [hsub]; exact hpI
      refine ⟨p - eLast d, q, hpC, hqC, ?_⟩
      funext j
      refine Fin.lastCases ?_ ?_ j
      · have hlast := congrFun hsum (Fin.last d)
        simp only [Pi.add_apply, snocVec_last] at hlast
        simp only [Pi.add_apply, Pi.sub_apply, eLast_last, snocVec_last]
        omega
      · intro i
        have h := congrFun hsum i.castSucc
        simp only [Pi.add_apply, snocVec_castSucc] at h
        simp only [Pi.add_apply, Pi.sub_apply, eLast_castSucc, Nat.sub_zero,
          snocVec_castSucc]
        omega
    · -- `snocVec m (t m - 1) ∉ I²:y`
      intro hD
      have h2 : snocVec m ((t m - 1) + 1) ∈ I2 I := by
        have := hD
        change snocVec m (t m - 1) + eLast d ∈ I2 I at this
        rwa [snocVec_add_eLast] at this
      exact htmin m (t m - 1) (by omega) h2
  · intro m₁ hm₁ m₂ hm₂ heq
    have hm1I : snocVec m₁ 0 ∉ I :=
      (mem_stdSet_iff (cutInit_up hup) (cutInit_pure hp)).mp hm₁
    have hm2I : snocVec m₂ 0 ∉ I :=
      (mem_stdSet_iff (cutInit_up hup) (cutInit_pure hp)).mp hm₂
    have hp1 : 1 ≤ t m₁ := by
      by_contra hlt
      have ht0 : t m₁ = 0 := by omega
      have h1 : snocVec m₁ (0 + 1) ∈ I2 I := by
        have := htspec m₁
        rw [ht0] at this
        simpa using this
      have hD : snocVec m₁ 0 ∈ cutD I := by
        change snocVec m₁ 0 + eLast d ∈ I2 I
        rw [snocVec_add_eLast]
        simpa using h1
      exact hm1I (cutD_subset_I hup hD)
    funext i
    have h := congrFun heq i.castSucc
    simp only [snocVec_castSucc] at h
    exact h

end Lemma48

/-- **Theorem 4.7** (monomial form): `d · ℓ(R/I) ≤ ℓ(I/I²)`. -/
theorem d_mul_stdCard_le_ell2Card :
    ∀ (d : ℕ) (I : Set (Vec d)) (a : Vec d), Up I → PureBound I a →
      d * stdCard I a ≤ ell2Card I a := by
  intro d
  induction d with
  | zero =>
    intro I a hup hp
    simp
  | succ d ih =>
    intro I a hup hp
    let P : ℕ → Prop := fun N => ∀ (J : Set (Vec (d+1))) (b : Vec (d+1)),
      Up J → PureBound J b → stdCard J b = N → (d+1) * stdCard J b ≤ ell2Card J b
    have hP : ∀ N, P N := by
      intro N
      induction N using Nat.strong_induction_on with
      | ind N ihN =>
        intro J b hupJ hpJ hN
        by_cases h0 : (0 : Vec (d+1)) ∈ J
        · have hz := stdCard_eq_zero_of_mem_zero (a := b) hupJ h0
          rw [hz]
          simp
        · have hE1 := stdCard_decomp J b hupJ hpJ
          have hposI' : 0 < stdCard (cutInit J) (Fin.init b) := by
            unfold stdCard
            apply Finset.card_pos.mpr
            refine ⟨0, ?_⟩
            rw [mem_stdSet_iff (cutInit_up hupJ) (cutInit_pure hpJ)]
            change ¬ snocVec (0 : Vec d) 0 ∈ J
            have hzero : snocVec (0 : Vec d) 0 = 0 := by
              ext j
              refine Fin.lastCases ?_ ?_ j
              · simp
              · intro i; simp
            rw [hzero]
            exact h0
          have hltC : stdCard (cutColon J) b < N := by omega
          have hC := ihN (stdCard (cutColon J) b) hltC (cutColon J) b
            (cutColon_up hupJ) (cutColon_pure hupJ hpJ) rfl
          have hI' := ih (cutInit J) (Fin.init b) (cutInit_up hupJ) (cutInit_pure hpJ)
          have h48 := stdCard_cutInit_le_cutC2D J b hupJ hpJ
          have hE2 := ell2Card_decomp J b hupJ hpJ
          have hE3 := cutDDiff_card_eq J b hupJ hpJ
          calc
            (d+1) * stdCard J b
                = (d+1) * stdCard (cutColon J) b
                    + d * stdCard (cutInit J) (Fin.init b)
                    + stdCard (cutInit J) (Fin.init b) := by
                  rw [hE1]; ring
            _ ≤ ell2Card (cutColon J) b + ell2Card (cutInit J) (Fin.init b)
                    + (cutC2D J b).card := by
                  exact Nat.add_le_add (Nat.add_le_add hC hI') h48
            _ = ell2Card (cutInit J) (Fin.init b)
                    + (ell2Card (cutColon J) b + (cutC2D J b).card) := by
                  ring
            _ = ell2Card (cutInit J) (Fin.init b) + (cutDDiff J b).card := by
                  rw [← hE3]
            _ = ell2Card J b := by
                  rw [← hE2]
    exact hP (stdCard I a) I a hup hp rfl

end

end Paper30Recalled
