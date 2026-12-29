import NumericalSemigroup.Paper15Const3
/-!
# Direct construction of `S_{q,a}` from Theorem `thm:const3family`
-/

open scoped BigOperators
open Finset

namespace NumericalSemigroup
namespace Paper15

noncomputable section

/-- The list `[m,m+1,…,m+a]`. -/
def intervalGens (m a : ℕ) : List ℕ := (List.range (a + 1)).map (fun d => m + d)

lemma mem_intervalGens {m a g : ℕ} :
    g ∈ intervalGens m a ↔ ∃ d ≤ a, g = m + d := by
  simp only [intervalGens, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨d, hd, rfl⟩
    exact ⟨d, by omega, rfl⟩
  · rintro ⟨d, hd, rfl⟩
    exact ⟨d, by omega, rfl⟩

lemma intervalGens_ge {m a g : ℕ} (hg : g ∈ intervalGens m a) : m ≤ g := by
  obtain ⟨d, _, rfl⟩ := mem_intervalGens.mp hg
  omega

lemma intervalGens_mem_mult (m a : ℕ) : m ∈ intervalGens m a := by
  exact mem_intervalGens.mpr ⟨0, Nat.zero_le _, by simp⟩

/-- Forward representation by a bounded offset sum. -/
lemma interval_inMonoid_rep {m a x : ℕ}
    (hx : AperyCertificate.InMonoid (intervalGens m a) x) :
    ∃ k s : ℕ, x = k * m + s ∧ s ≤ k * a := by
  rcases hx with ⟨l, hl, rfl⟩
  induction l with
  | nil => exact ⟨0, 0, by simp, by simp⟩
  | cons g t ih =>
      have hg : g ∈ intervalGens m a := hl g (by simp)
      have ht : ∀ z ∈ t, z ∈ intervalGens m a := by
        intro z hz
        exact hl z (by simp [hz])
      obtain ⟨k, s, hsum, hs⟩ := ih ht
      obtain ⟨d, hd, rfl⟩ := mem_intervalGens.mp hg
      refine ⟨k + 1, d + s, ?_, ?_⟩
      · simp only [List.sum_cons, hsum]
        ring
      · rw [Nat.add_mul]
        omega

/-- Construct a representation with exactly `k` summands from `s ≤ k*a`. -/
lemma interval_inMonoid_of_bound {m a k s : ℕ} (hs : s ≤ k * a) :
    ∃ l : List ℕ, l.length = k ∧ (∀ g ∈ l, g ∈ intervalGens m a) ∧
      l.sum = k * m + s := by
  induction k generalizing s with
  | zero =>
      have hs0 : s = 0 := by omega
      subst s
      exact ⟨[], by simp, by simp, by simp⟩
  | succ k ih =>
      let d := min a s
      let r := s - d
      have hd : d ≤ a := Nat.min_le_left _ _
      have hdr : d + r = s := by
        dsimp [d, r]
        omega
      have hs' := hs
      rw [Nat.add_mul] at hs'
      have hr : r ≤ k * a := by
        dsimp [d, r]
        by_cases h : a ≤ s
        · rw [min_eq_left h]
          omega
        · rw [min_eq_right (by omega)]
          omega
      obtain ⟨l, hlen, hl, hsum⟩ := ih hr
      refine ⟨(m + d) :: l, by simp [hlen], ?_, ?_⟩
      · intro g hg
        simp only [List.mem_cons] at hg
        rcases hg with rfl | hg
        · exact mem_intervalGens.mpr ⟨d, hd, rfl⟩
        · exact hl g hg
      · simp only [List.sum_cons, hsum]
        rw [Nat.add_mul, Nat.one_mul]
        omega

lemma interval_inMonoid_iff {m a x : ℕ} :
    AperyCertificate.InMonoid (intervalGens m a) x ↔
      ∃ k s : ℕ, x = k * m + s ∧ s ≤ k * a := by
  constructor
  · exact interval_inMonoid_rep
  · rintro ⟨k, s, hx, hs⟩
    obtain ⟨l, hlen, hl, hsum⟩ := interval_inMonoid_of_bound (m := m) hs
    exact ⟨l, hl, hsum.trans hx.symm⟩

lemma interval_rep_unique {m k s k' s' : ℕ} (hm : 0 < m)
    (hs : s < m) (hs' : s' < m) (h : k * m + s = k' * m + s') :
    k = k' ∧ s = s' := by
  have hmod := congrArg (fun x : ℕ => x % m) h
  simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hs,
    Nat.mod_eq_of_lt hs'] at hmod
  subst s'
  have hmul : k * m = k' * m := by omega
  exact ⟨Nat.eq_of_mul_eq_mul_right hm hmul, rfl⟩

lemma const3_bounds (q a : ℕ) (hq : 1 ≤ q) (ha : 1 ≤ a) :
    0 < q * a + 1 ∧ 2 ≤ q * a + 1 ∧ 2 ≤ q * (q * a + 1) ∧
      q * a + 1 ≤ q * (q * a + 1) := by
  have hqa : 0 < q * a := Nat.mul_pos (by omega) (by omega)
  have hle : q * a + 1 ≤ q * (q * a + 1) := by
    calc
      q * a + 1 = 1 * (q * a + 1) := by simp
      _ ≤ q * (q * a + 1) := Nat.mul_le_mul_right _ hq
  omega

/-- The semigroup `〈m,…,m+a〉 ∪ [qm,∞)` with `m=qa+1`.
The tail is redundant, but this uniform constructor matches the weak family
and gives immediate access to the `ofGenerators` API. -/
def const3NS (q a : ℕ) (hq : 4 ≤ q) (ha : 1 ≤ a) : NS :=
  let m := q * a + 1
  have hb := const3_bounds q a (by omega) ha
  AperyCertificate.ofGenerators m hb.1 hb.2.1
    (intervalGens m a) (fun _ hg => intervalGens_ge hg)
    (intervalGens_mem_mult m a) (q * m) hb.2.2.1 hb.2.2.2

lemma mem_const3NS {q a : ℕ} (hq : 4 ≤ q) (ha : 1 ≤ a) {x : ℕ} :
    x ∈ const3NS q a hq ha ↔
      AperyCertificate.InMonoid (intervalGens (q * a + 1) a) x ∨
        q * (q * a + 1) ≤ x := Iff.rfl

lemma const3NS_mult (q a : ℕ) (hq : 4 ≤ q) (ha : 1 ≤ a) :
    (const3NS q a hq ha).mult = q * a + 1 := by
  have hb := const3_bounds q a (by omega) ha
  unfold const3NS
  exact AperyCertificate.mult_ofGenerators (q * a + 1) hb.1 hb.2.1
    (intervalGens (q * a + 1) a) (fun _ hg => intervalGens_ge hg)
    (intervalGens_mem_mult (q * a + 1) a) (q * (q * a + 1))
    hb.2.2.1 hb.2.2.2

lemma const3NS_gap (q a : ℕ) (hq : 4 ≤ q) (ha : 1 ≤ a) :
    q * (q * a + 1) - 1 ∉
      AperyCertificate.genCarrier (intervalGens (q * a + 1) a)
        (q * (q * a + 1)) := by
  have hb := const3_bounds q a (by omega) ha
  intro hx
  rcases hx with hx | hx
  · obtain ⟨k, s, hrep, hs⟩ := interval_inMonoid_rep hx
    by_cases hk : q ≤ k
    · have hle : q * (q * a + 1) ≤ k * (q * a + 1) :=
        Nat.mul_le_mul_right _ hk
      omega
    · have hk' : k ≤ q - 1 := by omega
      have hoff : k * (q * a + 1) + s ≤ k * (q * a + 1 + a) := by
        have hadd := Nat.add_le_add_left hs (k * (q * a + 1))
        nlinarith
      have hmul : k * (q * a + 1 + a) ≤ (q - 1) * (q * a + 1 + a) :=
        Nat.mul_le_mul_right _ hk'
      have hid : (q - 1) * (q * a + 1 + a) + a + 1 = q * (q * a + 1) := by
        have hq1 : 1 ≤ q := by omega
        have hZ : (((q - 1) * (q * a + 1 + a) + a + 1 : ℕ) : ℤ) =
            ((q * (q * a + 1) : ℕ) : ℤ) := by
          push_cast
          rw [Nat.cast_sub hq1]
          push_cast
          ring
        exact_mod_cast hZ
      omega
  · omega

lemma const3NS_conductor (q a : ℕ) (hq : 4 ≤ q) (ha : 1 ≤ a) :
    (const3NS q a hq ha).conductor = q * (q * a + 1) := by
  have hb := const3_bounds q a (by omega) ha
  unfold const3NS
  exact AperyCertificate.conductor_ofGenerators (q * a + 1) hb.1 hb.2.1
    (intervalGens (q * a + 1) a) (fun _ hg => intervalGens_ge hg)
    (intervalGens_mem_mult (q * a + 1) a) (q * (q * a + 1))
    hb.2.2.1 hb.2.2.2 (const3NS_gap q a hq ha)

lemma const3NS_depth (q a : ℕ) (hq : 4 ≤ q) (ha : 1 ≤ a) :
    (const3NS q a hq ha).q = q := by
  have hb := const3_bounds q a (by omega) ha
  unfold const3NS
  rw [AperyCertificate.q_ofGenerators (q * a + 1) hb.1 hb.2.1
    (intervalGens (q * a + 1) a) (fun _ hg => intervalGens_ge hg)
    (intervalGens_mem_mult (q * a + 1) a) (q * (q * a + 1))
    hb.2.2.1 hb.2.2.2 (const3NS_gap q a hq ha)]
  apply Nat.div_eq_of_lt_le
  · omega
  · rw [Nat.add_mul, Nat.one_mul]
    omega

lemma const3NS_rho (q a : ℕ) (hq : 4 ≤ q) (ha : 1 ≤ a) :
    (const3NS q a hq ha).rho = 0 := by
  unfold NS.rho
  rw [const3NS_depth, const3NS_mult, const3NS_conductor]
  simp

/-- A representation with at least two summands is decomposable. -/
lemma const3NS_not_primitive_of_rep {q a x k s : ℕ} (hq : 4 ≤ q) (ha : 1 ≤ a)
    (hk : 2 ≤ k) (hx : x = k * (q * a + 1) + s) (hs : s ≤ k * a) :
    ¬ (const3NS q a hq ha).IsPrimitive x := by
  obtain ⟨l, hlen, hl, hsum⟩ := interval_inMonoid_of_bound
    (m := q * a + 1) hs
  have hlne : l ≠ [] := by
    intro hnil
    subst l
    simp at hlen
    omega
  obtain ⟨g, t, rfl⟩ := List.exists_cons_of_ne_nil hlne
  have hg : g ∈ intervalGens (q * a + 1) a := hl g (by simp)
  have ht : ∀ z ∈ t, z ∈ intervalGens (q * a + 1) a := by
    intro z hz
    exact hl z (by simp [hz])
  have hsplit : x = g + t.sum := by
    simp only [List.sum_cons] at hsum
    exact hx.trans hsum.symm
  intro hp
  have hgS : g ∈ const3NS q a hq ha :=
    mem_const3NS hq ha |>.mpr (Or.inl (AperyCertificate.InMonoid.of_mem hg))
  have htS : t.sum ∈ const3NS q a hq ha :=
    mem_const3NS hq ha |>.mpr (Or.inl ⟨t, ht, rfl⟩)
  have hgpos : 0 < g := by
    have := intervalGens_ge hg
    omega
  have htpos : 0 < t.sum := by
    have hlen_t : 1 ≤ t.length := by
      simp only [List.length_cons] at hlen
      omega
    have htne : t ≠ [] := by
      intro hnil
      subst t
      simp at hlen
      omega
    obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil t htne
    have hzge := intervalGens_ge (ht z hz)
    have hzle := List.le_sum_of_mem hz
    omega
  exact hp.2.2 g t.sum hgS htS hgpos htpos hsplit

lemma const3NS_primitive_iff {q a x : ℕ} (hq : 4 ≤ q) (ha : 1 ≤ a) :
    x ∈ (const3NS q a hq ha).primitives ↔ ∃ d ≤ a, x = q * a + 1 + d := by
  constructor
  · intro hx
    have hp := (const3NS q a hq ha).mem_primitives.mp hx
    have hlt := (const3NS q a hq ha).primitive_lt_conductor_add_mult hp
    rw [const3NS_conductor, const3NS_mult] at hlt
    have hxS := hp.1
    rcases mem_const3NS hq ha |>.mp hxS with hmono | htail
    · obtain ⟨k, s, hrep, hs⟩ := interval_inMonoid_rep hmono
      have hk : k = 1 := by
        by_cases hk0 : k = 0
        · subst k
          simp at hrep
          have := hp.2.1
          omega
        · have hk2 : k < 2 := by
            by_contra hge
            exact const3NS_not_primitive_of_rep hq ha (by omega) hrep hs hp
          omega
      subst k
      refine ⟨s, by simpa using hs, by simpa using hrep⟩
    · have hr : x = q * (q * a + 1) + (x - q * (q * a + 1)) := by omega
      have hrest : x - q * (q * a + 1) < q * a + 1 := by omega
      have hbound : x - q * (q * a + 1) ≤ q * a := by omega
      exact (const3NS_not_primitive_of_rep hq ha (k := q) (s := x - q * (q * a + 1))
        (by omega) hr hbound hp).elim
  · rintro ⟨d, hd, rfl⟩
    rw [(const3NS q a hq ha).mem_primitives]
    have hm : q * a + 1 = (const3NS q a hq ha).mult := (const3NS_mult q a hq ha).symm
    have hgS : q * a + 1 + d ∈ const3NS q a hq ha := by
      apply mem_const3NS hq ha |>.mpr
      left
      apply AperyCertificate.InMonoid.of_mem
      exact mem_intervalGens.mpr ⟨d, hd, rfl⟩
    refine ⟨hgS, by omega, ?_⟩
    intro y z hy hz hypos hzpos hsum
    have hym : q * a + 1 ≤ y := by
      rw [← const3NS_mult q a hq ha]
      exact (const3NS q a hq ha).mult_le hy hypos
    have hzm : q * a + 1 ≤ z := by
      rw [← const3NS_mult q a hq ha]
      exact (const3NS q a hq ha).mult_le hz hzpos
    have hqa : 4 * a ≤ q * a := Nat.mul_le_mul_right a hq
    have hlt : q * a + 1 + d < 2 * (q * a + 1) := by omega
    have hge : 2 * (q * a + 1) ≤ y + z := by omega
    omega

lemma const3NS_primitives (q a : ℕ) (hq : 4 ≤ q) (ha : 1 ≤ a) :
    (const3NS q a hq ha).primitives =
      Finset.Icc (q * a + 1) (q * a + 1 + a) := by
  ext x
  rw [const3NS_primitive_iff hq ha, Finset.mem_Icc]
  constructor
  · rintro ⟨d, hd, rfl⟩
    omega
  · intro hx
    refine ⟨x - (q * a + 1), by omega, by omega⟩


lemma pred_mul_add (m k : ℕ) (hk : 1 ≤ k) : (k - 1) * m + m = k * m := by
  calc
    (k - 1) * m + m = ((k - 1) + 1) * m := by ring
    _ = k * m := by rw [Nat.sub_add_cancel hk]

lemma const3_a_lt_mult (q a : ℕ) (hq : 4 ≤ q) : a < q * a + 1 := by
  have hmul : 4 * a ≤ q * a := Nat.mul_le_mul_right a hq
  omega

lemma const3NS_Pleft_eq_primitives (q a : ℕ) (hq : 4 ≤ q) (ha : 1 ≤ a) :
    (const3NS q a hq ha).Pleft = (const3NS q a hq ha).primitives := by
  unfold NS.Pleft
  apply Finset.filter_eq_self.mpr
  intro x hx
  rw [const3NS_primitives, Finset.mem_Icc] at hx
  rw [const3NS_conductor]
  have hmul : 4 * (q * a + 1) ≤ q * (q * a + 1) :=
    Nat.mul_le_mul_right _ hq
  have hma := const3_a_lt_mult q a hq
  omega

lemma const3NS_Pleft (q a : ℕ) (hq : 4 ≤ q) (ha : 1 ≤ a) :
    (const3NS q a hq ha).Pleft = Finset.Icc (q * a + 1) (q * a + 1 + a) := by
  rw [const3NS_Pleft_eq_primitives, const3NS_primitives]

lemma const3NS_nLeft (q a : ℕ) (hq : 4 ≤ q) (ha : 1 ≤ a) :
    nLeft (const3NS q a hq ha) = a + 1 := by
  unfold nLeft
  rw [const3NS_Pleft, Nat.card_Icc]
  omega

lemma const3NS_embeddingDim (q a : ℕ) (hq : 4 ≤ q) (ha : 1 ≤ a) :
    (const3NS q a hq ha).embeddingDim = a + 1 := by
  unfold NS.embeddingDim
  rw [const3NS_primitives, Nat.card_Icc]
  omega

lemma const3NS_levelOne (q a : ℕ) (hq : 4 ≤ q) (ha : 1 ≤ a) :
    IsLevelOneConcentrated (const3NS q a hq ha) := by
  refine ⟨Finset.Icc 1 a, ?_, ?_, ?_⟩
  · rw [Nat.card_Icc]
    omega
  · intro d hd
    rw [Finset.mem_Icc] at hd
    rw [const3NS_mult, const3NS_rho]
    have hma := const3_a_lt_mult q a hq
    omega
  · rw [const3NS_Pleft, const3NS_mult]
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
    constructor
    · intro hx
      by_cases hxm : x = q * a + 1
      · exact Or.inl hxm
      · refine Or.inr ⟨x - (q * a + 1), ⟨by omega, by omega⟩, by omega⟩
    · rintro (rfl | ⟨d, hd, rfl⟩)
      · exact ⟨le_rfl, by omega⟩
      · exact ⟨by omega, by omega⟩

lemma const3NS_p_one (q a : ℕ) (hq : 4 ≤ q) (ha : 1 ≤ a) :
    (const3NS q a hq ha).p 1 = a + 1 := by
  have hP : (const3NS q a hq ha).Plevel 1 =
      (const3NS q a hq ha).primitives := by
    ext x
    rw [(const3NS q a hq ha).mem_Plevel]
    constructor
    · exact fun hx => hx.2.2
    · intro hx
      have hxS := ((const3NS q a hq ha).mem_primitives.mp hx).1
      refine ⟨hxS, ?_, hx⟩
      rw [const3NS_primitives, Finset.mem_Icc] at hx
      unfold NS.inLevel
      rw [const3NS_mult, const3NS_rho]
      have hma := const3_a_lt_mult q a hq
      omega
  unfold NS.p
  rw [hP, const3NS_primitives, Nat.card_Icc]
  omega

lemma const3NS_p_zero (q a : ℕ) (hq : 4 ≤ q) (ha : 1 ≤ a)
    {j : ℕ} (hj : 2 ≤ j) : (const3NS q a hq ha).p j = 0 := by
  have hP : (const3NS q a hq ha).Plevel j = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    have hprim := ((const3NS q a hq ha).mem_Plevel.mp hx).2.2
    have hlev := ((const3NS q a hq ha).mem_Plevel.mp hx).2.1
    rw [const3NS_primitives, Finset.mem_Icc] at hprim
    unfold NS.inLevel at hlev
    rw [const3NS_mult, const3NS_rho] at hlev
    simp only [Nat.sub_zero] at hlev
    have hma := const3_a_lt_mult q a hq
    have hmul : 2 * (q * a + 1) ≤ j * (q * a + 1) :=
      Nat.mul_le_mul_right _ hj
    omega
  unfold NS.p
  rw [hP]
  simp

lemma const3NS_sub_mult_not_mem {q a k s : ℕ} (hq : 4 ≤ q) (ha : 1 ≤ a)
    (hk : 1 ≤ k) (hkq : k ≤ q) (hs : s ≤ k * a)
    (hlower : (k - 1) * a < s) :
    k * (q * a + 1) + s - (q * a + 1) ∉ const3NS q a hq ha := by
  have hm : 0 < q * a + 1 := by omega
  have hma := const3_a_lt_mult q a hq
  have hkam : k * a ≤ q * a := Nat.mul_le_mul_right a hkq
  have hslt : s < q * a + 1 := by omega
  have hpred := pred_mul_add (q * a + 1) k hk
  have hsub : k * (q * a + 1) + s - (q * a + 1) =
      (k - 1) * (q * a + 1) + s := by omega
  rw [hsub]
  intro hx
  have hupper : (k - 1) * (q * a + 1) + s < q * (q * a + 1) := by
    have hmul : k * (q * a + 1) ≤ q * (q * a + 1) :=
      Nat.mul_le_mul_right _ hkq
    omega
  rcases mem_const3NS hq ha |>.mp hx with hmono | htail
  · obtain ⟨k', s', hrep, hs'⟩ := interval_inMonoid_rep hmono
    have hk'lt : k' < q := by
      by_contra hge
      have hmul : q * (q * a + 1) ≤ k' * (q * a + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have hk'le : k' ≤ q - 1 := by omega
    have hqa : (q - 1) * a + a = q * a := by
      calc
        (q - 1) * a + a = ((q - 1) + 1) * a := by ring
        _ = q * a := by rw [Nat.sub_add_cancel (by omega : 1 ≤ q)]
    have hs'lt : s' < q * a + 1 := by
      have hle : k' * a ≤ (q - 1) * a := Nat.mul_le_mul_right a hk'le
      omega
    have huniq := interval_rep_unique hm hslt hs'lt hrep
    rcases huniq with ⟨rfl, rfl⟩
    omega
  · omega


lemma const3NS_mem_of_rep {q a x k s : ℕ} (hq : 4 ≤ q) (ha : 1 ≤ a)
    (hx : x = k * (q * a + 1) + s) (hs : s ≤ k * a) :
    x ∈ const3NS q a hq ha := by
  apply mem_const3NS hq ha |>.mpr
  exact Or.inl (interval_inMonoid_iff.mpr ⟨k, s, hx, hs⟩)

lemma const3NS_rep_of_mem_lt {q a x : ℕ} (hq : 4 ≤ q) (ha : 1 ≤ a)
    (hx : x ∈ const3NS q a hq ha)
    (hlt : x < q * (q * a + 1) + (q * a + 1)) :
    ∃ k s : ℕ, x = k * (q * a + 1) + s ∧ k ≤ q ∧ s ≤ k * a := by
  by_cases htail : q * (q * a + 1) ≤ x
  · refine ⟨q, x - q * (q * a + 1), ?_, le_rfl, ?_⟩
    · omega
    · omega
  · rcases mem_const3NS hq ha |>.mp hx with hmono | htail'
    · obtain ⟨k, s, hrep, hs⟩ := interval_inMonoid_rep hmono
      refine ⟨k, s, hrep, ?_, hs⟩
      by_contra hk
      have hmul : q * (q * a + 1) ≤ k * (q * a + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    · omega

lemma const3NS_apery_iff {q a x : ℕ} (hq : 4 ≤ q) (ha : 1 ≤ a) :
    x ∈ (const3NS q a hq ha).apery ↔
      ∃ k s : ℕ, x = k * (q * a + 1) + s ∧ k ≤ q ∧ s ≤ k * a ∧
        (k = 0 ∨ (k - 1) * a < s) := by
  constructor
  · intro hx
    have hx' := (const3NS q a hq ha).mem_apery.mp hx
    have hlt := (const3NS q a hq ha).apery_lt_conductor_add_mult hx'
    rw [const3NS_conductor, const3NS_mult] at hlt
    obtain ⟨k, s, hrep, hkq, hs⟩ := const3NS_rep_of_mem_lt hq ha hx'.1 hlt
    refine ⟨k, s, hrep, hkq, hs, ?_⟩
    by_cases hk : k = 0
    · exact Or.inl hk
    · right
      by_contra hlower
      have hsle : s ≤ (k - 1) * a := by omega
      have hk1 : 1 ≤ k := by omega
      have hpred := pred_mul_add (q * a + 1) k hk1
      have hsub : x - (q * a + 1) = (k - 1) * (q * a + 1) + s := by
        omega
      have hxmS : x - (q * a + 1) ∈ const3NS q a hq ha := by
        rw [hsub]
        exact const3NS_mem_of_rep hq ha rfl hsle
      have hxmnot := hx'.2.resolve_left (by
        rw [const3NS_mult]
        omega)
      rw [const3NS_mult] at hxmnot
      exact hxmnot hxmS
  · rintro ⟨k, s, rfl, hkq, hs, hcase⟩
    apply (const3NS q a hq ha).mem_apery.mpr
    refine ⟨const3NS_mem_of_rep hq ha rfl hs, ?_⟩
    rw [const3NS_mult]
    by_cases hk : k = 0
    · left
      subst k
      simp only [Nat.zero_mul, Nat.zero_add]
      have hm : 0 < q * a + 1 := by omega
      omega
    · right
      exact const3NS_sub_mult_not_mem hq ha (by omega) hkq hs (by omega)

lemma const3NS_Xlevel (q a j : ℕ) (hq : 4 ≤ q) (ha : 1 ≤ a)
    (hj : 1 ≤ j) (hjq : j ≤ q) :
    (const3NS q a hq ha).Xlevel j =
      (Finset.Ioc ((j - 1) * a) (j * a)).image
        (fun s => j * (q * a + 1) + s) := by
  ext x
  rw [(const3NS q a hq ha).mem_Xlevel, const3NS_apery_iff hq ha]
  constructor
  · rintro ⟨⟨k, s, hrep, hkq, hs, hcase⟩, hlev⟩
    have hkam : k * a ≤ q * a := Nat.mul_le_mul_right a hkq
    have hslt : s < q * a + 1 := by omega
    unfold NS.inLevel at hlev
    rw [const3NS_mult, const3NS_rho] at hlev
    simp only [Nat.sub_zero] at hlev
    have hkb : k * (q * a + 1) ≤ x ∧ x < (k + 1) * (q * a + 1) := by
      rw [hrep, Nat.add_mul, Nat.one_mul]
      constructor <;> omega
    have hkj : k = j := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmul : (k + 1) * (q * a + 1) ≤ j * (q * a + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      · have hmul : (j + 1) * (q * a + 1) ≤ k * (q * a + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
    subst j
    apply Finset.mem_image.mpr
    refine ⟨s, ?_, by simpa using hrep.symm⟩
    rw [Finset.mem_Ioc]
    exact ⟨by omega, hs⟩
  · intro hx
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_Ioc] at hs
    have hjam : j * a ≤ q * a := Nat.mul_le_mul_right a hjq
    have hslt : s < q * a + 1 := by omega
    constructor
    · exact ⟨j, s, rfl, hjq, hs.2, Or.inr hs.1⟩
    · unfold NS.inLevel
      rw [const3NS_mult, const3NS_rho]
      simp only [Nat.sub_zero]
      rw [Nat.add_mul, Nat.one_mul]
      omega

lemma const3NS_Xlevel_card (q a j : ℕ) (hq : 4 ≤ q) (ha : 1 ≤ a)
    (hj : 1 ≤ j) (hjq : j ≤ q) :
    ((const3NS q a hq ha).Xlevel j).card = a := by
  rw [const3NS_Xlevel q a j hq ha hj hjq]
  rw [Finset.card_image_of_injective]
  · rw [Nat.card_Ioc]
    have hpred := pred_mul_add a j hj
    omega
  · intro x y hxy
    exact Nat.add_left_cancel hxy


lemma const3NS_alpha_of_lt (q a j : ℕ) (hq : 4 ≤ q) (ha : 1 ≤ a)
    (hj : 1 ≤ j) (hjq : j < q) :
    (const3NS q a hq ha).alpha j = a := by
  unfold NS.alpha
  rw [const3NS_depth]
  simp only [if_pos hjq]
  exact const3NS_Xlevel_card q a j hq ha hj (by omega)

lemma const3NS_alpha_zero (q a : ℕ) (hq : 4 ≤ q) (ha : 1 ≤ a) :
    (const3NS q a hq ha).alpha 0 = 1 := by
  have hqS : 2 ≤ (const3NS q a hq ha).q := by rw [const3NS_depth]; omega
  exact (Paper9.prop_45 (const3NS q a hq ha) hqS).2.2

lemma const3NS_alpha_q (q a : ℕ) (hq : 4 ≤ q) (ha : 1 ≤ a) :
    (const3NS q a hq ha).alpha q = a := by
  have hnon : ∀ x ∈ (const3NS q a hq ha).Xlevel q,
      x ∉ (const3NS q a hq ha).primitives := by
    intro x hx hprim
    have hlev := ((const3NS q a hq ha).mem_Xlevel.mp hx).2
    rw [const3NS_primitives, Finset.mem_Icc] at hprim
    unfold NS.inLevel at hlev
    rw [const3NS_mult, const3NS_rho] at hlev
    simp only [Nat.sub_zero] at hlev
    have hmul : 4 * (q * a + 1) ≤ q * (q * a + 1) :=
      Nat.mul_le_mul_right _ hq
    have hma := const3_a_lt_mult q a hq
    omega
  have halpha : (const3NS q a hq ha).alpha q =
      ((const3NS q a hq ha).Xlevel q).card := by
    unfold NS.alpha
    rw [const3NS_depth]
    simp only [lt_irrefl, ↓reduceIte]
    unfold NS.XqMinusP
    rw [const3NS_depth]
    rw [Finset.filter_true_of_mem hnon]
  rw [halpha]
  exact const3NS_Xlevel_card q a q hq ha (by omega) le_rfl

lemma const3_sum_weights (q : ℕ) (hq : 1 ≤ q) :
    (∑ i ∈ Finset.range (q - 1), (q - (i + 1))) = Nat.choose q 2 := by
  have hrev := Finset.sum_range_reflect (fun i => q - (i + 1)) (q - 1)
  have hsum : (∑ i ∈ Finset.range (q - 1), (q - (i + 1))) =
      ∑ i ∈ Finset.range (q - 1), (i + 1) := by
    rw [← hrev]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i < q - 1 := Finset.mem_range.mp hi
    congr 1
    omega
  rw [hsum]
  have hsucc := Finset.sum_range_succ' (fun i : ℕ => i) (q - 1)
  rw [Nat.sub_add_cancel hq] at hsucc
  calc
    (∑ i ∈ Finset.range (q - 1), (i + 1)) = ∑ i ∈ Finset.range q, i := by
      simpa using hsucc.symm
    _ = q * (q - 1) / 2 := Finset.sum_range_id q
    _ = Nat.choose q 2 := (Nat.choose_two_right q).symm

lemma const3NS_Lcard (q a : ℕ) (hq : 4 ≤ q) (ha : 1 ≤ a) :
    Lcard (const3NS q a hq ha) = const3L q a := by
  have hqS : 2 ≤ (const3NS q a hq ha).q := by rw [const3NS_depth]; omega
  have h45 := Paper9.prop_45 (const3NS q a hq ha) hqS
  have hsplit := Finset.sum_range_succ'
    (fun i => (q - i) * (const3NS q a hq ha).alpha i) (q - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ q)] at hsplit
  unfold Lcard
  rw [h45.2.1, const3NS_depth, hsplit, const3NS_alpha_zero]
  have hsum : (∑ i ∈ Finset.range (q - 1),
      (q - (i + 1)) * (const3NS q a hq ha).alpha (i + 1)) =
      ∑ i ∈ Finset.range (q - 1), (q - (i + 1)) * a := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i < q - 1 := Finset.mem_range.mp hi
    rw [const3NS_alpha_of_lt q a (i + 1) hq ha (by omega) (by omega)]
  rw [hsum, ← Finset.sum_mul, const3_sum_weights q (by omega)]
  simp only [Nat.sub_zero, mul_one]
  unfold const3L
  ring

/-- Direct, unconditional realization of the interval family. -/
theorem const3FamilyRealization_proved : Const3FamilyRealization := by
  intro q a hq ha
  let S := const3NS q a hq ha
  refine ⟨S, {
    mult := const3NS_mult q a hq ha
    conductor := by dsimp [S]; rw [const3NS_conductor, const3NS_mult]
    depth := const3NS_depth q a hq ha
    rho := const3NS_rho q a hq ha
    levelOne := const3NS_levelOne q a hq ha
    primitives := by dsimp [S]; rw [const3NS_primitives, const3NS_mult]
    alpha_zero := const3NS_alpha_zero q a hq ha
    alpha := by
      intro j hj hjq
      by_cases hqeq : j = q
      · subst j
        exact const3NS_alpha_q q a hq ha
      · exact const3NS_alpha_of_lt q a j hq ha hj (by omega)
    p_one := const3NS_p_one q a hq ha
    p_zero := by
      intro j hj _
      exact const3NS_p_zero q a hq ha hj
    nLeft := const3NS_nLeft q a hq ha
    emb := const3NS_embeddingDim q a hq ha
    Lcard := const3NS_Lcard q a hq ha
  }⟩

/-- Unconditional form of `thm:const3family`. -/
theorem thm_const3family_unconditional (q a : ℕ) (hq : 4 ≤ q) (ha : 1 ≤ a) :
    ∃ S : NS, Const3FamilyData S q a ∧
      (S.W : ℚ) = a * (a - 1) * (Nat.choose q 2 : ℚ) ∧ 0 ≤ S.W ∧
      (((Nat.choose (a + 1) 2 - S.alpha 2 : ℕ) : ℝ) * a) /
        ((Nat.choose (a + 2) 3 - S.alpha 3 + Nat.choose (a + 1) 2 : ℕ) : ℝ) =
          const3Ratio a :=
  thm_const3family const3FamilyRealization_proved q a hq ha

/-- Unconditional form of `cor:const3optimal`. -/
theorem cor_const3optimal_unconditional {C : ℝ} (hC : C < 3) :
    ∃ (q a : ℕ) (S : NS), 4 ≤ q ∧ 1 ≤ a ∧ Const3FamilyData S q a ∧
      C < (((Nat.choose (a + 1) 2 - S.alpha 2 : ℕ) : ℝ) * a) /
        ((Nat.choose (a + 2) 3 - S.alpha 3 + Nat.choose (a + 1) 2 : ℕ) : ℝ) ∧
      (((Nat.choose (a + 1) 2 - S.alpha 2 : ℕ) : ℝ) * a) /
        ((Nat.choose (a + 2) 3 - S.alpha 3 + Nat.choose (a + 1) 2 : ℕ) : ℝ) < 3 :=
  cor_const3optimal const3FamilyRealization_proved hC

end

end Paper15
end NumericalSemigroup
