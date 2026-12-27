import NumericalSemigroup.Paper10Core

/-!
# Paper 10, Proposition `prop:cleanstrata`

This file proves the level-structure theorem for clean allocations at even
depth.  The stratum `cleanStratum s m Δ` is `s m + s Δ`.  The main technical
step is the normal form `j * m + σ`, with `σ ∈ s Δ` and `s ≤ j`, for every
element of the generated monoid `Sinf`.
-/

open scoped BigOperators

namespace NumericalSemigroup
namespace Paper10

/-- The explicit stratum `s X₁ = s m + s Δ` from Proposition `prop:cleanstrata`. -/
noncomputable def cleanStratum (s m : ℕ) (Δ : Finset ℕ) : Finset ℕ :=
  (Paper9.sumSetN Δ s).image (fun σ => s * m + σ)

/-- Membership in `cleanStratum` is exactly the displayed sum representation. -/
lemma mem_cleanStratum {s m x : ℕ} {Δ : Finset ℕ} :
    x ∈ cleanStratum s m Δ ↔ ∃ σ ∈ Paper9.sumSetN Δ s, s * m + σ = x := by
  simp [cleanStratum]

/-- The numerical semigroup attached to a clean allocation, using the fields
already checked by `CleanAlloc`. -/
noncomputable def allocNS (r m rho : ℕ) (Δ : Finset ℕ)
    (h : CleanAlloc r m rho Δ) : NS :=
  cleanNS r m rho Δ h.1 h.2.1 h.2.2.1
    (fun d hd => (h.2.2.2.2.1 d hd).1)

/-- Membership in `allocNS` unfolds to the generated part or the cofinite tail. -/
lemma mem_allocNS {r m rho x : ℕ} {Δ : Finset ℕ} {h : CleanAlloc r m rho Δ} :
    x ∈ allocNS r m rho Δ h ↔ Sinf m Δ x ∨ cleanThreshold r m rho ≤ x := Iff.rfl

/-- The zero-fold sumset contains only zero. -/
lemma sumSetN_zero (Δ : Finset ℕ) : Paper9.sumSetN Δ 0 = {0} := by
  classical
  ext x
  rw [Paper9.mem_sumSetN_iff]
  constructor
  · rintro ⟨u, hu, hcard, hsum⟩
    have hu0 : u = 0 := Multiset.card_eq_zero.mp hcard
    simp [hu0] at hsum
    simp [hsum]
  · intro hx
    have hx0 : x = 0 := by simpa using hx
    subst x
    exact ⟨0, by simp, by simp, by simp⟩

/-- Adding one element of `Δ` increments the exact sumset degree. -/
lemma sumSetN_add_single {Δ : Finset ℕ} {t σ d : ℕ}
    (hσ : σ ∈ Paper9.sumSetN Δ t) (hd : d ∈ Δ) :
    σ + d ∈ Paper9.sumSetN Δ (t + 1) := by
  rw [Paper9.mem_sumSetN_iff] at hσ ⊢
  rcases hσ with ⟨u, hu, hcard, hsum⟩
  refine ⟨d ::ₘ u, ?_, ?_, ?_⟩
  · intro a ha
    rcases Multiset.mem_cons.mp ha with rfl | ha
    · exact hd
    · exact hu a ha
  · simp [hcard]
  · simp [hsum, Nat.add_comm]

/-- Every list of clean generators has the `(j,t,σ)` normal form. -/
lemma cleanNormal_of_genList {m : ℕ} {Δ : Finset ℕ} (l : List ℕ)
    (hl : ∀ a ∈ l, a ∈ cleanGens m Δ) :
    ∃ j t σ : ℕ, t ≤ j ∧ σ ∈ Paper9.sumSetN Δ t ∧ l.sum = j * m + σ := by
  induction l with
  | nil =>
      exact ⟨0, 0, 0, le_rfl, by rw [sumSetN_zero]; simp, by simp⟩
  | cons a l ih =>
      have ha : a ∈ cleanGens m Δ := hl a (by simp)
      have htail : ∀ b ∈ l, b ∈ cleanGens m Δ := by
        intro b hb
        exact hl b (by simp [hb])
      rcases ih htail with ⟨j, t, σ, htj, hσ, hsum⟩
      rw [cleanGens, Finset.mem_insert] at ha
      rcases ha with rfl | ha
      · refine ⟨j + 1, t, σ, by omega, hσ, ?_⟩
        simp only [List.sum_cons]
        rw [hsum]
        ring
      · rw [Finset.mem_image] at ha
        rcases ha with ⟨d, hd, rfl⟩
        refine ⟨j + 1, t + 1, σ + d, by omega, sumSetN_add_single hσ hd, ?_⟩
        simp only [List.sum_cons]
        rw [hsum]
        ring

/-- Every element of `Sinf` has the `(j,t,σ)` normal form. -/
lemma cleanNormal_of_Sinf {m x : ℕ} {Δ : Finset ℕ} (hx : Sinf m Δ x) :
    ∃ j t σ : ℕ, t ≤ j ∧ σ ∈ Paper9.sumSetN Δ t ∧ x = j * m + σ := by
  rcases hx with ⟨l, hl, hsum⟩
  rcases cleanNormal_of_genList l hl with ⟨j, t, σ, htj, hσ, hnormal⟩
  exact ⟨j, t, σ, htj, hσ, hsum ▸ hnormal⟩

/-- The sum of all elements of a multiset with multiplicity offset is in `Sinf`. -/
lemma sinf_multiset_sum {m : ℕ} {Δ : Finset ℕ} (u : Multiset ℕ)
    (hu : ∀ a ∈ u, a ∈ Δ) : Sinf m Δ (u.card * m + u.sum) := by
  induction u using Multiset.induction_on with
  | empty => simpa [Sinf] using (GenMonoid.zero (cleanGens m Δ))
  | @cons a u ih =>
      have haΔ : a ∈ Δ := hu a (by simp)
      have ha : Sinf m Δ (m + a) := by
        apply GenMonoid.of_mem
        rw [cleanGens, Finset.mem_insert]
        exact Or.inr (Finset.mem_image.mpr ⟨a, haΔ, rfl⟩)
      have ht : Sinf m Δ (u.card * m + u.sum) := by
        apply ih
        intro b hb
        exact hu b (by simp [hb])
      have hadd := GenMonoid.add ha ht
      have heq : (a ::ₘ u).card * m + (a ::ₘ u).sum =
          (m + a) + (u.card * m + u.sum) := by
        simp only [Multiset.card_cons, Multiset.sum_cons, Nat.succ_mul]
        ring
      rw [heq]
      exact hadd

/-- An exact `t`-fold sum gives an element with `j = t` in `Sinf`. -/
lemma sinf_of_sumSetN {m t σ : ℕ} {Δ : Finset ℕ}
    (hσ : σ ∈ Paper9.sumSetN Δ t) : Sinf m Δ (t * m + σ) := by
  rw [Paper9.mem_sumSetN_iff] at hσ
  rcases hσ with ⟨u, hu, hcard, hsum⟩
  simpa [hcard, hsum] using sinf_multiset_sum (m := m) u hu

/-- Every multiple of `m` belongs to `Sinf`. -/
lemma sinf_mul (m n : ℕ) (Δ : Finset ℕ) : Sinf m Δ (n * m) := by
  induction n with
  | zero => simpa [Sinf] using (GenMonoid.zero (cleanGens m Δ))
  | succ n ih =>
      have hm : Sinf m Δ m := by
        apply GenMonoid.of_mem
        simp [cleanGens]
      have hadd := GenMonoid.add ih hm
      have heq : (n + 1) * m = n * m + m := by ring
      rw [heq]
      exact hadd

/-- Conversely, every `(j,t,σ)` normal form belongs to `Sinf`. -/
lemma Sinf_of_cleanNormal {m x : ℕ} {Δ : Finset ℕ}
    (hx : ∃ j t σ : ℕ, t ≤ j ∧ σ ∈ Paper9.sumSetN Δ t ∧ x = j * m + σ) :
    Sinf m Δ x := by
  rcases hx with ⟨j, t, σ, htj, hσ, rfl⟩
  have h₁ : Sinf m Δ ((j - t) * m) := sinf_mul m (j - t) Δ
  have h₂ : Sinf m Δ (t * m + σ) := sinf_of_sumSetN hσ
  have hadd := GenMonoid.add h₁ h₂
  have heq : j * m + σ = (j - t) * m + (t * m + σ) := by
    calc
      j * m + σ = ((j - t) + t) * m + σ := by rw [Nat.sub_add_cancel htj]
      _ = (j - t) * m + (t * m + σ) := by ring
  rw [heq]
  exact hadd

/-- The two normal-form directions combine into an exact membership criterion. -/
lemma Sinf_iff_cleanNormal {m x : ℕ} {Δ : Finset ℕ} :
    Sinf m Δ x ↔ ∃ j t σ : ℕ,
      t ≤ j ∧ σ ∈ Paper9.sumSetN Δ t ∧ x = j * m + σ :=
  ⟨cleanNormal_of_Sinf, Sinf_of_cleanNormal⟩

/-- Every `t`-fold sum is bounded below by `t * min Δ`. -/
lemma sumSetN_lower {Δ : Finset ℕ} {t σ : ℕ}
    (hσ : σ ∈ Paper9.sumSetN Δ t) : t * minOf Δ ≤ σ := by
  rw [Paper9.mem_sumSetN_iff] at hσ
  rcases hσ with ⟨u, hu, hcard, hsum⟩
  rw [← hcard, ← hsum]
  exact Paper9.sum_ge_card_mul (fun a ha => minOf_le (hu a ha))

/-- Every `t`-fold sum is bounded above by `t * max Δ`. -/
lemma sumSetN_upper {Δ : Finset ℕ} {t σ : ℕ}
    (hσ : σ ∈ Paper9.sumSetN Δ t) : σ ≤ t * maxOf Δ := by
  rw [Paper9.mem_sumSetN_iff] at hσ
  rcases hσ with ⟨u, hu, hcard, hsum⟩
  subst t
  subst σ
  induction u using Multiset.induction_on with
  | empty => simp
  | @cons a u ih =>
      have ha : a ≤ maxOf Δ := le_maxOf (hu a (by simp))
      have htail : ∀ b ∈ u, b ≤ maxOf Δ := by
        intro b hb
        exact le_maxOf (hu b (by simp [hb]))
      have ih' : u.sum ≤ u.card * maxOf Δ := ih (fun b hb => hu b (by simp [hb]))
      simp only [Multiset.sum_cons, Multiset.card_cons, Nat.succ_mul]
      omega

/-- Every clean generator is at least `m`. -/
lemma clean_gen_ge {m a : ℕ} {Δ : Finset ℕ}
    (hΔ : ∀ d ∈ Δ, 1 ≤ d) (ha : a ∈ cleanGens m Δ) : m ≤ a := by
  rw [cleanGens, Finset.mem_insert] at ha
  rcases ha with rfl | ha
  · exact le_rfl
  · rw [Finset.mem_image] at ha
    rcases ha with ⟨d, hd, rfl⟩
    have := hΔ d hd
    omega

/-- The multiplicity of the semigroup of a clean allocation is `m`. -/
lemma alloc_mult (r m rho : ℕ) (Δ : Finset ℕ) (h : CleanAlloc r m rho Δ) :
    (allocNS r m rho Δ h).mult = m := by
  have hm : Sinf m Δ m := by
    apply GenMonoid.of_mem
    simp [cleanGens]
  apply le_antisymm
  · exact (allocNS r m rho Δ h).mult_le (mem_allocNS.mpr (Or.inl hm))
      (by have := h.2.1; omega)
  · have hmem : (allocNS r m rho Δ h).mult ∈ allocNS r m rho Δ h :=
      (allocNS r m rho Δ h).mult_mem
    rw [mem_allocNS] at hmem
    rcases hmem with hgen | htail
    · have hpos : 0 < (allocNS r m rho Δ h).mult := (allocNS r m rho Δ h).mult_pos
      obtain ⟨l, hl, hsum⟩ := hgen
      have hge : ∀ a ∈ cleanGens m Δ, m ≤ a :=
        fun a ha => clean_gen_ge (fun d hd => (h.2.2.2.2.1 d hd).1) ha
      rcases GenMonoid.sum_ge hge ⟨l, hl, hsum⟩ with hzero | hmle
      · omega
      · exact hmle
    · change 2 * r * m - rho ≤ (allocNS r m rho Δ h).mult at htail
      have hr := h.1
      have hm2 := h.2.1
      have hrho := h.2.2.1
      have hmul : 2 * m ≤ 2 * r * m := by nlinarith
      omega

/-- The integer immediately below the clean threshold is a gap. -/
lemma alloc_gap (r m rho : ℕ) (Δ : Finset ℕ) (h : CleanAlloc r m rho Δ) :
    cleanThreshold r m rho - 1 ∉ allocNS r m rho Δ h := by
  rw [mem_allocNS]
  have hD := h.2.2.2.2.2.2.2.2.2.2
  have hpos : 0 < cleanThreshold r m rho := by
    unfold cleanThreshold
    have hr := h.1
    have hm := h.2.1
    have hrho := h.2.2.1
    have hmul : 2 * m ≤ 2 * r * m := by nlinarith
    omega
  push Not
  constructor
  · exact hD
  · omega

/-- The conductor of a clean allocation is exactly `2 r m - ρ`. -/
lemma alloc_conductor (r m rho : ℕ) (Δ : Finset ℕ) (h : CleanAlloc r m rho Δ) :
    (allocNS r m rho Δ h).conductor = cleanThreshold r m rho := by
  let S := allocNS r m rho Δ h
  let C := cleanThreshold r m rho
  have hgap : C - 1 ∉ S := alloc_gap r m rho Δ h
  have hlow : C - 1 ≤ S.frob := S.le_frob hgap
  have hhigh : S.frob ≤ C - 1 := by
    classical
    unfold NS.frob
    apply Finset.max'_le
    intro n hn
    have hngap : n ∉ S := (S.mem_gapsFinset).1 hn
    have hnot : ¬ C ≤ n := by
      intro hc
      exact hngap (mem_allocNS.mpr (Or.inr hc))
    omega
  have hfrob : S.frob = C - 1 := le_antisymm hhigh hlow
  have hC : 0 < C := by
    unfold C cleanThreshold
    have hr := h.1
    have hm := h.2.1
    have hrho := h.2.2.1
    have hmul : 2 * m ≤ 2 * r * m := by nlinarith
    omega
  change S.frob + 1 = C
  omega

/-- The depth of a clean allocation is `2 r`. -/
lemma alloc_q (r m rho : ℕ) (Δ : Finset ℕ) (h : CleanAlloc r m rho Δ) :
    (allocNS r m rho Δ h).q = 2 * r := by
  unfold NS.q
  rw [alloc_conductor r m rho Δ h, alloc_mult r m rho Δ h]
  have hrho := h.2.2.1
  have hm := h.2.1
  have hr := h.1
  have hmul : 2 * m ≤ 2 * r * m := by nlinarith
  unfold cleanThreshold
  apply Nat.div_eq_of_lt_le (k := 2 * r) (n := m)
  · omega
  · have hid : (2 * r + 1) * m = 2 * r * m + m := by ring
    rw [hid]
    omega

/-- The clean-allocation parameter `ρ` agrees with `NS.rho`. -/
lemma alloc_rho (r m rho : ℕ) (Δ : Finset ℕ) (h : CleanAlloc r m rho Δ) :
    (allocNS r m rho Δ h).rho = rho := by
  unfold NS.rho
  rw [alloc_q r m rho Δ h, alloc_mult r m rho Δ h, alloc_conductor r m rho Δ h]
  unfold cleanThreshold
  have hrho := h.2.2.1
  have hm := h.2.1
  have hr := h.1
  have hmul : 2 * m ≤ 2 * r * m := by nlinarith
  omega

/-- Level intervals at distinct indices are disjoint. -/
lemma inLevel_index_unique {S : NS} {i j x : ℕ}
    (hi : S.inLevel i x) (hj : S.inLevel j x) : i = j := by
  rcases lt_trichotomy i j with hij | hij | hji
  · have hmul : (i + 1) * S.mult ≤ j * S.mult :=
      Nat.mul_le_mul_right S.mult (by omega)
    have hsub := Nat.sub_le_sub_right hmul S.rho
    have hlt := hi.2
    have hge := hj.1
    omega
  · exact hij
  · have hmul : (j + 1) * S.mult ≤ i * S.mult :=
      Nat.mul_le_mul_right S.mult (by omega)
    have hsub := Nat.sub_le_sub_right hmul S.rho
    have hlt := hj.2
    have hge := hi.1
    omega

/-- The lower inequality in condition (A), cast to natural numbers. -/
lemma clean_A_lower_nat {r m rho s : ℕ} {Δ : Finset ℕ}
    (h : CleanAlloc r m rho Δ) (hs1 : 1 ≤ s) (hsr : s ≤ r) :
    (s - 1) * m ≤ s * minOf Δ + rho := by
  have hi := h.2.2.2.2.2.1 s hs1 hsr
  have hs : ((s - 1 : ℕ) : ℤ) = (s : ℤ) - 1 := Nat.cast_sub hs1
  have hi' : ((s - 1 : ℕ) : ℤ) * (m : ℤ) ≤
      (s : ℤ) * (minOf Δ : ℤ) + (rho : ℤ) := by
    rw [hs]
    linarith
  exact_mod_cast hi'

/-- The upper inequality in condition (A), cast to natural numbers. -/
lemma clean_A_upper_nat {r m rho s : ℕ} {Δ : Finset ℕ}
    (h : CleanAlloc r m rho Δ) (hs1 : 1 ≤ s) (hsr : s ≤ r) :
    s * maxOf Δ + rho < s * m := by
  have hi := h.2.2.2.2.2.2.1 s hs1 hsr
  have hi' : (s : ℤ) * (maxOf Δ : ℤ) + (rho : ℤ) < (s : ℤ) * (m : ℤ) := by
    linarith
  exact_mod_cast hi'

/-- The lower inequality in condition (B), cast to natural numbers. -/
lemma clean_B_lower_nat {r m rho : ℕ} {Δ : Finset ℕ}
    (h : CleanAlloc r m rho Δ) :
    (r - 1) * m ≤ (r + 1) * minOf Δ + rho := by
  have hi := h.2.2.2.2.2.2.2.1
  have hr : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := Nat.cast_sub h.1
  have hi' : ((r - 1 : ℕ) : ℤ) * (m : ℤ) ≤
      ((r + 1 : ℕ) : ℤ) * (minOf Δ : ℤ) + (rho : ℤ) := by
    rw [hr]
    norm_num [Nat.cast_add, Nat.cast_one] at *
    linarith
  exact_mod_cast hi'

/-- The upper inequality in condition (B), cast to natural numbers. -/
lemma clean_B_upper_nat {r m rho : ℕ} {Δ : Finset ℕ}
    (h : CleanAlloc r m rho Δ) :
    (r + 1) * maxOf Δ + rho < r * m := by
  have hi := h.2.2.2.2.2.2.2.2.1
  have hi' : ((r + 1 : ℕ) : ℤ) * (maxOf Δ : ℤ) + (rho : ℤ) <
      (r : ℤ) * (m : ℤ) := by
    norm_num [Nat.cast_add, Nat.cast_one] at *
    linarith
  exact_mod_cast hi'

/-- The parameter `ρ` is below `2 r m`, so the displayed threshold is honest. -/
lemma rho_le_two_mul {r m rho : ℕ} {Δ : Finset ℕ}
    (h : CleanAlloc r m rho Δ) : rho ≤ 2 * r * m := by
  have hr := h.1
  have hm := h.2.1
  have hrho := h.2.2.1
  have hmul : 2 * m ≤ 2 * r * m := by nlinarith
  omega

/-- Any stratum of degree at least `r+1` lies at or above the conductor. -/
lemma threshold_le_stratum_of_large {r m rho t σ : ℕ} {Δ : Finset ℕ}
    (h : CleanAlloc r m rho Δ) (ht : r + 1 ≤ t)
    (hσ : σ ∈ Paper9.sumSetN Δ t) :
    cleanThreshold r m rho ≤ t * m + σ := by
  have hb := clean_B_lower_nat (Δ := Δ) h
  have hlo := sumSetN_lower hσ
  have hmulm := Nat.mul_le_mul_right m ht
  have hmulmin := Nat.mul_le_mul_right (minOf Δ) ht
  have hsplit : 2 * r = (r + 1) + (r - 1) := by have := h.1; omega
  have hrle := rho_le_two_mul (Δ := Δ) h
  unfold cleanThreshold
  rw [hsplit, Nat.add_mul]
  omega

/-- Condition (A) places the `s`-stratum precisely in level `2s-1`. -/
lemma odd_stratum_bounds {r m rho s σ : ℕ} {Δ : Finset ℕ}
    (h : CleanAlloc r m rho Δ) (hs1 : 1 ≤ s) (hsr : s ≤ r)
    (hσ : σ ∈ Paper9.sumSetN Δ s) :
    (2 * s - 1) * m - rho ≤ s * m + σ ∧
      s * m + σ < ((2 * s - 1) + 1) * m - rho := by
  have hlo := sumSetN_lower hσ
  have hup := sumSetN_upper hσ
  have hAlo := clean_A_lower_nat h hs1 hsr
  have hAhi := clean_A_upper_nat h hs1 hsr
  constructor
  · have hsplit : 2 * s - 1 = s + (s - 1) := by omega
    rw [hsplit, Nat.add_mul]
    omega
  · have hsplit : (2 * s - 1) + 1 = 2 * s := by omega
    rw [hsplit]
    have hid : (2 * s) * m = s * m + s * m := by ring
    rw [hid]
    omega

/-- Condition (B) places the `(r+1)`-stratum in the top level `2r`. -/
lemma top_stratum_bounds {r m rho σ : ℕ} {Δ : Finset ℕ}
    (h : CleanAlloc r m rho Δ) (hσ : σ ∈ Paper9.sumSetN Δ (r + 1)) :
    (2 * r) * m - rho ≤ (r + 1) * m + σ ∧
      (r + 1) * m + σ < (2 * r + 1) * m - rho := by
  have hlo := sumSetN_lower hσ
  have hup := sumSetN_upper hσ
  have hBlo := clean_B_lower_nat (Δ := Δ) h
  have hBhi := clean_B_upper_nat (Δ := Δ) h
  constructor
  · have hsplit : 2 * r = (r + 1) + (r - 1) := by have := h.1; omega
    rw [hsplit, Nat.add_mul]
    omega
  · have hid : (2 * r + 1) * m = (r + 1) * m + r * m := by ring
    rw [hid]
    omega

/-- An odd stratum below the top is below the clean conductor. -/
lemma stratum_lt_threshold {r m rho s x : ℕ} {Δ : Finset ℕ}
    (h : CleanAlloc r m rho Δ) (hs1 : 1 ≤ s) (hsr : s ≤ r)
    (hx : x ∈ cleanStratum s m Δ) : x < cleanThreshold r m rho := by
  rcases mem_cleanStratum.mp hx with ⟨σ, hσ, rfl⟩
  have hup := (odd_stratum_bounds h hs1 hsr hσ).2
  have hmul : ((2 * s - 1) + 1) * m ≤ (2 * r) * m := by
    apply Nat.mul_le_mul_right
    omega
  have hsub := Nat.sub_le_sub_right hmul rho
  unfold cleanThreshold
  omega

/-- Every positive-index level of `allocNS` consists of positive elements. -/
lemma alloc_pos_of_inLevel {r m rho j x : ℕ} {Δ : Finset ℕ}
    (h : CleanAlloc r m rho Δ) (hj : 1 ≤ j)
    (hx : (allocNS r m rho Δ h).inLevel j x) : 0 < x := by
  have hlow := hx.1
  rw [alloc_mult r m rho Δ h, alloc_rho r m rho Δ h] at hlow
  have hmul : m ≤ j * m := by
    have := Nat.mul_le_mul_right m hj
    simpa using this
  have hsub := Nat.sub_le_sub_right hmul rho
  have hrho := h.2.2.1
  have hm := h.2.1
  omega

/-- Below the conductor, an Apéry element has equal generator and `Δ`-sum
counts, and its common count is at most `r`. -/
lemma apery_normal_below {r m rho x : ℕ} {Δ : Finset ℕ}
    (h : CleanAlloc r m rho Δ)
    (hxS : x ∈ allocNS r m rho Δ h) (hxC : x < cleanThreshold r m rho)
    (hxAp : (allocNS r m rho Δ h).IsApery x) :
    ∃ t σ : ℕ, t ≤ r ∧ σ ∈ Paper9.sumSetN Δ t ∧ x = t * m + σ := by
  unfold NS.IsApery at hxAp
  rw [alloc_mult r m rho Δ h] at hxAp
  rw [mem_allocNS] at hxS
  rcases hxS with hgen | htail
  swap
  · omega
  rcases cleanNormal_of_Sinf hgen with ⟨j, t, σ, htj, hσ, hx⟩
  have htjeq : t = j := by
    by_contra hne
    have htlt : t < j := by omega
    have hj1 : 1 ≤ j := by omega
    have hsubeq : x - m = (j - 1) * m + σ := by
      have hjm : j * m = (j - 1) * m + m := by
        rw [← Nat.succ_mul]
        congr 1
        omega
      rw [hx, hjm]
      omega
    have hprevSinf : Sinf m Δ (x - m) := by
      rw [hsubeq]
      apply Sinf_of_cleanNormal
      exact ⟨j - 1, t, σ, by omega, hσ, rfl⟩
    have hprevS : x - m ∈ allocNS r m rho Δ h :=
      mem_allocNS.mpr (Or.inl hprevSinf)
    rcases hxAp.2 with hlt | hnot
    · have hmul : 1 * m ≤ j * m := Nat.mul_le_mul_right m hj1
      rw [hx] at hlt
      omega
    · exact hnot hprevS
  subst j
  refine ⟨t, σ, ?_, hσ, hx⟩
  by_contra htr
  have htbig : r + 1 ≤ t := by omega
  have hc := threshold_le_stratum_of_large h htbig hσ
  rw [← hx] at hc
  omega

/-- Condition (C) makes every stratum element of degree `1 ≤ t ≤ r+1`
Apéry, provided it lies in the first top-level interval. -/
lemma isApery_stratum {r m rho t σ : ℕ} {Δ : Finset ℕ}
    (h : CleanAlloc r m rho Δ) (ht1 : 1 ≤ t) (htr : t ≤ r + 1)
    (hσ : σ ∈ Paper9.sumSetN Δ t)
    (hxlt : t * m + σ < cleanThreshold r m rho + m) :
    (allocNS r m rho Δ h).IsApery (t * m + σ) := by
  have hxS : t * m + σ ∈ allocNS r m rho Δ h :=
    mem_allocNS.mpr (Or.inl (sinf_of_sumSetN hσ))
  refine ⟨hxS, Or.inr ?_⟩
  rw [alloc_mult r m rho Δ h]
  have hmul : 1 * m ≤ t * m := Nat.mul_le_mul_right m ht1
  have hsubeq : t * m + σ - m = (t - 1) * m + σ := by
    have htm : t * m = (t - 1) * m + m := by
      rw [← Nat.succ_mul]
      congr 1
      omega
    rw [htm]
    omega
  intro hprev
  have hprevlt : t * m + σ - m < cleanThreshold r m rho := by omega
  rw [mem_allocNS] at hprev
  rcases hprev with hgen | htail
  · have hC := h.2.2.2.2.2.2.2.2.2.1 t ht1 htr σ hσ
    apply hC
    rwa [← hsubeq]
  · omega

/-- The `s`-stratum is contained in Apéry level `2s-1`. -/
lemma odd_stratum_inLevel {r m rho s x : ℕ} {Δ : Finset ℕ}
    (h : CleanAlloc r m rho Δ) (hs1 : 1 ≤ s) (hsr : s ≤ r)
    (hx : x ∈ cleanStratum s m Δ) :
    (allocNS r m rho Δ h).inLevel (2 * s - 1) x := by
  rcases mem_cleanStratum.mp hx with ⟨σ, hσ, rfl⟩
  unfold NS.inLevel
  rw [alloc_mult r m rho Δ h, alloc_rho r m rho Δ h]
  exact odd_stratum_bounds h hs1 hsr hσ

/-- The `(r+1)`-stratum is contained in the top level `2r`. -/
lemma top_stratum_inLevel {r m rho x : ℕ} {Δ : Finset ℕ}
    (h : CleanAlloc r m rho Δ) (hx : x ∈ cleanStratum (r + 1) m Δ) :
    (allocNS r m rho Δ h).inLevel (2 * r) x := by
  rcases mem_cleanStratum.mp hx with ⟨σ, hσ, rfl⟩
  unfold NS.inLevel
  rw [alloc_mult r m rho Δ h, alloc_rho r m rho Δ h]
  have hb := top_stratum_bounds h hσ
  have hid : (2 * r + 1) = (2 * r) + 1 := by omega
  exact hb

/-- **Proposition `prop:cleanstrata`, odd levels.**  For `1 ≤ s ≤ r`,
`X_{2s-1}` is exactly `s m + s Δ`. -/
lemma alloc_Xlevel_odd {r m rho s : ℕ} {Δ : Finset ℕ}
    (h : CleanAlloc r m rho Δ) (hs1 : 1 ≤ s) (hsr : s ≤ r) :
    (allocNS r m rho Δ h).Xlevel (2 * s - 1) = cleanStratum s m Δ := by
  classical
  let S := allocNS r m rho Δ h
  ext x
  constructor
  · intro hx
    have hx' := (S.mem_Xlevel).1 hx
    have hxAp : S.IsApery x := (S.mem_apery).1 hx'.1
    have hxlev := hx'.2
    have hxC : x < cleanThreshold r m rho := by
      have hup := hxlev.2
      rw [alloc_mult r m rho Δ h, alloc_rho r m rho Δ h] at hup
      have hmul : ((2 * s - 1) + 1) * m ≤ (2 * r) * m := by
        apply Nat.mul_le_mul_right
        omega
      have hsub := Nat.sub_le_sub_right hmul rho
      unfold cleanThreshold
      omega
    obtain ⟨t, σ, htr, hσ, hxrep⟩ :=
      apery_normal_below h hxAp.1 hxC hxAp
    have ht1 : 1 ≤ t := by
      by_contra ht
      have ht0 : t = 0 := by omega
      have hσ0 : σ = 0 := by
        have hu := sumSetN_upper hσ
        rw [ht0] at hu
        simpa using hu
      have hx0 : x = 0 := by simp [ht0, hσ0] at hxrep; exact hxrep
      have hxpos := alloc_pos_of_inLevel h (j := 2 * s - 1) (by omega) hxlev
      omega
    have hxstr : x ∈ cleanStratum t m Δ :=
      mem_cleanStratum.mpr ⟨σ, hσ, hxrep.symm⟩
    have hlev_t := odd_stratum_inLevel h ht1 htr hxstr
    have hidx := inLevel_index_unique hlev_t hxlev
    have hts : t = s := by omega
    subst t
    exact hxstr
  · intro hxstr
    have hlev := odd_stratum_inLevel h hs1 hsr hxstr
    have hxC := stratum_lt_threshold h hs1 hsr hxstr
    have hxAp : S.IsApery x := by
      rcases mem_cleanStratum.mp hxstr with ⟨σ, hσ, hxeq⟩
      rw [← hxeq]
      apply isApery_stratum h hs1 (by omega) hσ
      omega
    exact (S.mem_Xlevel).2 ⟨(S.mem_apery).2 hxAp, hlev⟩

/-- **Proposition `prop:cleanstrata`, even levels.**  For `1 ≤ s ≤ r-1`,
`X_{2s}` is empty. -/
lemma alloc_Xlevel_even {r m rho s : ℕ} {Δ : Finset ℕ}
    (h : CleanAlloc r m rho Δ) (hs1 : 1 ≤ s) (hsr : s ≤ r - 1) :
    (allocNS r m rho Δ h).Xlevel (2 * s) = ∅ := by
  classical
  let S := allocNS r m rho Δ h
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hx' := (S.mem_Xlevel).1 hx
  have hxAp : S.IsApery x := (S.mem_apery).1 hx'.1
  have hxlev := hx'.2
  have hxC : x < cleanThreshold r m rho := by
    have hup := hxlev.2
    rw [alloc_mult r m rho Δ h, alloc_rho r m rho Δ h] at hup
    have hmul : (2 * s + 1) * m ≤ (2 * r) * m := by
      apply Nat.mul_le_mul_right
      have := h.1
      omega
    have hsub := Nat.sub_le_sub_right hmul rho
    unfold cleanThreshold
    omega
  obtain ⟨t, σ, htr, hσ, hxrep⟩ := apery_normal_below h hxAp.1 hxC hxAp
  have ht1 : 1 ≤ t := by
    by_contra ht
    have ht0 : t = 0 := by omega
    have hσ0 : σ = 0 := by
      have hu := sumSetN_upper hσ
      rw [ht0] at hu
      simpa using hu
    have hx0 : x = 0 := by simp [ht0, hσ0] at hxrep; exact hxrep
    have hxpos := alloc_pos_of_inLevel h (j := 2 * s) (by omega) hxlev
    omega
  have hxstr : x ∈ cleanStratum t m Δ :=
    mem_cleanStratum.mpr ⟨σ, hσ, hxrep.symm⟩
  have hlev_t := odd_stratum_inLevel h ht1 htr hxstr
  have hidx := inLevel_index_unique hlev_t hxlev
  omega

/-- **Proposition `prop:cleanstrata`, top inclusion.**  The full
`(r+1)`-stratum is contained in `X_{2r}`. -/
lemma cleanStratum_top_subset {r m rho : ℕ} {Δ : Finset ℕ}
    (h : CleanAlloc r m rho Δ) :
    cleanStratum (r + 1) m Δ ⊆ (allocNS r m rho Δ h).Xlevel (2 * r) := by
  classical
  intro x hx
  let S := allocNS r m rho Δ h
  have hlev := top_stratum_inLevel h hx
  have hxAp : S.IsApery x := by
    rcases mem_cleanStratum.mp hx with ⟨σ, hσ, rfl⟩
    apply isApery_stratum h (by omega) le_rfl hσ
    have hup := (top_stratum_bounds h hσ).2
    have hrle := rho_le_two_mul (Δ := Δ) h
    unfold cleanThreshold
    have hid : (2 * r + 1) * m = 2 * r * m + m := by ring
    rw [hid] at hup
    omega
  exact (S.mem_Xlevel).2 ⟨(S.mem_apery).2 hxAp, hlev⟩

/-- **Proposition `prop:cleanstrata`.**  A clean allocation has the displayed
multiplicity, conductor, depth and `ρ`; its odd levels are the explicit
strata, its lower even levels are empty, and its top level contains the
`(r+1)`-stratum. -/
theorem prop_cleanstrata (r m rho : ℕ) (Δ : Finset ℕ)
    (h : CleanAlloc r m rho Δ) :
    let S := allocNS r m rho Δ h
    S.mult = m ∧ S.conductor = cleanThreshold r m rho ∧
      S.q = 2 * r ∧ S.rho = rho ∧
      (∀ s : ℕ, 1 ≤ s → s ≤ r →
        S.Xlevel (2 * s - 1) = cleanStratum s m Δ) ∧
      (∀ s : ℕ, 1 ≤ s → s ≤ r - 1 → S.Xlevel (2 * s) = ∅) ∧
      cleanStratum (r + 1) m Δ ⊆ S.Xlevel (2 * r) := by
  exact ⟨alloc_mult r m rho Δ h, alloc_conductor r m rho Δ h,
    alloc_q r m rho Δ h, alloc_rho r m rho Δ h,
    (fun s hs1 hsr => alloc_Xlevel_odd h hs1 hsr),
    (fun s hs1 hsr => alloc_Xlevel_even h hs1 hsr),
    cleanStratum_top_subset h⟩


end Paper10
end NumericalSemigroup
