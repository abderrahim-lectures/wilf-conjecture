import NumericalSemigroup.Paper9Depth4
import NumericalSemigroup.MonomialQuotient
import NumericalSemigroup.GeneralQ4Reductions
import NumericalSemigroup.Paper28Section2

namespace NumericalSemigroup.Paper9

open scoped BigOperators
open NumericalSemigroup.Section5

/-- The normalized Apéry layer `A_j = {x - j*m : x ∈ X_j}`.
It is a finset of integers because the later top-layer shifts can be negative. -/
noncomputable def normalizedLayer (S : NS) (j : ℕ) : Finset ℤ :=
  (S.Xlevel j).image (fun x : ℕ => (x : ℤ) - (j : ℤ) * (S.mult : ℤ))

/-- Membership in a normalized layer is just membership in its defining image. -/
lemma mem_normalizedLayer_iff {S : NS} {j : ℕ} {t : ℤ} :
    t ∈ normalizedLayer S j ↔
      ∃ x ∈ S.Xlevel j, (x : ℤ) - (j : ℤ) * (S.mult : ℤ) = t := by
  classical
  simp [normalizedLayer]

/-- One Apéry element cannot occur in two different normalized layers.
Subtracting `m` would otherwise contradict Apéry minimality. -/
lemma not_normalizedLayer_of_level_lt {S : NS} {j l x : ℕ}
    (hx : x ∈ S.Xlevel j) (hl : l < j) :
    (x : ℤ) - (j : ℤ) * (S.mult : ℤ) ∉ normalizedLayer S l := by
  intro ht
  rcases mem_normalizedLayer_iff.mp ht with ⟨y, hy, hyEq⟩
  let k := j - l
  have hk : l + k = j := by dsimp [k]; omega
  have hkpos : 0 < k := by dsimp [k]; omega
  have hkZ : (j : ℤ) = (l : ℤ) + (k : ℤ) := by exact_mod_cast hk.symm
  have hkprod : (j : ℤ) * (S.mult : ℤ) =
      (l : ℤ) * (S.mult : ℤ) + (k : ℤ) * (S.mult : ℤ) := by
    rw [hkZ]
    ring
  have hxyZ : (x : ℤ) = (y : ℤ) + (k : ℤ) * (S.mult : ℤ) := by
    linarith
  have hxy : x = y + k * S.mult := by exact_mod_cast hxyZ
  obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hxform : x = (y + k' * S.mult) + S.mult := by
    rw [hxy, hk', Nat.succ_mul]
    omega
  have hxge : S.mult ≤ x := Section5.Xlevel_ge_mult (by omega : 1 ≤ j) hx
  have hxnot := (Section5.Xlevel_isApery hx).2.resolve_left (not_lt_of_ge hxge)
  apply hxnot
  have hsum : y + k' * S.mult ∈ S :=
    S.add_mem (Section5.Xlevel_mem_S hy) (S.mul_mult_mem k')
  simpa [hxform] using hsum

/-- Reverse normalized-layer membership. A semigroup element in level `j`
whose normalized residue has not appeared in an earlier layer is Apéry. -/
lemma exists_Xlevel_of_candidate_not_earlier {S : NS} {j : ℕ} {C : Finset ℤ} {t : ℤ}
    (hj : j ≤ S.q) (ht : t ∈ C)
    (hcand : ∀ s ∈ C, ∃ x, x ∈ S ∧ S.inLevel j x ∧
      (x : ℤ) = s + (j : ℤ) * (S.mult : ℤ))
    (hearly : ∀ l < j, t ∉ normalizedLayer S l) :
    ∃ x ∈ S.Xlevel j, (x : ℤ) - (j : ℤ) * (S.mult : ℤ) = t := by
  rcases hcand t ht with ⟨x, hxS, hxlev, hxcast⟩
  have hxap : S.IsApery x := by
    by_contra hnotap
    obtain ⟨a, k, haap, hdecomp⟩ := Paper28Section2.exists_apery_decomp hxS
    have hkpos : 0 < k := by
      by_contra hk
      have hk0 : k = 0 := by omega
      subst k
      simp only [Nat.zero_mul, Nat.add_zero] at hdecomp
      apply hnotap
      rw [hdecomp]
      exact (S.mem_apery).mp haap
    let l := Paper28Section2.levelOf S a
    have hxl : Paper28Section2.levelOf S x = j :=
      (Paper28Section2.inLevel_iff_levelOf S j x).mp hxlev
    have hjl : j = l + k := by
      calc
        j = Paper28Section2.levelOf S x := hxl.symm
        _ = Paper28Section2.levelOf S (a + k * S.mult) := congrArg _ hdecomp
        _ = l + k := by simpa [l] using Paper28Section2.levelOf_add_mul S a k
    have hlj : l < j := by omega
    have haX : a ∈ S.Xlevel l :=
      (S.mem_Xlevel).mpr ⟨haap,
        (Paper28Section2.inLevel_iff_levelOf S l a).mpr rfl⟩
    have hdecompZ : (x : ℤ) = (a : ℤ) + (k : ℤ) * (S.mult : ℤ) := by
      exact_mod_cast hdecomp
    have hjlZ : (j : ℤ) = (l : ℤ) + (k : ℤ) := by exact_mod_cast hjl
    have hjlprod : (j : ℤ) * (S.mult : ℤ) =
        (l : ℤ) * (S.mult : ℤ) + (k : ℤ) * (S.mult : ℤ) := by
      rw [hjlZ]
      ring
    have haEq : (a : ℤ) - (l : ℤ) * (S.mult : ℤ) = t := by
      linarith
    exact hearly l hlj (mem_normalizedLayer_iff.mpr ⟨a, haX, haEq⟩)
  refine ⟨x, (S.mem_Xlevel).mpr ⟨(S.mem_apery).mpr hxap, hxlev⟩, ?_⟩
  linarith

/-- Characterize a normalized layer by an explicit candidate set. Earlier
normalized layers are removed because they are precisely the non-Apéry lifts. -/
lemma mem_normalizedLayer_iff_of_cover {S : NS} {j : ℕ} {C : Finset ℤ} {t : ℤ}
    (hj : j ≤ S.q)
    (hcover : ∀ x ∈ S.Xlevel j,
      (x : ℤ) - (j : ℤ) * (S.mult : ℤ) ∈ C)
    (hcand : ∀ s ∈ C, ∃ x, x ∈ S ∧ S.inLevel j x ∧
      (x : ℤ) = s + (j : ℤ) * (S.mult : ℤ)) :
    t ∈ normalizedLayer S j ↔ t ∈ C ∧ ∀ l < j, t ∉ normalizedLayer S l := by
  constructor
  · intro hmem
    rcases mem_normalizedLayer_iff.mp hmem with ⟨x, hx, rfl⟩
    refine ⟨hcover x hx, ?_⟩
    intro l hl
    exact not_normalizedLayer_of_level_lt hx hl
  · rintro ⟨htC, hearly⟩
    exact mem_normalizedLayer_iff.mpr
      (exists_Xlevel_of_candidate_not_earlier hj htC hcand hearly)

/-- The normalized decomposable top layer `A_4 = {x - 4m : x ∈ X_4 ∩ D}`. -/
noncomputable def normalizedTopDec (S : NS) : Finset ℤ :=
  (Section5.X4D S).image (fun x : ℕ => (x : ℤ) - (4 : ℤ) * (S.mult : ℤ))

/-- Membership in the normalized decomposable top layer. -/
lemma mem_normalizedTopDec_iff {S : NS} {t : ℤ} :
    t ∈ normalizedTopDec S ↔
      ∃ x ∈ Section5.X4D S, (x : ℤ) - (4 : ℤ) * (S.mult : ℤ) = t := by
  classical
  simp [normalizedTopDec]

/-- The same candidate characterization for `X_4 ∩ D`; the candidate
hypothesis also records that every proposed lift is decomposable. -/
lemma mem_normalizedTopDec_iff_of_cover {S : NS} {C : Finset ℤ} {t : ℤ}
    (hq : S.q = 4)
    (hcover : ∀ x ∈ Section5.X4D S,
      (x : ℤ) - (4 : ℤ) * (S.mult : ℤ) ∈ C)
    (hcand : ∀ s ∈ C, ∃ x, x ∈ S ∧ S.inLevel 4 x ∧
      (x : ℤ) = s + (4 : ℤ) * (S.mult : ℤ) ∧ x ∉ S.primitives) :
    t ∈ normalizedTopDec S ↔ t ∈ C ∧ ∀ l < 4, t ∉ normalizedLayer S l := by
  constructor
  · intro hmem
    rcases mem_normalizedTopDec_iff.mp hmem with ⟨x, hx, rfl⟩
    have hx4 : x ∈ S.Xlevel 4 := (Section5.mem_X4D.mp hx).1
    refine ⟨hcover x hx, ?_⟩
    intro l hl
    exact not_normalizedLayer_of_level_lt hx4 hl
  · rintro ⟨htC, hearly⟩
    rcases hcand t htC with ⟨x, hxS, hxlev, hxcast, hxnon⟩
    have hcand' : ∀ s ∈ C, ∃ y, y ∈ S ∧ S.inLevel 4 y ∧
        (y : ℤ) = s + (4 : ℤ) * (S.mult : ℤ) := by
      intro s hs
      rcases hcand s hs with ⟨y, hyS, hylev, hycast, -⟩
      exact ⟨y, hyS, hylev, hycast⟩
    have hfull : ∀ s ∈ C, ∃ y, y ∈ S ∧ S.inLevel 4 y ∧
        (y : ℤ) = s + (4 : ℤ) * (S.mult : ℤ) := hcand'
    have hx := exists_Xlevel_of_candidate_not_earlier
      (C := C) (t := t) (by omega : 4 ≤ S.q) htC hfull hearly
    rcases hx with ⟨y, hy, hyEq⟩
    have hyx : y = x := by
      have hycast : (y : ℤ) = t + (4 : ℤ) * (S.mult : ℤ) := by
        norm_num at hyEq ⊢
        linarith
      exact_mod_cast (hycast.trans hxcast.symm)
    subst y
    exact mem_normalizedTopDec_iff.mpr ⟨x, Section5.mem_X4D.mpr ⟨hy, hxnon⟩, hyEq⟩

/-- At depth four, `p₂ = p₃ = 0` says exactly that all left primitives
are in the first level. -/
lemma Pleft_eq_firstLevelPrims_of_concentratedQ4N3 {S : NS}
    (h : ConcentratedQ4N3 S) : S.Pleft = Section5.firstLevelPrims S := by
  rcases h with ⟨hq, hp1, hp2, hp3⟩
  have hP2 : S.Plevel 2 = ∅ := Finset.card_eq_zero.mp hp2
  have hP3 : S.Plevel 3 = ∅ := Finset.card_eq_zero.mp hp3
  have hPleft : S.Pleft = S.Plevel 1 := by
    rw [GeneralQ4Reductions.Pleft_eq_union_Plevel_123 S hq, hP2, hP3]
    simp
  rw [hPleft, Section5.firstLevelPrims,
    ← GeneralQ4Reductions.Plevel_one_eq_insert_mult_Xlevel_one S]

/-- Every two-element finset of naturals has a strictly ordered pair. -/
lemma exists_ordered_pair_of_card_eq_two {T : Finset ℕ} (hT : T.card = 2) :
    ∃ a b, a < b ∧ T = {a, b} := by
  rcases Finset.card_eq_two.mp hT with ⟨a, b, hab, hset⟩
  by_cases hlt : a < b
  · exact ⟨a, b, hlt, hset⟩
  · have hba : b < a := by omega
    refine ⟨b, a, hba, hset.trans ?_⟩
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto

/-- The two non-multiplicity generators in the concentrated `(3,0,0)`
profile, written with their residues `1 ≤ u < v < m-ρ`. -/
theorem exists_generator_residues_of_concentratedQ4N3 {S : NS}
    (h : ConcentratedQ4N3 S) :
    ∃ u v : ℕ, 1 ≤ u ∧ u < v ∧ v < S.mult - S.rho ∧
      S.Xlevel 1 = {S.mult + u, S.mult + v} ∧
      S.Pleft = insert S.mult (S.Xlevel 1) := by
  have hq : S.q = 4 := h.1
  have hcard : (S.Xlevel 1).card = 2 := by
    have ha := alpha_one_eq_two_of_concentratedQ4N3 h
    unfold NS.alpha at ha
    rw [if_pos (by omega : 1 < S.q)] at ha
    exact ha
  rcases exists_ordered_pair_of_card_eq_two hcard with ⟨a, b, hab, hset⟩
  have ha : a ∈ S.Xlevel 1 := by rw [hset]; simp
  have hb : b ∈ S.Xlevel 1 := by rw [hset]; simp
  have hma : S.mult < a := by
    have hge := Section5.Xlevel_ge_mult (by norm_num : 1 ≤ 1) ha
    have hne : a ≠ S.mult := by
      intro heq
      subst a
      exact Section5.mult_not_mem_Xlevel_one S ha
    omega
  have hmb : S.mult < b := by omega
  have hbup : b < 2 * S.mult - S.rho := by
    simpa using Section5.Xlevel_lt_upper hb
  let u := a - S.mult
  let v := b - S.mult
  have haeq : a = S.mult + u := by dsimp [u]; omega
  have hbeq : b = S.mult + v := by dsimp [v]; omega
  refine ⟨u, v, by dsimp [u]; omega, by dsimp [u, v]; omega,
    by dsimp [v]; omega, ?_, ?_⟩
  · calc
      S.Xlevel 1 = {a, b} := hset
      _ = {S.mult + u, S.mult + v} := by rw [← haeq, ← hbeq]
  · exact Pleft_eq_firstLevelPrims_of_concentratedQ4N3 h

/-- Normalized level zero is `{0}`. -/
lemma normalizedLayer_zero (S : NS) : normalizedLayer S 0 = {0} := by
  classical
  simp [normalizedLayer, Paper28Section2.Xlevel_zero_eq_singleton]

/-- If `X₁ = {m+u,m+v}`, normalized level one is `{u,v}`. -/
lemma normalizedLayer_one {S : NS} {u v : ℕ}
    (hX : S.Xlevel 1 = {S.mult + u, S.mult + v}) :
    normalizedLayer S 1 = {(u : ℤ), (v : ℤ)} := by
  classical
  have hu : ((S.mult + u : ℕ) : ℤ) - (1 : ℤ) * (S.mult : ℤ) = (u : ℤ) := by
    push_cast
    ring
  have hv : ((S.mult + v : ℕ) : ℤ) - (1 : ℤ) * (S.mult : ℤ) = (v : ℤ) := by
    push_cast
    ring
  simp [normalizedLayer, hX, hu, hv]

/-- Translation by a fixed integer is injective on the natural Apéry layers. -/
lemma card_normalizedLayer {S : NS} {j : ℕ} (hj : j < S.q) :
    (normalizedLayer S j).card = S.alpha j := by
  classical
  unfold normalizedLayer NS.alpha
  rw [if_pos hj]
  apply Finset.card_image_of_injective
  intro x y hxy
  have hcast : (x : ℤ) = (y : ℤ) := by linarith
  exact_mod_cast hcast

/-- The normalized decomposable top layer has cardinality `α₄`. -/
lemma card_normalizedTopDec {S : NS} (hq : S.q = 4) :
    (normalizedTopDec S).card = S.alpha 4 := by
  classical
  have hα : S.alpha 4 = S.XqMinusP.card := by
    rw [← hq]
    exact Paper7.alpha_q_eq_XqMinusP_card S
  rw [hα]
  unfold normalizedTopDec Section5.X4D NS.XqMinusP
  rw [hq]
  apply Finset.card_image_of_injective
  intro x y hxy
  have hcast : (x : ℤ) = (y : ℤ) := by linarith
  exact_mod_cast hcast

/-- Natural-number form of the three degree-two shifts. -/
def pShiftNat (u v : ℕ) : Fin 3 → ℕ
  | 0 => 2 * u
  | 1 => u + v
  | 2 => 2 * v

/-- Natural-number form of the four degree-three shifts. -/
def qShiftNat (u v : ℕ) : Fin 4 → ℕ
  | 0 => 3 * u
  | 1 => 2 * u + v
  | 2 => u + 2 * v
  | 3 => 3 * v

/-- Natural-number form of the five degree-four shifts. -/
def rShiftNat (u v : ℕ) : Fin 5 → ℕ
  | 0 => 4 * u
  | 1 => 3 * u + v
  | 2 => 2 * u + 2 * v
  | 3 => u + 3 * v
  | 4 => 4 * v

/-- The natural and integer degree-two shifts agree under coercion. -/
lemma cast_pShiftNat (u v : ℕ) (i : Fin 3) :
    ((pShiftNat u v i : ℕ) : ℤ) = pShift (u : ℤ) (v : ℤ) i := by
  fin_cases i <;> simp [pShiftNat, pShift]

/-- The natural and integer degree-three shifts agree under coercion. -/
lemma cast_qShiftNat (u v : ℕ) (i : Fin 4) :
    ((qShiftNat u v i : ℕ) : ℤ) = qShift (u : ℤ) (v : ℤ) i := by
  fin_cases i <;> simp [qShiftNat, qShift]

/-- The natural and integer degree-four shifts agree under coercion. -/
lemma cast_rShiftNat (u v : ℕ) (i : Fin 5) :
    ((rShiftNat u v i : ℕ) : ℤ) = rShift (u : ℤ) (v : ℤ) i := by
  fin_cases i <;> simp [rShiftNat, rShift]

/-- Twofold sums of a pair have the three displayed monomial forms. -/
lemma mem_sumExact_pair_two {a b x : ℕ} :
    x ∈ Section5.sumExact {a, b} 2 ↔
      x = 2 * a ∨ x = a + b ∨ x = 2 * b := by
  constructor
  · intro hx
    rw [show 2 = 1 + 1 by rfl, Section5.mem_sumExact_succ] at hx
    rcases hx with ⟨y, hy, g, hg, rfl⟩
    rw [Section5.mem_sumExact_one] at hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy hg
    rcases hy with rfl | rfl <;> rcases hg with rfl | rfl
    · exact Or.inl (by ring)
    · exact Or.inr (Or.inl (by ring))
    · exact Or.inr (Or.inl (by ring))
    · exact Or.inr (Or.inr (by ring))
  · intro hx
    rcases hx with rfl | rfl | rfl
    · rw [show 2 = 1 + 1 by rfl, Section5.mem_sumExact_succ]
      exact ⟨a, Section5.mem_sumExact_one.mpr (by simp), a, by simp, by ring⟩
    · rw [show 2 = 1 + 1 by rfl, Section5.mem_sumExact_succ]
      exact ⟨a, Section5.mem_sumExact_one.mpr (by simp), b, by simp, by ring⟩
    · rw [show 2 = 1 + 1 by rfl, Section5.mem_sumExact_succ]
      exact ⟨b, Section5.mem_sumExact_one.mpr (by simp), b, by simp, by ring⟩

/-- Threefold sums of a pair have the four displayed monomial forms. -/
lemma mem_sumExact_pair_three {a b x : ℕ} :
    x ∈ Section5.sumExact {a, b} 3 ↔
      x = 3 * a ∨ x = 2 * a + b ∨ x = a + 2 * b ∨ x = 3 * b := by
  constructor
  · intro hx
    rw [show 3 = 2 + 1 by rfl, Section5.mem_sumExact_succ] at hx
    rcases hx with ⟨y, hy, g, hg, rfl⟩
    rw [mem_sumExact_pair_two] at hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hy with rfl | rfl | rfl <;> rcases hg with rfl | rfl
    · exact Or.inl (by ring)
    · exact Or.inr (Or.inl (by ring))
    · exact Or.inr (Or.inl (by ring))
    · exact Or.inr (Or.inr (Or.inl (by ring)))
    · exact Or.inr (Or.inr (Or.inl (by ring)))
    · exact Or.inr (Or.inr (Or.inr (by ring)))
  · intro hx
    rcases hx with rfl | rfl | rfl | rfl
    · rw [show 3 = 2 + 1 by rfl, Section5.mem_sumExact_succ]
      exact ⟨2 * a, mem_sumExact_pair_two.mpr (Or.inl rfl), a, by simp, by ring⟩
    · rw [show 3 = 2 + 1 by rfl, Section5.mem_sumExact_succ]
      exact ⟨2 * a, mem_sumExact_pair_two.mpr (Or.inl rfl), b, by simp, by ring⟩
    · rw [show 3 = 2 + 1 by rfl, Section5.mem_sumExact_succ]
      exact ⟨2 * b, mem_sumExact_pair_two.mpr (Or.inr (Or.inr rfl)), a,
        by simp, by ring⟩
    · rw [show 3 = 2 + 1 by rfl, Section5.mem_sumExact_succ]
      exact ⟨2 * b, mem_sumExact_pair_two.mpr (Or.inr (Or.inr rfl)), b,
        by simp, by ring⟩

/-- Fourfold sums of a pair have the five displayed monomial forms. -/
lemma mem_sumExact_pair_four {a b x : ℕ} :
    x ∈ Section5.sumExact {a, b} 4 ↔
      x = 4 * a ∨ x = 3 * a + b ∨ x = 2 * a + 2 * b ∨
        x = a + 3 * b ∨ x = 4 * b := by
  constructor
  · intro hx
    rw [show 4 = 3 + 1 by rfl, Section5.mem_sumExact_succ] at hx
    rcases hx with ⟨y, hy, g, hg, rfl⟩
    rw [mem_sumExact_pair_three] at hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hy with rfl | rfl | rfl | rfl <;> rcases hg with rfl | rfl
    · exact Or.inl (by ring)
    · exact Or.inr (Or.inl (by ring))
    · exact Or.inr (Or.inl (by ring))
    · exact Or.inr (Or.inr (Or.inl (by ring)))
    · exact Or.inr (Or.inr (Or.inl (by ring)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by ring))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by ring))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (by ring))))
  · intro hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · rw [show 4 = 3 + 1 by rfl, Section5.mem_sumExact_succ]
      exact ⟨3 * a, mem_sumExact_pair_three.mpr (Or.inl rfl), a, by simp, by ring⟩
    · rw [show 4 = 3 + 1 by rfl, Section5.mem_sumExact_succ]
      exact ⟨3 * a, mem_sumExact_pair_three.mpr (Or.inl rfl), b, by simp, by ring⟩
    · rw [show 4 = 3 + 1 by rfl, Section5.mem_sumExact_succ]
      exact ⟨2 * a + b, mem_sumExact_pair_three.mpr (Or.inr (Or.inl rfl)), b,
        by simp, by ring⟩
    · rw [show 4 = 3 + 1 by rfl, Section5.mem_sumExact_succ]
      exact ⟨3 * b, mem_sumExact_pair_three.mpr (Or.inr (Or.inr (Or.inr rfl))), a,
        by simp, by ring⟩
    · rw [show 4 = 3 + 1 by rfl, Section5.mem_sumExact_succ]
      exact ⟨3 * b, mem_sumExact_pair_three.mpr (Or.inr (Or.inr (Or.inr rfl))), b,
        by simp, by ring⟩

/-- Every indexed degree-two shift is the corresponding sum of two generators. -/
lemma pShift_add_two_mul_mem_sumExact {S : NS} {u v : ℕ}
    (hX : S.Xlevel 1 = {S.mult + u, S.mult + v}) (i : Fin 3) :
    2 * S.mult + pShiftNat u v i ∈ Section5.sumExact (S.Xlevel 1) 2 := by
  rw [hX, mem_sumExact_pair_two]
  fin_cases i
  · exact Or.inl (by simp [pShiftNat]; ring)
  · exact Or.inr (Or.inl (by simp [pShiftNat]; ring))
  · exact Or.inr (Or.inr (by simp [pShiftNat]; ring))

/-- Every indexed degree-three shift is the corresponding sum of three generators. -/
lemma qShift_add_three_mul_mem_sumExact {S : NS} {u v : ℕ}
    (hX : S.Xlevel 1 = {S.mult + u, S.mult + v}) (i : Fin 4) :
    3 * S.mult + qShiftNat u v i ∈ Section5.sumExact (S.Xlevel 1) 3 := by
  rw [hX, mem_sumExact_pair_three]
  fin_cases i
  · exact Or.inl (by simp [qShiftNat]; ring)
  · exact Or.inr (Or.inl (by simp [qShiftNat]; ring))
  · exact Or.inr (Or.inr (Or.inl (by simp [qShiftNat]; ring)))
  · exact Or.inr (Or.inr (Or.inr (by simp [qShiftNat]; ring)))

/-- Every indexed degree-four shift is the corresponding sum of four generators. -/
lemma rShift_add_four_mul_mem_sumExact {S : NS} {u v : ℕ}
    (hX : S.Xlevel 1 = {S.mult + u, S.mult + v}) (i : Fin 5) :
    4 * S.mult + rShiftNat u v i ∈ Section5.sumExact (S.Xlevel 1) 4 := by
  rw [hX, mem_sumExact_pair_four]
  fin_cases i
  · exact Or.inl (by simp [rShiftNat]; ring)
  · exact Or.inr (Or.inl (by simp [rShiftNat]; ring))
  · exact Or.inr (Or.inr (Or.inl (by simp [rShiftNat]; ring)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by simp [rShiftNat]; ring))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (by simp [rShiftNat]; ring))))

/-- The unfiltered degree-two candidate set in `(eq:sets)`. -/
def modelRaw2 (u v τ : ℤ) : Finset ℤ := (pBelow u v τ).image (pShift u v)

/-- The unfiltered degree-three candidate set in `(eq:sets)`. -/
def modelRaw3 (u v m τ : ℤ) : Finset ℤ :=
  (pAbove u v τ).image (fun i => pShift u v i - m) ∪
    (qBelow u v τ).image (qShift u v)

/-- The unfiltered decomposable degree-four candidate set in `(eq:sets)`. -/
def modelRaw4 (u v m τ : ℤ) : Finset ℤ :=
  (qMiddle u v m τ).image (fun i => qShift u v i - m) ∪
    (rBelow u v τ).image (rShift u v)

/-- A degree-two sum in level two satisfies `p_i < τ`. -/
lemma pShift_lt_tau_of_level_two {S : NS} {u v x : ℕ} {i : Fin 3}
    (hx : S.inLevel 2 x) (hxform : x = 2 * S.mult + pShiftNat u v i) :
    pShift (u : ℤ) (v : ℤ) i < (S.mult : ℤ) - (S.rho : ℤ) := by
  have hup := hx.2
  rw [hxform] at hup
  have hnat : pShiftNat u v i + S.rho < S.mult := by omega
  have hnatZ : ((pShiftNat u v i : ℕ) : ℤ) + (S.rho : ℤ) < (S.mult : ℤ) := by
    exact_mod_cast hnat
  rw [← cast_pShiftNat]
  linarith

/-- A degree-two sum in level three satisfies `τ ≤ p_i`. -/
lemma tau_le_pShift_of_level_three {S : NS} {u v x : ℕ} {i : Fin 3}
    (hx : S.inLevel 3 x) (hxform : x = 2 * S.mult + pShiftNat u v i) :
    (S.mult : ℤ) - (S.rho : ℤ) ≤ pShift (u : ℤ) (v : ℤ) i := by
  have hlow := hx.1
  rw [hxform] at hlow
  have hnat : S.mult ≤ pShiftNat u v i + S.rho := by omega
  have hnatZ : (S.mult : ℤ) ≤ ((pShiftNat u v i : ℕ) : ℤ) + (S.rho : ℤ) := by
    exact_mod_cast hnat
  rw [← cast_pShiftNat]
  linarith

/-- A degree-three sum in level three satisfies `q_j < τ`. -/
lemma qShift_lt_tau_of_level_three {S : NS} {u v x : ℕ} {i : Fin 4}
    (hx : S.inLevel 3 x) (hxform : x = 3 * S.mult + qShiftNat u v i) :
    qShift (u : ℤ) (v : ℤ) i < (S.mult : ℤ) - (S.rho : ℤ) := by
  have hup := hx.2
  rw [hxform] at hup
  have hnat : qShiftNat u v i + S.rho < S.mult := by omega
  have hnatZ : ((qShiftNat u v i : ℕ) : ℤ) + (S.rho : ℤ) < (S.mult : ℤ) := by
    exact_mod_cast hnat
  rw [← cast_qShiftNat]
  linarith

/-- A degree-three sum in level four satisfies the middle-window bounds. -/
lemma qShift_middle_of_level_four {S : NS} {u v x : ℕ} {i : Fin 4}
    (hx : S.inLevel 4 x) (hxform : x = 3 * S.mult + qShiftNat u v i) :
    (S.mult : ℤ) - (S.rho : ℤ) ≤ qShift (u : ℤ) (v : ℤ) i ∧
      qShift (u : ℤ) (v : ℤ) i <
        (S.mult : ℤ) + ((S.mult : ℤ) - (S.rho : ℤ)) := by
  have hlow := hx.1
  have hup := hx.2
  rw [hxform] at hlow hup
  have hnatLo : S.mult ≤ qShiftNat u v i + S.rho := by omega
  have hnatHi : qShiftNat u v i + S.rho < 2 * S.mult := by omega
  have hnatLoZ : (S.mult : ℤ) ≤ ((qShiftNat u v i : ℕ) : ℤ) + (S.rho : ℤ) := by
    exact_mod_cast hnatLo
  have hnatHiZ : ((qShiftNat u v i : ℕ) : ℤ) + (S.rho : ℤ) < 2 * (S.mult : ℤ) := by
    exact_mod_cast hnatHi
  rw [← cast_qShiftNat]
  constructor <;> linarith

/-- A degree-four sum in level four satisfies `r_k < τ`. -/
lemma rShift_lt_tau_of_level_four {S : NS} {u v x : ℕ} {i : Fin 5}
    (hx : S.inLevel 4 x) (hxform : x = 4 * S.mult + rShiftNat u v i) :
    rShift (u : ℤ) (v : ℤ) i < (S.mult : ℤ) - (S.rho : ℤ) := by
  have hup := hx.2
  rw [hxform] at hup
  have hnat : rShiftNat u v i + S.rho < S.mult := by omega
  have hnatZ : ((rShiftNat u v i : ℕ) : ℤ) + (S.rho : ℤ) < (S.mult : ℤ) := by
    exact_mod_cast hnat
  rw [← cast_rShiftNat]
  linarith

/-- A level-two degree-two sum lies in the raw degree-two candidate set. -/
lemma mem_modelRaw2_of_level_two {S : NS} {u v x : ℕ} {i : Fin 3}
    (hx : S.inLevel 2 x) (hxform : x = 2 * S.mult + pShiftNat u v i) :
    (x : ℤ) - (2 : ℤ) * (S.mult : ℤ) ∈
      modelRaw2 (u : ℤ) (v : ℤ) ((S.mult : ℤ) - (S.rho : ℤ)) := by
  unfold modelRaw2
  apply Finset.mem_image.mpr
  refine ⟨i, ?_, ?_⟩
  · apply Finset.mem_filter.mpr
    refine ⟨?_, pShift_lt_tau_of_level_two hx hxform⟩
    fin_cases i <;> simp [pIndex]
  · rw [hxform]
    push_cast
    rw [cast_pShiftNat]
    ring

/-- A level-three degree-two sum lies in the shifted part of the raw
level-three candidate set. -/
lemma mem_modelRaw3_of_level_three_two {S : NS} {u v x : ℕ} {i : Fin 3}
    (hx : S.inLevel 3 x) (hxform : x = 2 * S.mult + pShiftNat u v i) :
    (x : ℤ) - (3 : ℤ) * (S.mult : ℤ) ∈
      modelRaw3 (u : ℤ) (v : ℤ) (S.mult : ℤ) ((S.mult : ℤ) - (S.rho : ℤ)) := by
  unfold modelRaw3
  apply Finset.mem_union.mpr
  left
  apply Finset.mem_image.mpr
  refine ⟨i, ?_, ?_⟩
  · apply Finset.mem_filter.mpr
    refine ⟨?_, not_lt_of_ge (tau_le_pShift_of_level_three hx hxform)⟩
    fin_cases i <;> simp [pIndex]
  · rw [hxform]
    push_cast
    rw [cast_pShiftNat]
    ring

/-- A level-three degree-three sum lies in the unshifted part of the raw
level-three candidate set. -/
lemma mem_modelRaw3_of_level_three_three {S : NS} {u v x : ℕ} {i : Fin 4}
    (hx : S.inLevel 3 x) (hxform : x = 3 * S.mult + qShiftNat u v i) :
    (x : ℤ) - (3 : ℤ) * (S.mult : ℤ) ∈
      modelRaw3 (u : ℤ) (v : ℤ) (S.mult : ℤ) ((S.mult : ℤ) - (S.rho : ℤ)) := by
  unfold modelRaw3
  apply Finset.mem_union.mpr
  right
  apply Finset.mem_image.mpr
  refine ⟨i, ?_, ?_⟩
  · apply Finset.mem_filter.mpr
    refine ⟨?_, qShift_lt_tau_of_level_three hx hxform⟩
    fin_cases i <;> simp [qIndex]
  · rw [hxform]
    push_cast
    rw [cast_qShiftNat]
    ring

/-- A level-four degree-three sum lies in the middle part of the raw
level-four candidate set. -/
lemma mem_modelRaw4_of_level_four_three {S : NS} {u v x : ℕ} {i : Fin 4}
    (hx : S.inLevel 4 x) (hxform : x = 3 * S.mult + qShiftNat u v i) :
    (x : ℤ) - (4 : ℤ) * (S.mult : ℤ) ∈
      modelRaw4 (u : ℤ) (v : ℤ) (S.mult : ℤ) ((S.mult : ℤ) - (S.rho : ℤ)) := by
  unfold modelRaw4
  apply Finset.mem_union.mpr
  left
  apply Finset.mem_image.mpr
  refine ⟨i, ?_, ?_⟩
  · apply Finset.mem_filter.mpr
    have hmid := qShift_middle_of_level_four hx hxform
    exact ⟨by fin_cases i <;> simp [qIndex], not_lt_of_ge hmid.1, hmid.2⟩
  · rw [hxform]
    push_cast
    rw [cast_qShiftNat]
    ring

/-- A level-four degree-four sum lies in the unshifted part of the raw
level-four candidate set. -/
lemma mem_modelRaw4_of_level_four_four {S : NS} {u v x : ℕ} {i : Fin 5}
    (hx : S.inLevel 4 x) (hxform : x = 4 * S.mult + rShiftNat u v i) :
    (x : ℤ) - (4 : ℤ) * (S.mult : ℤ) ∈
      modelRaw4 (u : ℤ) (v : ℤ) (S.mult : ℤ) ((S.mult : ℤ) - (S.rho : ℤ)) := by
  unfold modelRaw4
  apply Finset.mem_union.mpr
  right
  apply Finset.mem_image.mpr
  refine ⟨i, ?_, ?_⟩
  · apply Finset.mem_filter.mpr
    refine ⟨?_, rShift_lt_tau_of_level_four hx hxform⟩
    fin_cases i <;> simp [rIndex]
  · rw [hxform]
    push_cast
    rw [cast_rShiftNat]
    ring

/-- Every raw degree-two candidate lifts to a semigroup element of level two. -/
lemma exists_level_two_of_mem_modelRaw2 {S : NS} {u v : ℕ} {t : ℤ}
    (hX : S.Xlevel 1 = {S.mult + u, S.mult + v})
    (ht : t ∈ modelRaw2 (u : ℤ) (v : ℤ) ((S.mult : ℤ) - (S.rho : ℤ))) :
    ∃ x, x ∈ S ∧ S.inLevel 2 x ∧ (x : ℤ) = t + (2 : ℤ) * (S.mult : ℤ) := by
  rcases Finset.mem_image.mp ht with ⟨i, hi, rfl⟩
  have hi := (Finset.mem_filter.mp hi).2
  have hnat : pShiftNat u v i + S.rho < S.mult := by
    have hZ : ((pShiftNat u v i : ℕ) : ℤ) + (S.rho : ℤ) < (S.mult : ℤ) := by
      rw [cast_pShiftNat]
      linarith
    exact_mod_cast hZ
  let x := 2 * S.mult + pShiftNat u v i
  have hxsum : x ∈ Section5.sumExact (S.Xlevel 1) 2 :=
    pShift_add_two_mul_mem_sumExact hX i
  refine ⟨x, Section5.sumExact_subset_of_subset
    (fun a ha => Section5.Xlevel_mem_S ha) hxsum, ?_, ?_⟩
  · unfold NS.inLevel
    dsimp [x]
    omega
  · dsimp [x]
    push_cast
    rw [cast_pShiftNat]
    ring

/-- Every raw degree-three candidate lifts to a semigroup element of level three. -/
lemma exists_level_three_of_mem_modelRaw3 {S : NS} {u v : ℕ} {t : ℤ}
    (hX : S.Xlevel 1 = {S.mult + u, S.mult + v})
    (huv : u < v) (hvt : v < S.mult - S.rho)
    (ht : t ∈ modelRaw3 (u : ℤ) (v : ℤ) (S.mult : ℤ)
      ((S.mult : ℤ) - (S.rho : ℤ))) :
    ∃ x, x ∈ S ∧ S.inLevel 3 x ∧ (x : ℤ) = t + (3 : ℤ) * (S.mult : ℤ) := by
  rcases Finset.mem_union.mp ht with ht | ht
  · rcases Finset.mem_image.mp ht with ⟨i, hi, rfl⟩
    have hi := (Finset.mem_filter.mp hi).2
    have hnatLo : S.mult ≤ pShiftNat u v i + S.rho := by
      have hZ : (S.mult : ℤ) ≤ ((pShiftNat u v i : ℕ) : ℤ) + (S.rho : ℤ) := by
        rw [cast_pShiftNat]
        have hi' : (S.mult : ℤ) - (S.rho : ℤ) ≤ pShift (u : ℤ) (v : ℤ) i :=
          le_of_not_gt hi
        linarith
      exact_mod_cast hZ
    have hp_le : pShiftNat u v i ≤ 2 * v := by
      fin_cases i <;> simp [pShiftNat] <;> omega
    have hvrho : v + S.rho < S.mult := by omega
    have hnatHi : pShiftNat u v i + S.rho < 2 * S.mult := by omega
    let x := 2 * S.mult + pShiftNat u v i
    have hxsum : x ∈ Section5.sumExact (S.Xlevel 1) 2 :=
      pShift_add_two_mul_mem_sumExact hX i
    refine ⟨x, Section5.sumExact_subset_of_subset
      (fun a ha => Section5.Xlevel_mem_S ha) hxsum, ?_, ?_⟩
    · unfold NS.inLevel
      dsimp [x]
      omega
    · dsimp [x]
      push_cast
      rw [cast_pShiftNat]
      ring
  · rcases Finset.mem_image.mp ht with ⟨i, hi, rfl⟩
    have hi := (Finset.mem_filter.mp hi).2
    have hnat : qShiftNat u v i + S.rho < S.mult := by
      have hZ : ((qShiftNat u v i : ℕ) : ℤ) + (S.rho : ℤ) < (S.mult : ℤ) := by
        rw [cast_qShiftNat]
        linarith
      exact_mod_cast hZ
    let x := 3 * S.mult + qShiftNat u v i
    have hxsum : x ∈ Section5.sumExact (S.Xlevel 1) 3 :=
      qShift_add_three_mul_mem_sumExact hX i
    refine ⟨x, Section5.sumExact_subset_of_subset
      (fun a ha => Section5.Xlevel_mem_S ha) hxsum, ?_, ?_⟩
    · unfold NS.inLevel
      dsimp [x]
      omega
    · dsimp [x]
      push_cast
      rw [cast_qShiftNat]
      ring

/-- Every raw degree-four candidate lifts to a decomposable semigroup element
of level four. -/
lemma exists_level_four_of_mem_modelRaw4 {S : NS} {u v : ℕ} {t : ℤ}
    (hX : S.Xlevel 1 = {S.mult + u, S.mult + v})
    (ht : t ∈ modelRaw4 (u : ℤ) (v : ℤ) (S.mult : ℤ)
      ((S.mult : ℤ) - (S.rho : ℤ))) :
    ∃ x, x ∈ S ∧ S.inLevel 4 x ∧ (x : ℤ) = t + (4 : ℤ) * (S.mult : ℤ) ∧
      x ∉ S.primitives := by
  have hpos : ∀ a ∈ S.Xlevel 1, 0 < a := fun a ha =>
    Section5.Xlevel_pos (by norm_num : 1 ≤ 1) ha
  have hXS : ∀ a ∈ S.Xlevel 1, a ∈ S := fun a ha => Section5.Xlevel_mem_S ha
  rcases Finset.mem_union.mp ht with ht | ht
  · rcases Finset.mem_image.mp ht with ⟨i, hi, rfl⟩
    have hi := Finset.mem_filter.mp hi
    have hloZ := le_of_not_gt hi.2.1
    have hhiZ := hi.2.2
    have hnatLo : S.mult ≤ qShiftNat u v i + S.rho := by
      have hZ : (S.mult : ℤ) ≤ ((qShiftNat u v i : ℕ) : ℤ) + (S.rho : ℤ) := by
        rw [cast_qShiftNat]
        linarith
      exact_mod_cast hZ
    have hnatHi : qShiftNat u v i + S.rho < 2 * S.mult := by
      have hZ : ((qShiftNat u v i : ℕ) : ℤ) + (S.rho : ℤ) < 2 * (S.mult : ℤ) := by
        rw [cast_qShiftNat]
        linarith
      exact_mod_cast hZ
    let x := 3 * S.mult + qShiftNat u v i
    have hxsum : x ∈ Section5.sumExact (S.Xlevel 1) 3 :=
      qShift_add_three_mul_mem_sumExact hX i
    have hxnon : x ∉ S.primitives := by
      intro hprim
      exact Section5.sumExact_not_primitive hpos hXS (by norm_num : 2 ≤ 3) hxsum
        ((S.mem_primitives).mp hprim)
    refine ⟨x, Section5.sumExact_subset_of_subset hXS hxsum, ?_, ?_, hxnon⟩
    · unfold NS.inLevel
      dsimp [x]
      omega
    · dsimp [x]
      push_cast
      rw [cast_qShiftNat]
      ring
  · rcases Finset.mem_image.mp ht with ⟨i, hi, rfl⟩
    have hi := (Finset.mem_filter.mp hi).2
    have hnat : rShiftNat u v i + S.rho < S.mult := by
      have hZ : ((rShiftNat u v i : ℕ) : ℤ) + (S.rho : ℤ) < (S.mult : ℤ) := by
        rw [cast_rShiftNat]
        linarith
      exact_mod_cast hZ
    let x := 4 * S.mult + rShiftNat u v i
    have hxsum : x ∈ Section5.sumExact (S.Xlevel 1) 4 :=
      rShift_add_four_mul_mem_sumExact hX i
    have hxnon : x ∉ S.primitives := by
      intro hprim
      exact Section5.sumExact_not_primitive hpos hXS (by norm_num : 2 ≤ 4) hxsum
        ((S.mem_primitives).mp hprim)
    refine ⟨x, Section5.sumExact_subset_of_subset hXS hxsum, ?_, ?_, hxnon⟩
    · unfold NS.inLevel
      dsimp [x]
      omega
    · dsimp [x]
      push_cast
      rw [cast_rShiftNat]
      ring

/-- Zero is not a degree-two shift when `0 < u < v`. -/
lemma zero_not_mem_modelRaw2 {S : NS} {u v : ℕ}
    (hu : 1 ≤ u) (huv : u < v) :
    (0 : ℤ) ∉ modelRaw2 (u : ℤ) (v : ℤ)
      ((S.mult : ℤ) - (S.rho : ℤ)) := by
  intro hzero
  rcases Finset.mem_image.mp hzero with ⟨i, hi, hiEq⟩
  have huZ : 0 < (u : ℤ) := by exact_mod_cast (show 0 < u by omega)
  have hvZ : 0 < (v : ℤ) := by exact_mod_cast (show 0 < v by omega)
  have hpos : 0 < pShift (u : ℤ) (v : ℤ) i := by
    fin_cases i <;> simp [pShift] <;> linarith
  linarith

/-- The normalized second Apéry layer is exactly the paper's `A₂`. -/
lemma normalizedLayer_two_eq_modelA2 {S : NS} {u v : ℕ}
    (h : ConcentratedQ4N3 S) (hX : S.Xlevel 1 = {S.mult + u, S.mult + v})
    (hu : 1 ≤ u) (huv : u < v) :
    normalizedLayer S 2 = modelA2 (u : ℤ) (v : ℤ)
      ((S.mult : ℤ) - (S.rho : ℤ)) := by
  have hq : S.q = 4 := h.1
  have hconc := Pleft_eq_firstLevelPrims_of_concentratedQ4N3 h
  have hcover : ∀ x ∈ S.Xlevel 2,
      (x : ℤ) - (2 : ℤ) * (S.mult : ℤ) ∈
        modelRaw2 (u : ℤ) (v : ℤ) ((S.mult : ℤ) - (S.rho : ℤ)) := by
    intro x hx
    have hxlev := ((S.mem_Xlevel).mp hx).2
    have hxsum := (Section5.Xlevel_inclusion hq hconc).1 x hx
    rw [hX, mem_sumExact_pair_two] at hxsum
    rcases hxsum with hxform | hxform | hxform
    · exact mem_modelRaw2_of_level_two (i := 0) hxlev (by
        rw [hxform]
        simp [pShiftNat]
        ring)
    · exact mem_modelRaw2_of_level_two (i := 1) hxlev (by
        rw [hxform]
        simp [pShiftNat]
        ring)
    · exact mem_modelRaw2_of_level_two (i := 2) hxlev (by
        rw [hxform]
        simp [pShiftNat]
        ring)
  have hcand : ∀ t ∈ modelRaw2 (u : ℤ) (v : ℤ)
      ((S.mult : ℤ) - (S.rho : ℤ)),
      ∃ x, x ∈ S ∧ S.inLevel 2 x ∧ (x : ℤ) = t + (2 : ℤ) * (S.mult : ℤ) := by
    intro t ht
    exact exists_level_two_of_mem_modelRaw2 hX ht
  have h0 := normalizedLayer_zero S
  have h1 := normalizedLayer_one hX
  ext t
  rw [mem_normalizedLayer_iff_of_cover (S := S) (j := 2)
    (C := modelRaw2 (u : ℤ) (v : ℤ) ((S.mult : ℤ) - (S.rho : ℤ)))
    (t := t) (by omega) hcover hcand]
  rw [modelA2, Finset.mem_sdiff]
  constructor
  · rintro ⟨htC, hearly⟩
    refine ⟨htC, ?_⟩
    intro htuv
    exact hearly 1 (by omega) (by rwa [h1])
  · rintro ⟨htC, htuv⟩
    refine ⟨htC, ?_⟩
    intro l hl htL
    have hl' : l = 0 ∨ l = 1 := by omega
    rcases hl' with rfl | rfl
    · rw [h0] at htL
      have ht0 : t = 0 := by simpa using htL
      subst t
      exact zero_not_mem_modelRaw2 hu huv htC
    · rw [h1] at htL
      exact htuv htL

/-- The normalized third Apéry layer is exactly the paper's `A₃`. -/
lemma normalizedLayer_three_eq_modelA3 {S : NS} {u v : ℕ}
    (h : ConcentratedQ4N3 S) (hX : S.Xlevel 1 = {S.mult + u, S.mult + v})
    (hu : 1 ≤ u) (huv : u < v) (hvt : v < S.mult - S.rho) :
    normalizedLayer S 3 = modelA3 (u : ℤ) (v : ℤ) (S.mult : ℤ)
      ((S.mult : ℤ) - (S.rho : ℤ)) := by
  have hq : S.q = 4 := h.1
  have hconc := Pleft_eq_firstLevelPrims_of_concentratedQ4N3 h
  have hcover : ∀ x ∈ S.Xlevel 3,
      (x : ℤ) - (3 : ℤ) * (S.mult : ℤ) ∈
        modelRaw3 (u : ℤ) (v : ℤ) (S.mult : ℤ) ((S.mult : ℤ) - (S.rho : ℤ)) := by
    intro x hx
    have hxlev := ((S.mem_Xlevel).mp hx).2
    have hxsum := (Section5.Xlevel_inclusion hq hconc).2.1 x hx
    rcases hxsum with hxsum | hxsum
    · rw [hX, mem_sumExact_pair_two] at hxsum
      rcases hxsum with hxform | hxform | hxform
      · exact mem_modelRaw3_of_level_three_two (i := 0) hxlev (by
          rw [hxform]
          simp [pShiftNat]
          ring)
      · exact mem_modelRaw3_of_level_three_two (i := 1) hxlev (by
          rw [hxform]
          simp [pShiftNat]
          ring)
      · exact mem_modelRaw3_of_level_three_two (i := 2) hxlev (by
          rw [hxform]
          simp [pShiftNat]
          ring)
    · rw [hX, mem_sumExact_pair_three] at hxsum
      rcases hxsum with hxform | hxform | hxform | hxform
      · exact mem_modelRaw3_of_level_three_three (i := 0) hxlev (by
          rw [hxform]
          simp [qShiftNat]
          ring)
      · exact mem_modelRaw3_of_level_three_three (i := 1) hxlev (by
          rw [hxform]
          simp [qShiftNat]
          ring)
      · exact mem_modelRaw3_of_level_three_three (i := 2) hxlev (by
          rw [hxform]
          simp [qShiftNat]
          ring)
      · exact mem_modelRaw3_of_level_three_three (i := 3) hxlev (by
          rw [hxform]
          simp [qShiftNat]
          ring)
  have hcand : ∀ t ∈ modelRaw3 (u : ℤ) (v : ℤ) (S.mult : ℤ)
      ((S.mult : ℤ) - (S.rho : ℤ)),
      ∃ x, x ∈ S ∧ S.inLevel 3 x ∧ (x : ℤ) = t + (3 : ℤ) * (S.mult : ℤ) := by
    intro t ht
    exact exists_level_three_of_mem_modelRaw3 hX huv hvt ht
  have h0 := normalizedLayer_zero S
  have h1 := normalizedLayer_one hX
  have h2 := normalizedLayer_two_eq_modelA2 h hX hu huv
  ext t
  rw [mem_normalizedLayer_iff_of_cover (S := S) (j := 3)
    (C := modelRaw3 (u : ℤ) (v : ℤ) (S.mult : ℤ) ((S.mult : ℤ) - (S.rho : ℤ)))
    (t := t) (by omega) hcover hcand]
  rw [modelA3, Finset.mem_sdiff]
  constructor
  · rintro ⟨htC, hearly⟩
    refine ⟨htC, ?_⟩
    intro htprev
    rcases Finset.mem_union.mp htprev with ht01 | ht2
    · have ht01' : t = 0 ∨ t = (u : ℤ) ∨ t = (v : ℤ) := by
        simpa [lower01] using ht01
      rcases ht01' with rfl | rfl | rfl
      · exact hearly 0 (by omega) (by rw [h0]; simp)
      · exact hearly 1 (by omega) (by rw [h1]; simp)
      · exact hearly 1 (by omega) (by rw [h1]; simp)
    · exact hearly 2 (by omega) (by rwa [h2])
  · rintro ⟨htC, htprev⟩
    refine ⟨htC, ?_⟩
    intro l hl htL
    have hl' : l = 0 ∨ l = 1 ∨ l = 2 := by omega
    rcases hl' with rfl | rfl | rfl
    · apply htprev
      apply Finset.mem_union.mpr
      left
      rw [h0] at htL
      have ht0 : t = 0 := by simpa using htL
      subst t
      simp [lower01]
    · apply htprev
      apply Finset.mem_union.mpr
      left
      rw [h1] at htL
      have htL' : t = (u : ℤ) ∨ t = (v : ℤ) := by simpa using htL
      simp only [lower01, Finset.mem_insert, Finset.mem_singleton]
      exact Or.inr htL' 
    · apply htprev
      apply Finset.mem_union.mpr
      right
      rwa [h2] at htL

/-- The normalized decomposable top layer is exactly the paper's `A₄`. -/
lemma normalizedTopDec_eq_modelA4 {S : NS} {u v : ℕ}
    (h : ConcentratedQ4N3 S) (hX : S.Xlevel 1 = {S.mult + u, S.mult + v})
    (hu : 1 ≤ u) (huv : u < v) (hvt : v < S.mult - S.rho) :
    normalizedTopDec S = modelA4 (u : ℤ) (v : ℤ) (S.mult : ℤ)
      ((S.mult : ℤ) - (S.rho : ℤ)) := by
  have hq : S.q = 4 := h.1
  have hconc := Pleft_eq_firstLevelPrims_of_concentratedQ4N3 h
  have hcover : ∀ x ∈ Section5.X4D S,
      (x : ℤ) - (4 : ℤ) * (S.mult : ℤ) ∈
        modelRaw4 (u : ℤ) (v : ℤ) (S.mult : ℤ) ((S.mult : ℤ) - (S.rho : ℤ)) := by
    intro x hxD
    have hx := (Section5.mem_X4D.mp hxD).1
    have hxnon := (Section5.mem_X4D.mp hxD).2
    have hxlev := ((S.mem_Xlevel).mp hx).2
    have hxsum := (Section5.Xlevel_inclusion hq hconc).2.2 x hx hxnon
    rcases hxsum with hxsum | hxsum
    · rw [hX, mem_sumExact_pair_three] at hxsum
      rcases hxsum with hxform | hxform | hxform | hxform
      · exact mem_modelRaw4_of_level_four_three (i := 0) hxlev (by
          rw [hxform]
          simp [qShiftNat]
          ring)
      · exact mem_modelRaw4_of_level_four_three (i := 1) hxlev (by
          rw [hxform]
          simp [qShiftNat]
          ring)
      · exact mem_modelRaw4_of_level_four_three (i := 2) hxlev (by
          rw [hxform]
          simp [qShiftNat]
          ring)
      · exact mem_modelRaw4_of_level_four_three (i := 3) hxlev (by
          rw [hxform]
          simp [qShiftNat]
          ring)
    · rw [hX, mem_sumExact_pair_four] at hxsum
      rcases hxsum with hxform | hxform | hxform | hxform | hxform
      · exact mem_modelRaw4_of_level_four_four (i := 0) hxlev (by
          rw [hxform]
          simp [rShiftNat]
          ring)
      · exact mem_modelRaw4_of_level_four_four (i := 1) hxlev (by
          rw [hxform]
          simp [rShiftNat]
          ring)
      · exact mem_modelRaw4_of_level_four_four (i := 2) hxlev (by
          rw [hxform]
          simp [rShiftNat]
          ring)
      · exact mem_modelRaw4_of_level_four_four (i := 3) hxlev (by
          rw [hxform]
          simp [rShiftNat]
          ring)
      · exact mem_modelRaw4_of_level_four_four (i := 4) hxlev (by
          rw [hxform]
          simp [rShiftNat]
          ring)
  have hcand : ∀ t ∈ modelRaw4 (u : ℤ) (v : ℤ) (S.mult : ℤ)
      ((S.mult : ℤ) - (S.rho : ℤ)),
      ∃ x, x ∈ S ∧ S.inLevel 4 x ∧ (x : ℤ) = t + (4 : ℤ) * (S.mult : ℤ) ∧
        x ∉ S.primitives := by
    intro t ht
    exact exists_level_four_of_mem_modelRaw4 hX ht
  have h0 := normalizedLayer_zero S
  have h1 := normalizedLayer_one hX
  have h2 := normalizedLayer_two_eq_modelA2 h hX hu huv
  have h3 := normalizedLayer_three_eq_modelA3 h hX hu huv hvt
  ext t
  rw [mem_normalizedTopDec_iff_of_cover (S := S)
    (C := modelRaw4 (u : ℤ) (v : ℤ) (S.mult : ℤ) ((S.mult : ℤ) - (S.rho : ℤ)))
    (t := t) hq hcover hcand]
  rw [modelA4, Finset.mem_sdiff]
  constructor
  · rintro ⟨htC, hearly⟩
    refine ⟨htC, ?_⟩
    intro htprev
    rcases Finset.mem_union.mp htprev with ht012 | ht3
    · rcases Finset.mem_union.mp ht012 with ht01 | ht2
      · have ht01' : t = 0 ∨ t = (u : ℤ) ∨ t = (v : ℤ) := by
          simpa [lower01] using ht01
        rcases ht01' with rfl | rfl | rfl
        · exact hearly 0 (by omega) (by rw [h0]; simp)
        · exact hearly 1 (by omega) (by rw [h1]; simp)
        · exact hearly 1 (by omega) (by rw [h1]; simp)
      · exact hearly 2 (by omega) (by rwa [h2])
    · exact hearly 3 (by omega) (by rwa [h3])
  · rintro ⟨htC, htprev⟩
    refine ⟨htC, ?_⟩
    intro l hl htL
    have hl' : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
    rcases hl' with rfl | rfl | rfl | rfl
    · apply htprev
      apply Finset.mem_union.mpr
      left
      apply Finset.mem_union.mpr
      left
      rw [h0] at htL
      have ht0 : t = 0 := by simpa using htL
      subst t
      simp [lower01]
    · apply htprev
      apply Finset.mem_union.mpr
      left
      apply Finset.mem_union.mpr
      left
      rw [h1] at htL
      have htL' : t = (u : ℤ) ∨ t = (v : ℤ) := by simpa using htL
      simp only [lower01, Finset.mem_insert, Finset.mem_singleton]
      exact Or.inr htL'
    · apply htprev
      apply Finset.mem_union.mpr
      left
      apply Finset.mem_union.mpr
      right
      rwa [h2] at htL
    · apply htprev
      apply Finset.mem_union.mpr
      right
      rwa [h3] at htL

/-- The explicit `(eq:sets)` identifications close `ConcentratedModelBridge`. -/
theorem concentratedModelBridge_of_concentratedQ4N3 {S : NS} {u v : ℕ}
    (h : ConcentratedQ4N3 S) (hX : S.Xlevel 1 = {S.mult + u, S.mult + v})
    (hu : 1 ≤ u) (huv : u < v) (hvt : v < S.mult - S.rho) :
    ConcentratedModelBridge S u v := by
  have hq : S.q = 4 := h.1
  have h2 := normalizedLayer_two_eq_modelA2 h hX hu huv
  have h3 := normalizedLayer_three_eq_modelA3 h hX hu huv hvt
  have h4 := normalizedTopDec_eq_modelA4 h hX hu huv hvt
  unfold ConcentratedModelBridge
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · exact (card_normalizedLayer (S := S) (j := 2) (by omega)).symm.trans
      (congrArg Finset.card h2)
  · exact (card_normalizedLayer (S := S) (j := 3) (by omega)).symm.trans
      (congrArg Finset.card h3)
  · exact (card_normalizedTopDec hq).symm.trans (congrArg Finset.card h4)

/-- The concentrated profile itself supplies generator residues and the model
bridge; no separate model hypothesis is needed. -/
theorem exists_concentratedModelBridge {S : NS} (h : ConcentratedQ4N3 S) :
    ∃ u v : ℕ, 1 ≤ u ∧ u < v ∧ v < S.mult - S.rho ∧
      S.Xlevel 1 = {S.mult + u, S.mult + v} ∧ ConcentratedModelBridge S u v := by
  rcases exists_generator_residues_of_concentratedQ4N3 h with
    ⟨u, v, hu, huv, hvt, hX, hPleft⟩
  exact ⟨u, v, hu, huv, hvt, hX,
    concentratedModelBridge_of_concentratedQ4N3 h hX hu huv hvt⟩

/-- The level formula `(eq:levelsum)` for a sum of `r` generators. -/
lemma levelOf_generator_shift (S : NS) (r T : ℕ) :
    Paper28Section2.levelOf S (r * S.mult + T) =
      r + (T + S.rho) / S.mult := by
  simpa [Paper28Section2.levelOf, Nat.add_comm] using
    Paper28Section2.levelOf_add_mul S T r

/-- Positive concentrated Apéry elements are sums of the two non-multiplicity
generators. (`X₀ = {0}` is the empty-sum layer and is handled separately.) -/
theorem concentrated_generator_decomposition {S : NS} {u v : ℕ}
    (h : ConcentratedQ4N3 S) (hX : S.Xlevel 1 = {S.mult + u, S.mult + v}) :
    (∀ x ∈ S.Xlevel 1, x ∈ Section5.sumExact {S.mult + u, S.mult + v} 1) ∧
    (∀ x ∈ S.Xlevel 2, x ∈ Section5.sumExact {S.mult + u, S.mult + v} 2) ∧
    (∀ x ∈ S.Xlevel 3,
      x ∈ Section5.sumExact {S.mult + u, S.mult + v} 2 ∨
        x ∈ Section5.sumExact {S.mult + u, S.mult + v} 3) ∧
    (∀ x ∈ Section5.X4D S,
      x ∈ Section5.sumExact {S.mult + u, S.mult + v} 3 ∨
        x ∈ Section5.sumExact {S.mult + u, S.mult + v} 4) := by
  have hconc := Pleft_eq_firstLevelPrims_of_concentratedQ4N3 h
  have hinc := Section5.Xlevel_inclusion h.1 hconc
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [Section5.mem_sumExact_one, ← hX]
    exact hx
  · intro x hx
    have hx' := hinc.1 x hx
    rwa [hX] at hx'
  · intro x hx
    have hx' := hinc.2.1 x hx
    rwa [hX] at hx'
  · intro x hxD
    have hx' := hinc.2.2 x (Section5.mem_X4D.mp hxD).1 (Section5.mem_X4D.mp hxD).2
    rwa [hX] at hx'

/-- Unconditional Theorem B for the concentrated `(3,0,0)` profile. -/
theorem thm_B {S : NS} (hprofile : ConcentratedQ4N3 S) :
    S.W0 = (S.rho : ℤ) + 18 + 2 * (S.alpha 2 : ℤ) -
        (S.alpha 3 : ℤ) - 4 * (S.alpha 4 : ℤ) ∧
      4 * S.alpha 4 + S.alpha 3 ≤ 19 + 2 * S.alpha 2 ∧
      (4 * S.alpha 4 + S.alpha 3 = 19 + 2 * S.alpha 2 ↔
        (S.alpha 2 = 0 ∧ S.alpha 3 = 3 ∧ S.alpha 4 = 4)) := by
  rcases exists_concentratedModelBridge hprofile with ⟨u, v, hu, huv, hvt, hX, hbridge⟩
  exact thm_B_of_bridge hprofile hbridge hu huv

/-- Unconditional Corollary `cor:Bshape`. -/
theorem cor_Bshape {S : NS} (hprofile : ConcentratedQ4N3 S) : -1 ≤ S.W0 := by
  rcases exists_concentratedModelBridge hprofile with ⟨u, v, hu, huv, hvt, hX, hbridge⟩
  exact cor_Bshape_of_bridge hprofile hbridge hu huv

/-- Unconditional full Corollary `cor:Bnear`, including the multiplicity and
Wilf-number lower bounds in the near-miss case. -/
theorem cor_Bnear {S : NS} (hprofile : ConcentratedQ4N3 S) :
    ((S.W0 < 0) ↔ (S.rho = 0 ∧ S.alpha 2 = 0 ∧ S.alpha 3 = 3 ∧ S.alpha 4 = 4)) ∧
    (S.W0 < 0 → S.L.card = 13 ∧ S.dq = 10 ∧ S.W0 = -1 ∧
      S.p S.q = S.mult - 10 ∧ 14 ≤ S.mult ∧
      S.W = 9 * (S.mult : ℤ) - 91 ∧ 35 ≤ S.W) := by
  rcases exists_concentratedModelBridge hprofile with ⟨u, v, hu, huv, hvt, hX, hbridge⟩
  exact cor_Bnear_of_bridge hprofile hbridge hu huv hvt

#print axioms concentratedModelBridge_of_concentratedQ4N3
#print axioms exists_concentratedModelBridge
#print axioms thm_B
#print axioms cor_Bshape
#print axioms cor_Bnear

end NumericalSemigroup.Paper9
