import NumericalSemigroup.Paper15LPFamilyFeasible
import NumericalSemigroup.Paper15Obstruction
/-!
# Paper 15: non-realisability of the saturated level-one family

The pair saturation is `lem_level3`.  This file develops its level-four
consequence and the finite offset obstruction used by `thm:nonreal`.
-/

open scoped BigOperators
open Finset
namespace NumericalSemigroup
namespace Paper15
noncomputable section

/-- A realization of the signature in `thm:nonreal`. -/
def RealizesNonrealFamily (S : NS) (q A : ℕ) : Prop :=
  IsLevelOneConcentrated S ∧ S.q = q ∧ S.rho = 0 ∧ S.p q = 0 ∧
    S.alpha 1 = A ∧ S.alpha 2 = 0 ∧
    ∀ j, 3 ≤ j → j ≤ q → S.alpha j = Nat.choose (A + j - 2) (j - 1)

lemma realizesNonreal_p_zero {S : NS} {q A : ℕ}
    (h : RealizesNonrealFamily S q A) (hq : 4 ≤ S.q) {j : ℕ}
    (hj2 : 2 ≤ j) (hjq : j ≤ S.q - 1) : S.p j = 0 :=
  levelOne_p_zero S hq h.1 hj2 hjq

lemma realizesNonreal_offsets {S : NS} {q A : ℕ}
    (h : RealizesNonrealFamily S q A) (hq : 4 ≤ S.q) :
    ∃ Δ, LevelOneOffsets S Δ ∧ Δ.card = A := by
  rcases h.1 with ⟨Δ, hΔ⟩
  refine ⟨Δ, hΔ, ?_⟩
  have hα := levelOne_alpha_one S hq h.1
  have hcard : S.Pleft.card = Δ.card + 1 := by
    rw [hΔ.2.2, Finset.card_insert_of_notMem]
    · exact congrArg (fun n : ℕ => n + 1)
        (Finset.card_image_of_injective Δ (fun a b hab => by omega))
    · intro hm
      rcases Finset.mem_image.mp hm with ⟨d, hd, heq⟩
      have hdpos := (hΔ.2.1 d hd).1
      omega
  unfold nLeft at hα
  rw [hcard, h.2.2.2.2.1] at hα
  omega

lemma realizesNonreal_m_four {S : NS} {A : ℕ}
    (h : RealizesNonrealFamily S 4 A) :
    S.mult = 1 + A + Nat.choose (A + 1) 2 + Nat.choose (A + 2) 3 := by
  have hq4 : S.q = 4 := h.2.1
  have hq : 4 ≤ S.q := by omega
  have hLm := levelOne_L_m_identities S hq h.1
  have hn : nLeft S = A + 1 := by
    have ha := levelOne_alpha_one S hq h.1
    rw [h.2.2.2.2.1] at ha
    have hnpos : 1 ≤ nLeft S := by
      apply Finset.card_pos.mpr
      exact ⟨S.mult, mult_mem_Pleft_of_q_ge_four S hq⟩
    omega
  have hB : Bsum S = Nat.choose (A + 1) 2 := by
    unfold Bsum
    norm_num [h.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2,
      Finset.sum_Icc_succ_top]
  have hαq : S.alpha S.q = Nat.choose (A + 2) 3 := by
    rw [hq4, h.2.2.2.2.2.2 4 (by omega) (by omega)]
    norm_num
  have hpq : S.p S.q = 0 := by rw [hq4]; exact h.2.2.2.1
  rw [hLm.2, hn, hB, hαq, hpq]
  ring

/-- An unordered triple with repetition. -/
def offsetTriple (a b c : ℕ) : Sym ℕ 3 := a ::ₛ b ::ₛ c ::ₛ Sym.nil

lemma symSum_offsetTriple (a b c : ℕ) :
    Depth5Bands.symSum (offsetTriple a b c) = a + b + c := by
  simp [offsetTriple, Depth5Bands.symSum, Sym.coe_cons, Nat.add_assoc]

lemma offsetTriple_mem_sym {Δ : Finset ℕ} {a b c : ℕ}
    (ha : a ∈ Δ) (hb : b ∈ Δ) (hc : c ∈ Δ) : offsetTriple a b c ∈ Δ.sym 3 := by
  rw [Finset.mem_sym_iff]
  intro d hd
  simp [offsetTriple] at hd
  rcases hd with rfl | rfl | rfl
  · exact ha
  · exact hb
  · exact hc

/-- Level-four value of a triple multiset. -/
def tripleValue (S : NS) {r : ℕ} (M : Sym ℕ r) : ℕ :=
  3 * S.mult + Depth5Bands.symSum M

lemma nonreal_pair_min {S : NS} {Δ : Finset ℕ}
    (hΔ : LevelOneOffsets S Δ) (hq : 4 ≤ S.q) (hρ : S.rho = 0)
    (hα2 : S.alpha 2 = 0) (hα3 : S.alpha 3 = (Δ.card + 1).choose 2) :
    ∀ a ∈ Δ, 2 * a ≥ S.mult := by
  have hs := (lem_level3 hΔ hq hα2).2 hα3
  intro a ha
  have h := hs.2.1 (offsetPair a a) (offsetPair_mem_sym ha ha)
  rw [symSum_offsetPair, hρ] at h
  simpa [two_mul] using h.1

lemma level4_triple_rep_nonreal {S : NS} {Δ : Finset ℕ}
    (hΔ : LevelOneOffsets S Δ) (hq : 4 ≤ S.q) (hρ : S.rho = 0)
    (hα2 : S.alpha 2 = 0) (hα3 : S.alpha 3 = (Δ.card + 1).choose 2)
    (hp4 : S.p 4 = 0) {x : ℕ} (hx : x ∈ S.Xlevel 4) :
    ∃ M ∈ Δ.sym 3,
      S.mult ≤ Depth5Bands.symSum M ∧ Depth5Bands.symSum M < 2 * S.mult ∧
      x = tripleValue S M := by
  have hmin := nonreal_pair_min hΔ hq hρ hα2 hα3
  have hconc := levelOnePleft_eq_firstLevelPrims hΔ hq
  have hx' := (S.mem_Xlevel).1 hx
  have hxS := (S.mem_apery).1 hx'.1 |>.1
  have hxpos : 0 < x := by
    have hlo := hx'.2.1
    have hm := S.mult_pos
    have hrho := S.rho_lt_mult
    omega
  have hxnon : x ∉ S.primitives := by
    intro hp
    have hxP : x ∈ S.Plevel 4 := (S.mem_Plevel).2 ⟨hxS, hx'.2, hp⟩
    have he : S.Plevel 4 = ∅ := Finset.card_eq_zero.mp hp4
    rw [he] at hxP
    simpa using hxP
  obtain ⟨r, hr2, hr4, hxr⟩ := Depth5Bands.exists_exact_X1 hconc (by omega) hx hxnon
  have hrcases : r = 2 ∨ r = 3 ∨ r = 4 := by omega
  have hlev := hx'.2
  dsimp [NS.inLevel] at hlev
  rw [hρ] at hlev
  simp only [Nat.sub_zero] at hlev
  rcases hrcases with rfl | rfl | rfl
  · exfalso
    rw [show 2 = 1 + 1 by norm_num, Section5.mem_sumExact_succ] at hxr
    rcases hxr with ⟨y, hy, a, ha, hxy⟩
    have hyX := Section5.mem_sumExact_one.mp hy
    obtain ⟨d, hd, rfl⟩ := offset_of_mem_Xlevel_one hΔ hq hyX
    obtain ⟨e, he, rfl⟩ := offset_of_mem_Xlevel_one hΔ hq ha
    have hdt := (hΔ.2.1 d hd).2
    have het := (hΔ.2.1 e he).2
    rw [hρ] at hdt het
    subst x
    omega
  · rw [show 3 = 2 + 1 by norm_num, Section5.mem_sumExact_succ] at hxr
    rcases hxr with ⟨y, hy, a, ha, hxy⟩
    rw [show 2 = 1 + 1 by norm_num, Section5.mem_sumExact_succ] at hy
    rcases hy with ⟨z, hz, b, hb, hyz⟩
    have hzX := Section5.mem_sumExact_one.mp hz
    obtain ⟨d, hd, rfl⟩ := offset_of_mem_Xlevel_one hΔ hq hzX
    obtain ⟨e, he, rfl⟩ := offset_of_mem_Xlevel_one hΔ hq hb
    obtain ⟨f, hf, rfl⟩ := offset_of_mem_Xlevel_one hΔ hq ha
    subst x
    subst y
    refine ⟨offsetTriple d e f, offsetTriple_mem_sym hd he hf, ?_, ?_, ?_⟩
    · rw [symSum_offsetTriple]
      omega
    · rw [symSum_offsetTriple]
      omega
    · unfold tripleValue
      rw [symSum_offsetTriple]
      ring
  · exfalso
    rw [show 4 = 3 + 1 by norm_num, Section5.mem_sumExact_succ] at hxr
    rcases hxr with ⟨y, hy, a, ha, hxy⟩
    rw [show 3 = 2 + 1 by norm_num, Section5.mem_sumExact_succ] at hy
    rcases hy with ⟨z, hz, b, hb, hyz⟩
    rw [show 2 = 1 + 1 by norm_num, Section5.mem_sumExact_succ] at hz
    rcases hz with ⟨u, hu, c, hc, hzu⟩
    have huX := Section5.mem_sumExact_one.mp hu
    obtain ⟨d, hd, rfl⟩ := offset_of_mem_Xlevel_one hΔ hq huX
    obtain ⟨e, he, rfl⟩ := offset_of_mem_Xlevel_one hΔ hq hc
    obtain ⟨f, hf, rfl⟩ := offset_of_mem_Xlevel_one hΔ hq hb
    obtain ⟨g, hg, rfl⟩ := offset_of_mem_Xlevel_one hΔ hq ha
    subst x
    subst y
    subst z
    have hdm := hmin d hd
    have hem := hmin e he
    have hfm := hmin f hf
    have hgm := hmin g hg
    omega


lemma alpha_eq_Xlevel_of_p_zero {S : NS} {j : ℕ}
    (hjq : j ≤ S.q) (hp : S.p j = 0) : S.alpha j = (S.Xlevel j).card := by
  by_cases hj : j = S.q
  · subst j
    have he : S.Plevel (S.q) = ∅ := Finset.card_eq_zero.mp hp
    have hX : S.XqMinusP = S.Xlevel S.q := by
      ext x
      constructor
      · intro hx
        exact (Finset.mem_filter.mp hx).1
      · intro hx
        apply Finset.mem_filter.mpr ⟨hx, ?_⟩
        intro hprim
        have hxP : x ∈ S.Plevel S.q := (S.mem_Plevel).2
          ⟨(S.mem_apery).1 ((S.mem_Xlevel).1 hx).1 |>.1, ((S.mem_Xlevel).1 hx).2, hprim⟩
        rw [he] at hxP
        simpa using hxP
    simp [NS.alpha, hX]
  · have hlt : j < S.q := by omega
    simp [NS.alpha, hj, hlt]

lemma Xlevel_four_subset_tripleImage {S : NS} {Δ : Finset ℕ}
    (hΔ : LevelOneOffsets S Δ) (hq : 4 ≤ S.q) (hρ : S.rho = 0)
    (hα2 : S.alpha 2 = 0) (hα3 : S.alpha 3 = (Δ.card + 1).choose 2)
    (hp4 : S.p 4 = 0) :
    S.Xlevel 4 ⊆ (Δ.sym 3).image (tripleValue S) := by
  intro x hx
  obtain ⟨M, hM, hlo, hup, rfl⟩ := level4_triple_rep_nonreal hΔ hq hρ hα2 hα3 hp4 hx
  exact Finset.mem_image.mpr ⟨M, hM, rfl⟩

/-- Saturation at level four: all triple sums are in `[m,2m)`, distinct
modulo `m`, and exactly the level-four Apéry residues. -/
theorem level4_saturated_nonreal {S : NS} {Δ : Finset ℕ}
    (hΔ : LevelOneOffsets S Δ) (hq : 4 ≤ S.q) (hρ : S.rho = 0)
    (hα2 : S.alpha 2 = 0) (hα3 : S.alpha 3 = (Δ.card + 1).choose 2)
    (hp4 : S.p 4 = 0) (hα4 : S.alpha 4 = (Δ.card + 2).choose 3) :
    (∀ M ∈ Δ.sym 3, S.mult ≤ Depth5Bands.symSum M ∧
        Depth5Bands.symSum M < 2 * S.mult) ∧
      (∀ M ∈ Δ.sym 3, ∀ N ∈ Δ.sym 3,
        Depth5Bands.symSum M % S.mult = Depth5Bands.symSum N % S.mult → M = N) ∧
      (∀ M ∈ Δ.sym 3, tripleValue S M ∈ S.Xlevel 4) ∧
      (∀ x ∈ S.Xlevel 4, ∃ M ∈ Δ.sym 3, x = tripleValue S M) := by
  have hsub := Xlevel_four_subset_tripleImage hΔ hq hρ hα2 hα3 hp4
  have hXalpha : S.alpha 4 = (S.Xlevel 4).card := alpha_eq_Xlevel_of_p_zero hq hp4
  have hXcard : (S.Xlevel 4).card = (Δ.card + 2).choose 3 := by
    rw [← hXalpha]
    exact hα4
  have hsymcard : (Δ.sym 3).card = (Δ.card + 2).choose 3 := by
    have hc := Depth5Bands.card_sym Δ 3
    have ha : Δ.card + 3 - 1 = Δ.card + 2 := by omega
    rw [ha] at hc
    exact hc
  have hImageEq : S.Xlevel 4 = (Δ.sym 3).image (tripleValue S) := by
    apply Finset.eq_of_subset_of_card_le hsub
    calc
      ((Δ.sym 3).image (tripleValue S)).card ≤ (Δ.sym 3).card := Finset.card_image_le
      _ = (Δ.card + 2).choose 3 := hsymcard
      _ = (S.Xlevel 4).card := hXcard.symm
  have hImageCard : ((Δ.sym 3).image (tripleValue S)).card = (Δ.sym 3).card := by
    rw [← hImageEq, hXcard, hsymcard]
  have hinj : Set.InjOn (fun M : Sym ℕ 3 => tripleValue S M)
      (↑(Δ.sym 3) : Set (Sym ℕ 3)) := Finset.card_image_iff.mp hImageCard
  have hvalue : ∀ M ∈ Δ.sym 3, tripleValue S M ∈ S.Xlevel 4 := by
    intro M hM
    rw [hImageEq]
    exact Finset.mem_image.mpr ⟨M, hM, rfl⟩
  refine ⟨?_, ?_, hvalue, ?_⟩
  · intro M hM
    have hlev := ((S.mem_Xlevel).1 (hvalue M hM)).2
    dsimp [NS.inLevel, tripleValue] at hlev
    rw [hρ] at hlev
    simp only [Nat.sub_zero] at hlev
    omega
  · intro M hM N hN hmod
    have hvmod : tripleValue S M % S.mult = tripleValue S N % S.mult := by
      simp [tripleValue, Nat.add_mod, Nat.mul_mod, hmod]
    have hveq := apery_eq_of_mod_eq ((S.mem_Xlevel).1 (hvalue M hM)).1
      ((S.mem_Xlevel).1 (hvalue N hN)).1 hvmod
    exact hinj hM hN hveq
  · intro x hx
    obtain ⟨M, hM, hlo, hup, hxM⟩ := level4_triple_rep_nonreal hΔ hq hρ hα2 hα3 hp4 hx
    exact ⟨M, hM, hxM⟩


lemma sym3_eq_offsetTriple (M : Sym ℕ 3) : ∃ a b c, M = offsetTriple a b c := by
  obtain ⟨a, M, rfl⟩ := M.exists_eq_cons_of_succ
  obtain ⟨b, M, rfl⟩ := M.exists_eq_cons_of_succ
  obtain ⟨c, M, rfl⟩ := M.exists_eq_cons_of_succ
  have hnil : M = Sym.nil := Subsingleton.elim _ _
  subst M
  exact ⟨a, b, c, rfl⟩

/-- Shifted triple sums `s-m` used in the depth-four obstruction. -/
noncomputable def tripleOffsets (S : NS) (Δ : Finset ℕ) : Finset ℕ :=
  (Δ.sym 3).image (fun M => Depth5Bands.symSum M - S.mult)

lemma card_tripleOffsets {S : NS} {Δ : Finset ℕ}
    (hΔ : LevelOneOffsets S Δ) (hq : 4 ≤ S.q) (hρ : S.rho = 0)
    (hα2 : S.alpha 2 = 0) (hα3 : S.alpha 3 = (Δ.card + 1).choose 2)
    (hp4 : S.p 4 = 0) (hα4 : S.alpha 4 = (Δ.card + 2).choose 3) :
    (tripleOffsets S Δ).card = (Δ.card + 2).choose 3 := by
  have hs := level4_saturated_nonreal hΔ hq hρ hα2 hα3 hp4 hα4
  have hsymcard : (Δ.sym 3).card = (Δ.card + 2).choose 3 := by
    have hc := Depth5Bands.card_sym Δ 3
    have ha : Δ.card + 3 - 1 = Δ.card + 2 := by omega
    rw [ha] at hc
    exact hc
  unfold tripleOffsets
  rw [← hsymcard]
  apply Finset.card_image_of_injOn
  intro M hM N hN heq
  apply hs.2.1 M hM N hN
  have hMr := hs.1 M hM
  have hNr := hs.1 N hN
  have hsum : Depth5Bands.symSum M = Depth5Bands.symSum N := by
    dsimp at heq
    omega
  rw [hsum]

lemma mem_Xlevel_one_of_offset {S : NS} {Δ : Finset ℕ}
    (hΔ : LevelOneOffsets S Δ) (hq : 4 ≤ S.q) {d : ℕ} (hd : d ∈ Δ) :
    S.mult + d ∈ S.Xlevel 1 := by
  have hP : S.mult + d ∈ S.Pleft := by
    rw [hΔ.2.2, Finset.mem_insert]
    exact Or.inr (Finset.mem_image.mpr ⟨d, hd, rfl⟩)
  rw [levelOnePleft_eq_firstLevelPrims hΔ hq, Section5.firstLevelPrims,
    Finset.mem_insert] at hP
  rcases hP with heq | hP
  · have hdpos := (hΔ.2.1 d hd).1
    omega
  · exact hP

lemma disjoint_tripleOffsets {S : NS} {Δ : Finset ℕ}
    (hΔ : LevelOneOffsets S Δ) (hq : 4 ≤ S.q) (hρ : S.rho = 0)
    (hα2 : S.alpha 2 = 0) (hα3 : S.alpha 3 = (Δ.card + 1).choose 2)
    (hp4 : S.p 4 = 0) (hα4 : S.alpha 4 = (Δ.card + 2).choose 3) :
    Disjoint Δ (tripleOffsets S Δ) := by
  have hs := level4_saturated_nonreal hΔ hq hρ hα2 hα3 hp4 hα4
  rw [Finset.disjoint_left]
  intro d hdD hdT
  rcases Finset.mem_image.mp hdT with ⟨M, hM, hdEq⟩
  have hMr := hs.1 M hM
  have hsum : Depth5Bands.symSum M = S.mult + d := by
    omega
  have hv := hs.2.2.1 M hM
  have hx1 := mem_Xlevel_one_of_offset hΔ hq hdD
  have hdm := (hΔ.2.1 d hdD).2
  rw [hρ] at hdm
  have hmod : (S.mult + d) % S.mult = tripleValue S M % S.mult := by
    simp [tripleValue, hsum, Nat.add_mod, Nat.mul_mod, Nat.mod_eq_of_lt hdm]
  have heq := apery_eq_of_mod_eq ((S.mem_Xlevel).1 hx1).1 ((S.mem_Xlevel).1 hv).1 hmod
  unfold tripleValue at heq
  rw [hsum] at heq
  have hm := S.mult_pos
  omega

lemma tripleOffsets_bounds {S : NS} {Δ : Finset ℕ}
    (hΔ : LevelOneOffsets S Δ) (hq : 4 ≤ S.q) (hρ : S.rho = 0)
    (hα2 : S.alpha 2 = 0) (hα3 : S.alpha 3 = (Δ.card + 1).choose 2)
    (hp4 : S.p 4 = 0) (hα4 : S.alpha 4 = (Δ.card + 2).choose 3) :
    ∀ t ∈ tripleOffsets S Δ, 2 * t ≥ S.mult ∧ t < S.mult := by
  have hs := level4_saturated_nonreal hΔ hq hρ hα2 hα3 hp4 hα4
  have hmin := nonreal_pair_min hΔ hq hρ hα2 hα3
  intro t ht
  rcases Finset.mem_image.mp ht with ⟨M, hM, rfl⟩
  obtain ⟨a, b, c, rfl⟩ := sym3_eq_offsetTriple M
  have hmem := Finset.mem_sym_iff.mp hM
  have ha : a ∈ Δ := hmem a (by simp [offsetTriple])
  have hb : b ∈ Δ := hmem b (by simp [offsetTriple])
  have hc : c ∈ Δ := hmem c (by simp [offsetTriple])
  have hma := hmin a ha
  have hmb := hmin b hb
  have hmc := hmin c hc
  have hr := hs.1 (offsetTriple a b c) hM
  rw [symSum_offsetTriple] at hr ⊢
  omega

/-- The finite offset contradiction at depth four. -/
theorem nonreal_depth4_offset_obstruction {S : NS} {Δ : Finset ℕ} {A : ℕ}
    (hΔ : LevelOneOffsets S Δ) (hcard : Δ.card = A) (hA : 1 ≤ A)
    (hq : 4 ≤ S.q) (hρ : S.rho = 0)
    (hα2 : S.alpha 2 = 0) (hα3 : S.alpha 3 = (Δ.card + 1).choose 2)
    (hp4 : S.p 4 = 0) (hα4 : S.alpha 4 = (Δ.card + 2).choose 3)
    (hm : S.mult = 1 + A + Nat.choose (A + 1) 2 + Nat.choose (A + 2) 3) : False := by
  have hs := level4_saturated_nonreal hΔ hq hρ hα2 hα3 hp4 hα4
  have hmin := nonreal_pair_min hΔ hq hρ hα2 hα3
  have hdisj := disjoint_tripleOffsets hΔ hq hρ hα2 hα3 hp4 hα4
  by_cases hA1 : A = 1
  · rw [hA1] at hcard hm
    obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hcard
    have hdD : d ∈ Δ := by rw [hd]; simp
    have hdm := (hΔ.2.1 d hdD).2
    rw [hρ, hm] at hdm
    norm_num at hdm hm
    have h2d := hmin d hdD
    rw [hm] at h2d
    have hMr := hs.1 (offsetTriple d d d) (offsetTriple_mem_sym hdD hdD hdD)
    rw [symSum_offsetTriple, hm] at hMr
    have hd2 : d = 2 := by omega
    have ht : 2 ∈ tripleOffsets S Δ := by
      apply Finset.mem_image.mpr ⟨offsetTriple d d d,
        offsetTriple_mem_sym hdD hdD hdD, ?_⟩
      simp [symSum_offsetTriple, hd2, hm]
    have h2D : 2 ∈ Δ := by rw [hd]; simp [hd2]
    exact Finset.disjoint_left.mp hdisj h2D ht
  · have hA2 : 2 ≤ A := by omega
    have htcard := card_tripleOffsets hΔ hq hρ hα2 hα3 hp4 hα4
    have htb := tripleOffsets_bounds hΔ hq hρ hα2 hα3 hp4 hα4
    have hU : Δ ∪ tripleOffsets S Δ ⊆ Finset.Ico ((S.mult + 1) / 2) S.mult := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · have hlo := hmin x hx
        have hhi := (hΔ.2.1 x hx).2
        rw [hρ] at hhi
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · have hb := htb x hx
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hc := Finset.card_le_card hU
    rw [Nat.card_Ico, Finset.card_union_of_disjoint hdisj, hcard, htcard] at hc
    rw [hcard] at hc
    have hdiv : (S.mult + 1) / 2 ≤ S.mult := by omega
    have hmpos := S.mult_pos
    have hmul : 2 * (A + Nat.choose (A + 2) 3) ≤ S.mult := by omega
    have h2 := choose_two_rec A
    have h3 := choose_three_rec A
    nlinarith


lemma exact_X1_offset_list {S : NS} {Δ : Finset ℕ}
    (hΔ : LevelOneOffsets S Δ) (hq : 4 ≤ S.q) {r x : ℕ}
    (hx : x ∈ Section5.sumExact (S.Xlevel 1) r) :
    ∃ l : List ℕ, l.length = r ∧ (∀ d ∈ l, d ∈ Δ) ∧
      x = r * S.mult + l.sum := by
  induction r generalizing x with
  | zero =>
      rw [Section5.mem_sumExact_zero] at hx
      subst x
      exact ⟨[], by simp, by simp, by simp⟩
  | succ r ih =>
      rw [Section5.mem_sumExact_succ] at hx
      rcases hx with ⟨y, hy, a, ha, rfl⟩
      obtain ⟨l, hl, hd, hyeq⟩ := ih hy
      obtain ⟨d, hdD, rfl⟩ := offset_of_mem_Xlevel_one hΔ hq ha
      refine ⟨d :: l, by simp [hl], ?_, ?_⟩
      · intro e he
        simp only [List.mem_cons] at he
        rcases he with rfl | he
        · exact hdD
        · exact hd e he
      · simp only [List.sum_cons]
        rw [hyeq]
        ring

lemma two_mul_sum_offsets {S : NS} {Δ : Finset ℕ}
    (hmin : ∀ a ∈ Δ, 2 * a ≥ S.mult) (l : List ℕ)
    (hd : ∀ d ∈ l, d ∈ Δ) : 2 * l.sum ≥ l.length * S.mult := by
  induction l with
  | nil => simp
  | cons a t ih =>
      have ha := hmin a (hd a (by simp))
      have ht := ih (fun d h => hd d (by simp [h]))
      simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
      omega

lemma level5_no_element_nonreal {S : NS} {Δ : Finset ℕ}
    (hΔ : LevelOneOffsets S Δ) (hq : 4 ≤ S.q) (hρ : S.rho = 0)
    (hα2 : S.alpha 2 = 0) (hα3 : S.alpha 3 = (Δ.card + 1).choose 2)
    (hp4 : S.p 4 = 0) (hα4 : S.alpha 4 = (Δ.card + 2).choose 3)
    (hp5 : S.p 5 = 0) {x : ℕ} (hx : x ∈ S.Xlevel 5) : False := by
  have hs3 := (lem_level3 hΔ hq hα2).2 hα3
  have hs4 := level4_saturated_nonreal hΔ hq hρ hα2 hα3 hp4 hα4
  have hmin := nonreal_pair_min hΔ hq hρ hα2 hα3
  have hconc := levelOnePleft_eq_firstLevelPrims hΔ hq
  have hx' := (S.mem_Xlevel).1 hx
  have hxS := (S.mem_apery).1 hx'.1 |>.1
  have hxpos : 0 < x := by
    have hlo := hx'.2.1
    have hm := S.mult_pos
    have hrho := S.rho_lt_mult
    omega
  have hxnon : x ∉ S.primitives := by
    intro hp
    have hxP : x ∈ S.Plevel 5 := (S.mem_Plevel).2 ⟨hxS, hx'.2, hp⟩
    have he : S.Plevel 5 = ∅ := Finset.card_eq_zero.mp hp5
    rw [he] at hxP
    simpa using hxP
  obtain ⟨r, hr2, hr5, hxr⟩ := Depth5Bands.exists_exact_X1 hconc (by omega) hx hxnon
  obtain ⟨l, hl, hd, hxsum⟩ := exact_X1_offset_list hΔ hq hxr
  have hlower := two_mul_sum_offsets hmin l hd
  have hlev := hx'.2
  dsimp [NS.inLevel] at hlev
  rw [hρ] at hlev
  simp only [Nat.sub_zero] at hlev
  have hm := S.mult_pos
  have hrcases : r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
  rcases hrcases with rfl | rfl | rfl | rfl
  · rw [List.length_eq_two] at hl
    rcases hl with ⟨d, e, rfl⟩
    have hdD : d ∈ Δ := hd d (by simp)
    have heD : e ∈ Δ := hd e (by simp)
    have hw := hs3.2.1 (offsetPair d e) (offsetPair_mem_sym hdD heD)
    rw [symSum_offsetPair, hρ] at hw
    simp only [List.sum_cons, List.sum_nil, add_zero] at hxsum hlower
    omega
  · rw [List.length_eq_three] at hl
    rcases hl with ⟨d, e, f, rfl⟩
    have hdD : d ∈ Δ := hd d (by simp)
    have heD : e ∈ Δ := hd e (by simp)
    have hfD : f ∈ Δ := hd f (by simp)
    have hw := hs4.1 (offsetTriple d e f) (offsetTriple_mem_sym hdD heD hfD)
    rw [symSum_offsetTriple] at hw
    simp only [List.sum_cons, List.sum_nil, add_zero] at hxsum hlower
    omega
  · rw [hl] at hlower
    omega
  · rw [hl] at hlower
    omega

lemma realizesNonreal_p_any {S : NS} {q A : ℕ}
    (h : RealizesNonrealFamily S q A) (hq : 4 ≤ S.q)
    {j : ℕ} (hj2 : 2 ≤ j) (hjq : j ≤ S.q) : S.p j = 0 := by
  by_cases hj : j = S.q
  · rw [hj, h.2.1]
    exact h.2.2.2.1
  · exact levelOne_p_zero S hq h.1 hj2 (by omega)

/-- **Theorem `thm:nonreal`**.  No numerical semigroup realizes the saturated
level-one signature for any `q≥4` and `A≥1`. -/
theorem thm_nonreal {S : NS} {q A : ℕ} (hq : 4 ≤ q) (hA : 1 ≤ A)
    (h : RealizesNonrealFamily S q A) : False := by
  have hqeq : S.q = q := h.2.1
  have hqS : 4 ≤ S.q := by omega
  obtain ⟨Δ, hΔ, hcard⟩ := realizesNonreal_offsets h hqS
  have hρ : S.rho = 0 := h.2.2.1
  have hα2 : S.alpha 2 = 0 := h.2.2.2.2.2.1
  have hα3 : S.alpha 3 = (Δ.card + 1).choose 2 := by
    have ha := h.2.2.2.2.2.2 3 (by omega) (by omega)
    rw [hcard]
    norm_num at ha ⊢
    exact ha
  have hp4 : S.p 4 = 0 := realizesNonreal_p_any h hqS (by omega) (by omega)
  have hα4 : S.alpha 4 = (Δ.card + 2).choose 3 := by
    have ha := h.2.2.2.2.2.2 4 (by omega) (by omega)
    rw [hcard]
    norm_num at ha ⊢
    exact ha
  by_cases hq4 : q = 4
  · rw [hq4] at h
    exact nonreal_depth4_offset_obstruction hΔ hcard hA hqS hρ hα2 hα3 hp4 hα4
      (realizesNonreal_m_four h)
  · have hq5 : 5 ≤ q := by omega
    have hp5 : S.p 5 = 0 := realizesNonreal_p_any h hqS (by omega) (by omega)
    have hα5 : S.alpha 5 = (Δ.card + 3).choose 4 := by
      have ha := h.2.2.2.2.2.2 5 (by omega) (by omega)
      rw [hcard]
      norm_num at ha ⊢
      exact ha
    have hXalpha : S.alpha 5 = (S.Xlevel 5).card :=
      alpha_eq_Xlevel_of_p_zero (by omega) hp5
    have hpos : 0 < (S.Xlevel 5).card := by
      rw [← hXalpha, hα5]
      exact Nat.choose_pos (by omega)
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    exact level5_no_element_nonreal hΔ hqS hρ hα2 hα3 hp4 hα4 hp5 hx


lemma realizesNonreal_p_one {S : NS} {q A : ℕ}
    (h : RealizesNonrealFamily S q A) (hq : 4 ≤ S.q) : S.p 1 = A + 1 := by
  have hp := levelOne_p_one S hq h.1
  have ha := levelOne_alpha_one S hq h.1
  have hnpos : 1 ≤ nLeft S := by
    apply Finset.card_pos.mpr
    exact ⟨S.mult, mult_mem_Pleft_of_q_ge_four S hq⟩
  rw [h.2.2.2.2.1] at ha
  rw [hp]
  omega

/-- The realization predicate forces the paper's multiplicity convention
`m=H+α_q`; it need not be repeated as a redundant conjunct. -/
lemma realizesNonreal_H_m {S : NS} {q A : ℕ}
    (h : RealizesNonrealFamily S q A) (hq : 4 ≤ S.q) :
    S.mult = Htot S + S.alpha S.q := by
  have h45 := Paper9.prop_45 S (by omega : 2 ≤ S.q)
  have hpq : S.p S.q = 0 := by rw [h.2.1]; exact h.2.2.2.1
  have hm : S.mult = S.dq := by
    have hm0 := S.p_q_add_dq
    omega
  have hdq : S.dq = Htot S + S.alpha S.q := by
    rw [h45.1]
    unfold Htot Paper7.H
    rw [Finset.sum_range_succ]
  rw [hm, hdq]

end
end Paper15
end NumericalSemigroup
