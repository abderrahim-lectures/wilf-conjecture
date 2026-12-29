import NumericalSemigroup.Paper12Rhobound
import NumericalSemigroup.Depth5GenP1Ge2

open scoped BigOperators
open Finset
open NumericalSemigroup
open NumericalSemigroup.GeneralProfileBands
open NumericalSemigroup.Section5

set_option maxHeartbeats 1000000

namespace NumericalSemigroup
namespace Paper12

noncomputable section

/-- A baseline weighted estimate for a multiset of positive level labels. -/
lemma typeLevelSum_add_count_one_ge_two_card (τ : Multiset ℕ)
    (hpos : ∀ u ∈ τ, 1 ≤ u) :
    2 * (τ.card : ℤ) ≤ Paper11.typeLevelSum τ + (τ.count 1 : ℤ) := by
  induction τ using Multiset.induction_on with
  | empty => simp [Paper11.typeLevelSum]
  | cons a s ih =>
      have ha : 1 ≤ a := hpos a (by simp)
      have hs : ∀ u ∈ s, 1 ≤ u := by
        intro u hu
        exact hpos u (by simp [hu])
      have hi := ih hs
      unfold Paper11.typeLevelSum at hi
      by_cases ha1 : a = 1
      · subst a
        simp only [Paper11.typeLevelSum, Multiset.map_cons, Multiset.sum_cons,
          Multiset.card_cons, Multiset.count_cons_self, Nat.cast_add, Nat.cast_one]
        omega
      · have h1a : (1 : ℕ) ≠ a := Ne.symm ha1
        simp only [Paper11.typeLevelSum, Multiset.map_cons, Multiset.sum_cons,
          Multiset.card_cons, Multiset.count_cons_of_ne h1a, Nat.cast_add,
          Nat.cast_one]
        have haZ : (2 : ℤ) ≤ (a : ℤ) := by exact_mod_cast (by omega : 2 ≤ a)
        omega

/-- Two level-three labels, or one label at least four, add two to the
baseline weighted estimate. -/
lemma typeLevelSum_add_count_one_ge_two_card_add_two (τ : Multiset ℕ)
    (hpos : ∀ u ∈ τ, 1 ≤ u)
    (hbad : 2 ≤ τ.count 3 ∨ ∃ u ∈ τ, 4 ≤ u) :
    2 * (τ.card : ℤ) + 2 ≤ Paper11.typeLevelSum τ + (τ.count 1 : ℤ) := by
  rcases hbad with hthree | ⟨a, ha, ha4⟩
  · have ha3 : (3 : ℕ) ∈ τ := Multiset.count_pos.mp (by omega)
    have h3rest : (3 : ℕ) ∈ τ.erase 3 := by
      rw [← Multiset.one_le_count_iff_mem, Multiset.count_erase_self]
      omega
    let s := (τ.erase 3).erase 3
    have hsplit : 3 ::ₘ (3 ::ₘ s) = τ := by
      dsimp [s]
      rw [Multiset.cons_erase h3rest, Multiset.cons_erase ha3]
    have hs : ∀ u ∈ s, 1 ≤ u := by
      intro u hu
      apply hpos
      have hu1 : u ∈ τ.erase 3 := Multiset.mem_of_mem_erase hu
      exact Multiset.mem_of_mem_erase hu1
    have hi := typeLevelSum_add_count_one_ge_two_card s hs
    unfold Paper11.typeLevelSum at hi
    have hcard : s.card + 2 = τ.card := by
      rw [← hsplit]
      simp
    rw [← hsplit]
    simp only [Paper11.typeLevelSum, Multiset.map_cons, Multiset.sum_cons,
      Multiset.card_cons, Multiset.count_cons_of_ne (by norm_num : (1 : ℕ) ≠ 3),
      Nat.cast_add, Nat.cast_one]
    push_cast
    omega
  · let s := τ.erase a
    have hsplit : a ::ₘ s = τ := by exact Multiset.cons_erase ha
    have hs : ∀ u ∈ s, 1 ≤ u := by
      intro u hu
      exact hpos u (Multiset.mem_of_mem_erase hu)
    have hi := typeLevelSum_add_count_one_ge_two_card s hs
    unfold Paper11.typeLevelSum at hi
    have hcard : s.card + 1 = τ.card := by
      rw [← hsplit]
      simp
    have ha1 : a ≠ 1 := by omega
    have h1a : (1 : ℕ) ≠ a := Ne.symm ha1
    rw [← hsplit]
    simp only [Paper11.typeLevelSum, Multiset.map_cons, Multiset.sum_cons,
      Multiset.card_cons, Multiset.count_cons_of_ne h1a, Nat.cast_add,
      Nat.cast_one]
    have haZ : (4 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha4
    omega


/-- The crude level-sum estimate used alongside the refined weighted one. -/
lemma card_le_typeLevelSum (τ : Multiset ℕ) (hpos : ∀ u ∈ τ, 1 ≤ u) :
    (τ.card : ℤ) ≤ Paper11.typeLevelSum τ := by
  induction τ using Multiset.induction_on with
  | empty => simp [Paper11.typeLevelSum]
  | cons a s ih =>
      have ha : 1 ≤ a := hpos a (by simp)
      have hs : ∀ u ∈ s, 1 ≤ u := by
        intro u hu
        exact hpos u (by simp [hu])
      have hi := ih hs
      unfold Paper11.typeLevelSum at hi ⊢
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons,
        Nat.cast_add, Nat.cast_one]
      have haZ : (1 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha
      omega

/-- The same bad-label dichotomy forces the unadjusted level sum at least
three above the cardinality. -/
lemma card_add_three_le_typeLevelSum (τ : Multiset ℕ)
    (hpos : ∀ u ∈ τ, 1 ≤ u)
    (hbad : 2 ≤ τ.count 3 ∨ ∃ u ∈ τ, 4 ≤ u) :
    (τ.card : ℤ) + 3 ≤ Paper11.typeLevelSum τ := by
  rcases hbad with hthree | ⟨a, ha, ha4⟩
  · have ha3 : (3 : ℕ) ∈ τ := Multiset.count_pos.mp (by omega)
    have h3rest : (3 : ℕ) ∈ τ.erase 3 := by
      rw [← Multiset.one_le_count_iff_mem, Multiset.count_erase_self]
      omega
    let s := (τ.erase 3).erase 3
    have hsplit : 3 ::ₘ (3 ::ₘ s) = τ := by
      dsimp [s]
      rw [Multiset.cons_erase h3rest, Multiset.cons_erase ha3]
    have hs : ∀ u ∈ s, 1 ≤ u := by
      intro u hu
      apply hpos
      exact Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hu)
    have hi := card_le_typeLevelSum s hs
    have hcard : s.card + 2 = τ.card := by rw [← hsplit]; simp
    rw [← hsplit]
    unfold Paper11.typeLevelSum at hi ⊢
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons,
      Nat.cast_add, Nat.cast_one]
    omega
  · let s := τ.erase a
    have hsplit : a ::ₘ s = τ := Multiset.cons_erase ha
    have hs : ∀ u ∈ s, 1 ≤ u := by
      intro u hu
      exact hpos u (Multiset.mem_of_mem_erase hu)
    have hi := card_le_typeLevelSum s hs
    have hcard : s.card + 1 = τ.card := by rw [← hsplit]; simp
    rw [← hsplit]
    unfold Paper11.typeLevelSum at hi ⊢
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons,
      Nat.cast_add, Nat.cast_one]
    have haZ : (4 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha4
    omega

/-- A represented Apéry element at level at most `q` cannot have two
level-three summands or any summand of level at least four. -/
lemma level_multiset_good_of_window (S : NS) (hq : 4 ≤ S.q)
    {j x : ℕ} {m τ : Multiset ℕ} (hjq : j ≤ S.q)
    (hx : x ∈ S.Xlevel j) (hmcard : m.card = S.q - 2) (hmsum : m.sum = x)
    (hτ : τ = m.map (fun p => Paper28Section2.levelOf S p))
    (hm : ∀ p ∈ m, p ∈ S.Pleft ∧ p ≠ S.mult) :
    (∀ u ∈ τ, u ≤ 3) ∧ τ.count 3 ≤ 1 := by
  have hpos : ∀ u ∈ τ, 1 ≤ u := by
    intro u hu
    rw [hτ] at hu
    rcases Multiset.mem_map.mp hu with ⟨p, hp, rfl⟩
    exact (Paper9.Pleft_mem_Plevel_levelOf (hm p hp).1).1
  let r := S.q - 2
  have hmcard' : m.card = r := hmcard
  have hτcard : τ.card = r := by rw [hτ, Multiset.card_map, hmcard']
  have hrep : ∃ m : Multiset ℕ, m.card = r ∧ m.sum = x ∧
      τ = m.map (fun p => Paper28Section2.levelOf S p) ∧
      ∀ p ∈ m, p ∈ S.Pleft ∧ p ≠ S.mult := ⟨m, hmcard', hmsum, hτ, hm⟩
  have hw := (lem_window S hq (by dsimp [r]; omega : 2 ≤ r) hjq hx hrep).1
  have hlow : Paper11.typeLevelSum τ + min 0 (Paper11.typeC1 τ r) ≤ (j : ℤ) :=
    (le_max_right _ _).trans ((le_max_left _ _).trans hw)
  have hnotbad : ¬ (2 ≤ τ.count 3 ∨ ∃ u ∈ τ, 4 ≤ u) := by
    intro hbad
    have hsum := card_add_three_le_typeLevelSum τ hpos hbad
    have hweighted := typeLevelSum_add_count_one_ge_two_card_add_two τ hpos hbad
    by_cases hc : 0 ≤ Paper11.typeC1 τ r
    · rw [min_eq_left hc] at hlow
      have hrZ : (r : ℤ) + 3 ≤ (j : ℤ) := by linarith
      have hjqZ : (j : ℤ) ≤ (S.q : ℤ) := by exact_mod_cast hjq
      dsimp [r] at hrZ
      have hcast : ((S.q - 2 : ℕ) : ℤ) = (S.q : ℤ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ S.q)]
        norm_num
      rw [hcast] at hrZ
      omega
    · have hc' : Paper11.typeC1 τ r ≤ 0 := le_of_not_ge hc
      rw [min_eq_right hc'] at hlow
      unfold Paper11.typeC1 at hlow
      have hrZ : (r : ℤ) + 3 ≤ (j : ℤ) := by linarith
      dsimp [r] at hrZ
      have hcast : ((S.q - 2 : ℕ) : ℤ) = (S.q : ℤ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ S.q)]
        norm_num
      rw [hcast] at hrZ
      have hjqZ : (j : ℤ) ≤ (S.q : ℤ) := by exact_mod_cast hjq
      omega
  constructor
  · intro u hu
    by_contra hu3
    exact hnotbad (Or.inr ⟨u, hu, by omega⟩)
  · by_contra hc
    exact hnotbad (Or.inl (by omega))


/-- If the first three profile levels exhaust `Pleft`, every left primitive
has level at most three. -/
lemma levelOf_le_three_of_profileP3 (S : NS) (hq : 4 ≤ S.q)
    (hP3 : S.p 1 + S.p 2 + S.p 3 = S.Pleft.card)
    {p : ℕ} (hp : p ∈ S.Pleft) :
    Paper28Section2.levelOf S p ≤ 3 := by
  classical
  have hcard := Pleft_card_eq_sum_p S (by omega : 2 ≤ S.q)
  have hI : Finset.Icc 1 (S.q - 1) =
      ({1, 2, 3} : Finset ℕ) ∪ Finset.Icc 4 (S.q - 1) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton]
    omega
  have hdisj : Disjoint ({1, 2, 3} : Finset ℕ) (Finset.Icc 4 (S.q - 1)) := by
    rw [Finset.disjoint_left]
    intro j hj hj'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    simp only [Finset.mem_Icc] at hj'
    omega
  have hsmall : (∑ j ∈ ({1, 2, 3} : Finset ℕ), S.p j) =
      S.p 1 + S.p 2 + S.p 3 := by
    rw [show ({1, 2, 3} : Finset ℕ) =
        insert 1 (insert 2 ({3} : Finset ℕ)) by rfl]
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_singleton]
    ring
  rw [hI, Finset.sum_union hdisj, hsmall, hP3] at hcard
  have htail : (∑ j ∈ Finset.Icc 4 (S.q - 1), S.p j) = 0 := by omega
  rcases Paper9.Pleft_mem_Plevel_levelOf hp with ⟨hu1, huq, hup⟩
  by_contra hu3
  have huI : Paper28Section2.levelOf S p ∈ Finset.Icc 4 (S.q - 1) := by
    exact Finset.mem_Icc.mpr ⟨by omega, huq⟩
  have hpu : 0 < S.p (Paper28Section2.levelOf S p) :=
    Finset.card_pos.mpr ⟨p, hup⟩
  have hle := Finset.single_le_sum
    (fun j (_ : j ∈ Finset.Icc 4 (S.q - 1)) => Nat.zero_le (S.p j)) huI
  rw [htail] at hle
  omega

/-- The available level-one/two primitives, excluding the multiplicity. -/
lemma mem_low_levels_of_levelOf_le_two (S : NS) {p : ℕ}
    (hp : p ∈ S.Pleft) (hpm : p ≠ S.mult)
    (hple : Paper28Section2.levelOf S p ≤ 2) :
    p ∈ (S.Plevel 1).erase S.mult ∪ S.Plevel 2 := by
  rcases Paper9.Pleft_mem_Plevel_levelOf hp with ⟨hp1, -, hplev⟩
  have hcases : Paper28Section2.levelOf S p = 1 ∨
      Paper28Section2.levelOf S p = 2 := by omega
  rcases hcases with hp1eq | hp2eq
  · apply Finset.mem_union_left
    exact Finset.mem_erase.mpr ⟨hpm, by simpa [hp1eq] using hplev⟩
  · apply Finset.mem_union_right
    simpa [hp2eq] using hplev

/-- The sharp level-three band cap underlying `lem:rhobound`(ii). -/
theorem gBand_three_cap_of_profileP3 (S : NS) (hq : 4 ≤ S.q)
    (hP3 : S.p 1 + S.p 2 + S.p 3 = S.Pleft.card) (_hp3 : 1 ≤ S.p 3) :
    gBand S 3 (S.q - 2) ≤
      ((S.Pleft.card - 1 - S.p 3 + (S.q - 2) - 1).choose (S.q - 2)) +
        S.p 3 * ((S.Pleft.card - 1 - S.p 3 + (S.q - 2) - 2).choose
          ((S.q - 2) - 1)) := by
  classical
  let r := S.q - 2
  let C := (S.Plevel 1).erase S.mult ∪ S.Plevel 2
  let T := S.Plevel 3
  let img0 := (C.sym r).image (fun m : Sym ℕ r => Depth5Bands.symSum m)
  let img1 := ((C.sym (r - 1)) ×ˢ T).image
    (fun z : Sym ℕ (r - 1) × ℕ => Depth5Bands.symSum z.1 + z.2)
  let Img := img0 ∪ img1
  have hr2 : 2 ≤ r := by dsimp [r]; omega
  have hp1 : 1 ≤ S.p 1 := p_one_pos (S := S)
  have hCcard : C.card = S.Pleft.card - 1 - S.p 3 := by
    dsimp [C]
    rw [Depth5Gen.Plevel1_erase_union_Plevel2_card S (by omega : 2 ≤ S.q)]
    omega
  have hsub : Depth5Gen.bandSurv S S.Pleft 3 r ⊆ Img := by
    intro x hx
    have hxb := hx
    rw [bandSurv_eq_biUnion_gStratum_gen S (by omega : 1 ≤ r)
      (by norm_num : 1 ≤ 3)] at hxb
    rcases Finset.mem_biUnion.mp hxb with ⟨j, hj, hxj⟩
    have hjq : j ≤ S.q :=
      (Finset.mem_Icc.mp hj).2.trans (min_le_left _ _)
    have hrj : r ≤ j := (Finset.mem_Icc.mp hj).1
    have hxa := (Depth5Gen.mem_gStratum.mp hxj).1
    have hexact := (Depth5Gen.mem_gStratum.mp hxj).2.1
    have hxX := Depth5Bands.aperyLevel_subset_Xlevel S j hxa
    have hap := Xlevel_isApery hxX
    have hxge : S.mult ≤ x := Xlevel_ge_mult (by omega : 1 ≤ j) hxX
    have hnot : ¬ (S.mult ≤ x ∧ x - S.mult ∈ S) := by
      intro hsubm
      rcases hap.2 with hlt | hnot
      · omega
      · exact hnot hsubm.2
    have hxer := Section5.sumExact_erase_mult (Depth5Gen.Pleft_subset_S S) hexact hnot
    rw [Depth5Bands.sumExact_eq_image_symSum] at hxer
    rcases Finset.mem_image.mp hxer with ⟨m, hm, hmx⟩
    let τ := (m : Multiset ℕ).map (fun p => Paper28Section2.levelOf S p)
    have hmP : ∀ p ∈ (m : Multiset ℕ), p ∈ S.Pleft ∧ p ≠ S.mult := by
      intro p hp
      have hpB := Finset.mem_sym_iff.mp hm p hp
      exact ⟨(Finset.mem_erase.mp hpB).2, (Finset.mem_erase.mp hpB).1⟩
    have hmsum : (m : Multiset ℕ).sum = x := by
      simpa [Depth5Bands.symSum] using hmx
    have hgood := level_multiset_good_of_window S hq hjq hxX m.2 hmsum
      (τ := τ) rfl hmP
    have hlevel : ∀ p ∈ (m : Multiset ℕ), Paper28Section2.levelOf S p ≤ 3 := by
      intro p hp
      apply hgood.1
      exact Multiset.mem_map.mpr ⟨p, hp, rfl⟩
    by_cases hthree : (3 : ℕ) ∈ τ
    · -- Exactly one level-three summand; erase it and use the second image.
      rcases Multiset.mem_map.mp hthree with ⟨a, ha, ha3⟩
      let s := (m : Multiset ℕ).erase a
      have hsplit : a ::ₘ s = (m : Multiset ℕ) := Multiset.cons_erase ha
      have hmap_split : τ = (Paper28Section2.levelOf S a) ::ₘ
          s.map (fun p => Paper28Section2.levelOf S p) := by
        dsimp [τ]
        rw [← hsplit, Multiset.map_cons]
      have hs3 : (s.map (fun p => Paper28Section2.levelOf S p)).count 3 = 0 := by
        have hc := hgood.2
        rw [hmap_split, ha3, Multiset.count_cons_self] at hc
        omega
      have hsc : s.card + 1 = r := by
        have hmcard : (m : Multiset ℕ).card = r := m.2
        rw [← hmcard, ← hsplit]
        simp
      let sSym : Sym ℕ (r - 1) := ⟨s, by omega⟩
      have hsC : sSym ∈ C.sym (r - 1) := by
        apply Finset.mem_sym_iff.mpr
        intro p hp
        have hps : p ∈ s := hp
        have hpm : p ∈ (m : Multiset ℕ) := Multiset.mem_of_mem_erase hps
        have hple : Paper28Section2.levelOf S p ≤ 2 := by
          have hle := hlevel p hpm
          have hne : Paper28Section2.levelOf S p ≠ 3 := by
            intro heq
            have hm3 : (3 : ℕ) ∈ s.map (fun p => Paper28Section2.levelOf S p) :=
              Multiset.mem_map.mpr ⟨p, hps, heq⟩
            have := Multiset.count_pos.mpr hm3
            omega
          omega
        exact mem_low_levels_of_levelOf_le_two S (hmP p hpm).1 (hmP p hpm).2 hple
      have haT : a ∈ T := by
        have hmem := (Paper9.Pleft_mem_Plevel_levelOf (hmP a ha).1).2.2
        dsimp [T]
        simpa [ha3] using hmem
      apply Finset.mem_union_right img0
      apply Finset.mem_image.mpr
      refine ⟨(sSym, a), Finset.mem_product.mpr ⟨hsC, haT⟩, ?_⟩
      change Depth5Bands.symSum sSym + a = x
      calc
        Depth5Bands.symSum sSym + a = a + s.sum := by
          simp [Depth5Bands.symSum, sSym, Nat.add_comm]
        _ = (m : Multiset ℕ).sum := by rw [← hsplit, Multiset.sum_cons]
        _ = x := hmsum
    · -- No level-three summand: the whole symmetric power lies in `C`.
      have hmC : m ∈ C.sym r := by
        apply Finset.mem_sym_iff.mpr
        intro p hp
        have hple : Paper28Section2.levelOf S p ≤ 2 := by
          have hle := hlevel p hp
          have hne : Paper28Section2.levelOf S p ≠ 3 := by
            intro heq
            apply hthree
            exact Multiset.mem_map.mpr ⟨p, hp, heq⟩
          omega
        exact mem_low_levels_of_levelOf_le_two S (hmP p hp).1 (hmP p hp).2 hple
      apply Finset.mem_union_left img1
      exact Finset.mem_image.mpr ⟨m, hmC, hmx⟩
  have hcard : (Depth5Gen.bandSurv S S.Pleft 3 r).card ≤
      (C.card + r - 1).choose r + S.p 3 * ((C.card + r - 2).choose (r - 1)) := by
    calc
      (Depth5Gen.bandSurv S S.Pleft 3 r).card ≤ Img.card := Finset.card_le_card hsub
      _ ≤ img0.card + img1.card := by dsimp [Img]; exact Finset.card_union_le _ _
      _ ≤ (C.sym r).card + ((C.sym (r - 1)) ×ˢ T).card := by
        exact add_le_add (by dsimp [img0]; exact Finset.card_image_le)
          (by dsimp [img1]; exact Finset.card_image_le)
      _ = (C.card + r - 1).choose r + S.p 3 * ((C.card + r - 2).choose (r - 1)) := by
        rw [Finset.card_product, Depth5Bands.card_sym, Depth5Bands.card_sym]
        have harg : C.card + (r - 1) - 1 = C.card + r - 2 := by omega
        rw [harg]
        have hTcard : T.card = S.p 3 := rfl
        rw [hTcard, Nat.mul_comm]
  change gBand S 3 r ≤ _
  rw [hCcard] at hcard
  simpa [gBand, r] using hcard


/-- One term in the finite maximum of `lem:rhobound`(ii). -/
noncomputable def rhoIITerm (n r b3 : ℕ) : ℚ :=
  (((n - 1 - b3 + r - 1).choose r +
      b3 * ((n - 1 - b3 + r - 2).choose (r - 1)) : ℕ) : ℚ) /
    (((n + r - 2).choose r : ℕ) : ℚ)

/-- The finite maximum in `lem:rhobound`(ii), over `1 ≤ b₃ ≤ n-1`. -/
noncomputable def rhoIIMax (n r : ℕ) (hn : 2 ≤ n) : ℚ :=
  Finset.max' ((Finset.Icc 1 (n - 1)).image (rhoIITerm n r)) (by
    apply Finset.image_nonempty.mpr
    refine ⟨1, ?_⟩
    simp only [Finset.mem_Icc]
    omega)

/-- **Lemma `lem:rhobound`(ii)**. If the first three levels exhaust the
left primitives and level three is nonempty, the normalized width-three
band at degree `q-2` is bounded by the stated finite maximum. -/
theorem lem_rhobound_ii (S : NS) (hq : 4 ≤ S.q)
    (_hqlast : S.p (S.q - 1) = 0)
    (hP3 : S.p 1 + S.p 2 + S.p 3 = S.Pleft.card) (hp3 : 1 ≤ S.p 3) :
    gLam S (S.q - 2) 3 ≤
      rhoIIMax S.Pleft.card (S.q - 2) (by
        have hp1 : 1 ≤ S.p 1 := p_one_pos (S := S)
        omega) := by
  have hp1 : 1 ≤ S.p 1 := p_one_pos (S := S)
  have hn2 : 2 ≤ S.Pleft.card := by omega
  have hbmem : S.p 3 ∈ Finset.Icc 1 (S.Pleft.card - 1) := by
    simp only [Finset.mem_Icc]
    omega
  have hterm : gLam S (S.q - 2) 3 ≤
      rhoIITerm S.Pleft.card (S.q - 2) (S.p 3) := by
    have hcap := gBand_three_cap_of_profileP3 S hq hP3 hp3
    unfold rhoIITerm
    rw [gLam_def (by norm_num : (3 : ℕ) ≠ 0)]
    change (gBand S 3 (S.q - 2) : ℚ) /
      (((S.Pleft.card + (S.q - 2) - 2).choose (S.q - 2) : ℕ) : ℚ) ≤ _
    apply div_le_div_of_nonneg_right
    · exact_mod_cast hcap
    · positivity
  have himg : rhoIITerm S.Pleft.card (S.q - 2) (S.p 3) ∈
      (Finset.Icc 1 (S.Pleft.card - 1)).image
        (rhoIITerm S.Pleft.card (S.q - 2)) :=
    Finset.mem_image.mpr ⟨S.p 3, hbmem, rfl⟩
  exact hterm.trans (by
    unfold rhoIIMax
    exact Finset.le_max' _ _ himg)

end

end Paper12
end NumericalSemigroup

#print axioms NumericalSemigroup.Paper12.typeLevelSum_add_count_one_ge_two_card
#print axioms NumericalSemigroup.Paper12.typeLevelSum_add_count_one_ge_two_card_add_two

#print axioms NumericalSemigroup.Paper12.card_le_typeLevelSum
#print axioms NumericalSemigroup.Paper12.card_add_three_le_typeLevelSum
#print axioms NumericalSemigroup.Paper12.level_multiset_good_of_window
#print axioms NumericalSemigroup.Paper12.levelOf_le_three_of_profileP3
#print axioms NumericalSemigroup.Paper12.mem_low_levels_of_levelOf_le_two
#print axioms NumericalSemigroup.Paper12.rhoIITerm
#print axioms NumericalSemigroup.Paper12.rhoIIMax
#print axioms NumericalSemigroup.Paper12.gBand_three_cap_of_profileP3
#print axioms NumericalSemigroup.Paper12.lem_rhobound_ii
