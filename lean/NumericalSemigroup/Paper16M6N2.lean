import NumericalSemigroup.Paper16M6ConstantTerm
import NumericalSemigroup.N2Paper4
import NumericalSemigroup.Paper28Foundation

open scoped BigOperators

namespace NumericalSemigroup
namespace Paper16
namespace Unitary

noncomputable section

attribute [local instance] Classical.propDecidable

/-- Apéry elements strictly below `d` in the semigroup order. -/
def belowApery (S : NS) (d : ℕ) : Finset ℕ :=
  S.apery.filter (fun z => z ≠ d ∧ SLe S z d)

lemma mem_belowApery {S : NS} {d z : ℕ} :
    z ∈ belowApery S d ↔ z ∈ S.apery ∧ z ≠ d ∧ SLe S z d := by
  simp [belowApery]

/-- Order-convexity of the Apéry set, in the subtraction form used below. -/
lemma isApery_of_mem_of_sub_mem {S : NS} {d z : ℕ}
    (hd : S.IsApery d) (hz : z ∈ S) (hdz : d - z ∈ S) (hzd : z ≤ d) :
    S.IsApery z := by
  refine ⟨hz, ?_⟩
  by_cases hzm : z < S.mult
  · exact Or.inl hzm
  · apply Or.inr
    intro hsub
    have hmz : S.mult ≤ z := by omega
    have hmd : S.mult ≤ d := by omega
    have heq : (z - S.mult) + (d - z) = d - S.mult := by omega
    have hm : d - S.mult ∈ S := by
      rw [← heq]
      exact S.add_mem hsub hdz
    rcases hd.2 with hlt | hnot
    · omega
    · exact hnot hm

/-- The semigroup Möbius recurrence on a nonzero Apéry element only involves
its strictly lower Apéry elements. -/
theorem belowApery_eq_range_filter {S : NS} {d : ℕ} (hd : S.IsApery d) :
    belowApery S d = (Finset.range d).filter (fun z => z ∈ S ∧ d - z ∈ S) := by
  ext z
  simp only [mem_belowApery, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hzA, hzne, hzd⟩
    have hzle : z ≤ d := SLe_le hzd
    have hzlt : z < d := by omega
    have hzS : z ∈ S := ((S.mem_apery).1 hzA).1
    have hdzS : d - z ∈ S := (SLe_iff_sub_mem hzle).1 hzd
    exact ⟨hzlt, hzS, hdzS⟩
  · rintro ⟨hzlt, hzS, hdzS⟩
    have hzle : z ≤ d := by omega
    have hzA : S.IsApery z := isApery_of_mem_of_sub_mem hd hzS hdzS hzle
    exact ⟨(S.mem_apery).2 hzA, by omega, (SLe_iff_sub_mem hzle).2 hdzS⟩

/-- Möbius recursion indexed by the strict Apéry lower interval. -/
theorem muS_apery_eq_neg_sum_below {S : NS} {d : ℕ}
    (hd : d ∈ S.apery) (hd0 : d ≠ 0) :
    muS S d = -∑ z ∈ belowApery S d, muS S z := by
  have hd' : S.IsApery d := (S.mem_apery).1 hd
  rw [muS_eq_neg_sum_range hd'.1 hd0, belowApery_eq_range_filter hd']

/-- **Theorem `thm:n2structure`.**  The carrier decomposition is Paper 4's
proved chain lemma; the remaining assertions are the chain, top-antichain,
and absence of relations from the top antichain down to the chain. -/
theorem thm_n2structure (S : NS) (hn : S.Pleft.card = 2)
    {y : ℕ} (hy : y ∈ S.Pleft) (hyne : y ≠ S.mult) :
    S.apery =
      insert 0 ((Finset.Icc 1 (N2General.uu S y)).image (fun r => r * y)) ∪
        S.Plevel S.q ∧
    (∀ r s : ℕ, 1 ≤ r → r < s → s ≤ N2General.uu S y →
      SLe S (r * y) (s * y)) ∧
    (∀ z w : ℕ, z ∈ S.Plevel S.q → w ∈ S.Plevel S.q → SLe S z w → z = w) ∧
    (∀ z r : ℕ, z ∈ S.Plevel S.q → 1 ≤ r → r ≤ N2General.uu S y →
      ¬ SLe S z (r * y)) := by
  obtain ⟨hyP, hym, hyc, hprim⟩ := N2Paper4.Pleft_eq_pair_of_card_two hn hy hyne
  have hmc : S.mult < S.conductor := N2General.mult_lt_conductor_of_Pleft_card_two hn
  have hq : 2 ≤ S.q := N2General.q_ge_two_of_mult_lt_conductor hmc
  refine ⟨N2Paper4.chain_lemma S hq hn hy hyne, ?_, ?_, ?_⟩
  · intro r s hr1 hrs hsu
    refine ⟨(s - r) * y, N2General.mul_mem_of_mem S hprim.1 (s - r), ?_⟩
    rw [← Nat.add_mul]
    congr 1
    omega
  · intro z w hzP hwP hzw
    have hzge : S.conductor ≤ z := ((S.inLevel_q_iff).1 ((S.mem_Plevel).1 hzP).2.1).1
    have hwlt : w < S.conductor + S.mult := ((S.inLevel_q_iff).1 ((S.mem_Plevel).1 hwP).2.1).2
    rcases hzw with ⟨d, hdS, heq⟩
    by_cases hd0 : d = 0
    · simp [hd0] at heq
      exact heq
    · have hmd : S.mult ≤ d := S.mult_le hdS (Nat.pos_of_ne_zero hd0)
      omega
  · intro z r hzP hr1 hru hrel
    have hypos : 0 < y := hprim.2.1
    have hzM : r * y ∈ N2General.Mset S y := N2General.mem_Mset.mpr ⟨r, hr1, hru, rfl⟩
    have hdis := N2General.disjoint_Mset_Plevel (S := S) hyP hym hyc hprim
    rcases hrel with ⟨d, hdS, heq⟩
    have hd0 : d ≠ 0 := by
      intro hd0
      subst d
      simp only [Nat.add_zero] at heq
      subst z
      exact (Finset.disjoint_left.mp hdis) hzM hzP
    have hmd : S.mult ≤ d := S.mult_le hdS (Nat.pos_of_ne_zero hd0)
    have hzge : S.conductor ≤ z := ((S.inLevel_q_iff).1 ((S.mem_Plevel).1 hzP).2.1).1
    have hry : r * y < S.conductor + S.mult := by
      have hle : r * y ≤ N2General.uu S y * y := Nat.mul_le_mul_right y hru
      have hu := (N2General.uu_props (S := S) hym hyc hprim).2.2
      omega
    omega

/-- **Lemma `lem:n2initial`.**  The multiples of `y` below any fixed `z`
form an initial segment; `r_z = 0` represents the empty segment. -/
theorem lem_n2initial (S : NS) {y z : ℕ} (hyS : y ∈ S) (hypos : 0 < y)
    (u : ℕ) :
    ∃ rz : ℕ, rz ≤ u ∧ ∀ r : ℕ, 1 ≤ r → r ≤ u →
      (SLe S (r * y) z ↔ r ≤ rz) := by
  let B : Finset ℕ := (Finset.Icc 1 u).filter (fun r => SLe S (r * y) z)
  have hdown : ∀ {r r' : ℕ}, r' ≤ r → SLe S (r * y) z → SLe S (r' * y) z := by
    intro r r' hrr hr
    apply SLe_trans (y := r * y) _ hr
    refine ⟨(r - r') * y, N2General.mul_mem_of_mem S hyS (r - r'), ?_⟩
    rw [← Nat.add_mul]
    congr 1
    omega
  by_cases hB : B.Nonempty
  · let rz := B.max' hB
    have hrzmem : rz ∈ B := B.max'_mem hB
    have hrzprops : 1 ≤ rz ∧ rz ≤ u ∧ SLe S (rz * y) z := by
      have h := Finset.mem_filter.mp hrzmem
      exact ⟨(Finset.mem_Icc.mp h.1).1, (Finset.mem_Icc.mp h.1).2, h.2⟩
    refine ⟨rz, hrzprops.2.1, ?_⟩
    intro r hr1 hru
    constructor
    · intro hr
      exact B.le_max' r (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr1, hru⟩, hr⟩)
    · intro hrr
      exact hdown hrr hrzprops.2.2
  · refine ⟨0, Nat.zero_le u, ?_⟩
    intro r hr1 hru
    constructor
    · intro hr
      have hrB : r ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr1, hru⟩, hr⟩
      exact False.elim (hB ⟨r, hrB⟩)
    · intro hr0
      omega


lemma zero_not_mem_image_mul {S : NS} {y : ℕ} (hypos : 0 < y) (A : Finset ℕ)
    (hA : ∀ r ∈ A, 1 ≤ r) : (0 : ℕ) ∉ A.image (fun r => r * y) := by
  intro h0
  rcases Finset.mem_image.mp h0 with ⟨r, hr, hval⟩
  have hr1 := hA r hr
  have hpos : 0 < r * y := Nat.mul_pos (by omega) hypos
  omega

lemma sum_image_mul_y (S : NS) {y : ℕ} (hypos : 0 < y) (A : Finset ℕ) :
    (∑ z ∈ A.image (fun r => r * y), muS S z) = ∑ r ∈ A, muS S (r * y) := by
  apply Finset.sum_image
  intro a ha b hb hab
  exact Nat.eq_of_mul_eq_mul_right hypos hab

/-- The strict lower Apéry interval of a chain element is exactly the
preceding chain together with zero. -/
lemma belowApery_mul_y (S : NS) (hn : S.Pleft.card = 2)
    {y : ℕ} (hy : y ∈ S.Pleft) (hyne : y ≠ S.mult)
    {r : ℕ} (hr1 : 1 ≤ r) (hru : r ≤ N2General.uu S y) :
    belowApery S (r * y) =
      insert 0 ((Finset.Icc 1 (r - 1)).image (fun k => k * y)) := by
  obtain ⟨hyP, hym, hyc, hprim⟩ := N2Paper4.Pleft_eq_pair_of_card_two hn hy hyne
  have hmc : S.mult < S.conductor := N2General.mult_lt_conductor_of_Pleft_card_two hn
  have hstruct := thm_n2structure S hn hy hyne
  have hypos : 0 < y := hprim.2.1
  ext z
  constructor
  · intro hz
    have hz' := mem_belowApery.mp hz
    rcases N2General.apery_cover (S := S) hyP hym hyc hprim hmc hz'.1 with
      hz0 | hzP | ⟨k, hk1, hku, hkval⟩
    · subst z
      exact Finset.mem_insert_self _ _
    · exact False.elim ((hstruct.2.2.2 z r hzP hr1 hru) hz'.2.2)
    · subst z
      apply Finset.mem_insert_of_mem
      apply Finset.mem_image.mpr
      have hkle : k ≤ r := by
        have hle := SLe_le hz'.2.2
        by_contra hnot
        have hkr : r < k := by omega
        have hlt : r * y < k * y := Nat.mul_lt_mul_of_pos_right hkr hypos
        omega
      have hkltr : k < r := by
        by_contra hnot
        have hkeq : k = r := by omega
        exact hz'.2.1 (by rw [hkeq])
      exact ⟨k, Finset.mem_Icc.mpr ⟨hk1, by omega⟩, rfl⟩
  · intro hz
    rcases Finset.mem_insert.mp hz with hz0 | hzimage
    · subst z
      have hryS : r * y ∈ S := N2General.mul_mem_of_mem S hprim.1 r
      exact mem_belowApery.mpr ⟨
        (S.mem_apery).2 S.isApery_zero,
        by positivity, (SLe_zero_iff).2 hryS⟩
    · rcases Finset.mem_image.mp hzimage with ⟨k, hk, rfl⟩
      have hk' := Finset.mem_Icc.mp hk
      have hku : k ≤ N2General.uu S y := by omega
      have hklt : k < r := by omega
      exact mem_belowApery.mpr ⟨
        N2General.mul_y_apery (S := S) hyP hym hyc hprim hk'.1 hku,
        by
          intro heq
          have : k = r := Nat.eq_of_mul_eq_mul_right hypos heq
          omega,
        hstruct.2.1 k r hk'.1 hklt hru⟩

lemma muS_one_mul_y (S : NS) (hn : S.Pleft.card = 2)
    {y : ℕ} (hy : y ∈ S.Pleft) (hyne : y ≠ S.mult)
    (hu : 1 ≤ N2General.uu S y) : muS S y = -1 := by
  obtain ⟨hyP, hym, hyc, hprim⟩ := N2Paper4.Pleft_eq_pair_of_card_two hn hy hyne
  have hypos : 0 < y := hprim.2.1
  have hA : y ∈ S.apery := by
    simpa using N2General.mul_y_apery (S := S) hyP hym hyc hprim (r := 1) le_rfl hu
  have hb : belowApery S y = {0} := by
    simpa using belowApery_mul_y S hn hy hyne (r := 1) le_rfl hu
  rw [muS_apery_eq_neg_sum_below hA (Nat.ne_of_gt hypos), hb]
  simp [muS_zero]

lemma sum_muS_chain (S : NS) (hn : S.Pleft.card = 2)
    {y : ℕ} (hy : y ∈ S.Pleft) (hyne : y ≠ S.mult)
    {r : ℕ} (hr1 : 1 ≤ r) (hru : r ≤ N2General.uu S y) :
    (∑ k ∈ Finset.Icc 1 r, muS S (k * y)) = -1 := by
  obtain ⟨hyP, hym, hyc, hprim⟩ := N2Paper4.Pleft_eq_pair_of_card_two hn hy hyne
  have hypos : 0 < y := hprim.2.1
  induction r, hr1 using Nat.le_induction with
  | base =>
      simp [muS_one_mul_y S hn hy hyne hru]
  | succ r hr ih =>
      have hru' : r ≤ N2General.uu S y := by omega
      have hprev := ih hru'
      have hsucc2 : 2 ≤ r + 1 := by omega
      have hsuccA : (r + 1) * y ∈ S.apery :=
        N2General.mul_y_apery (S := S) hyP hym hyc hprim (by omega) hru
      have hzero : 0 ∉ (Finset.Icc 1 r).image (fun k => k * y) :=
        zero_not_mem_image_mul (S := S) hypos _ (by intro k hk; exact (Finset.mem_Icc.mp hk).1)
      have hbelow : (∑ z ∈ belowApery S ((r + 1) * y), muS S z) = 0 := by
        rw [belowApery_mul_y S hn hy hyne (r := r + 1) (by omega) hru]
        simp only [Nat.add_sub_cancel]
        rw [Finset.sum_insert hzero, muS_zero, sum_image_mul_y S hypos, hprev]
        ring
      have hmu : muS S ((r + 1) * y) = 0 := by
        rw [muS_apery_eq_neg_sum_below hsuccA (by positivity), hbelow, neg_zero]
      rw [Finset.sum_Icc_succ_top (by omega), hprev, hmu]
      ring


lemma belowApery_top (S : NS) (hn : S.Pleft.card = 2)
    {y z : ℕ} (hy : y ∈ S.Pleft) (hyne : y ≠ S.mult) (hzP : z ∈ S.Plevel S.q)
    {rz : ℕ} (hrzu : rz ≤ N2General.uu S y)
    (hinit : ∀ r : ℕ, 1 ≤ r → r ≤ N2General.uu S y →
      (SLe S (r * y) z ↔ r ≤ rz)) :
    belowApery S z = insert 0 ((Finset.Icc 1 rz).image (fun k => k * y)) := by
  obtain ⟨hyP, hym, hyc, hprim⟩ := N2Paper4.Pleft_eq_pair_of_card_two hn hy hyne
  have hmc : S.mult < S.conductor := N2General.mult_lt_conductor_of_Pleft_card_two hn
  have hstruct := thm_n2structure S hn hy hyne
  have hypos : 0 < y := hprim.2.1
  have hdis := N2General.disjoint_Mset_Plevel (S := S) hyP hym hyc hprim
  ext w
  constructor
  · intro hw
    have hw' := mem_belowApery.mp hw
    rcases N2General.apery_cover (S := S) hyP hym hyc hprim hmc hw'.1 with
      hw0 | hwP | ⟨k, hk1, hku, hkval⟩
    · subst w
      exact Finset.mem_insert_self _ _
    · have hwz : w = z := hstruct.2.2.1 w z hwP hzP hw'.2.2
      exact False.elim (hw'.2.1 hwz)
    · subst w
      apply Finset.mem_insert_of_mem
      apply Finset.mem_image.mpr
      have hkr : k ≤ rz := (hinit k hk1 hku).1 hw'.2.2
      exact ⟨k, Finset.mem_Icc.mpr ⟨hk1, hkr⟩, rfl⟩
  · intro hw
    rcases Finset.mem_insert.mp hw with hw0 | hwimage
    · subst w
      have hzS : z ∈ S := ((S.mem_Plevel).1 hzP).1
      exact mem_belowApery.mpr ⟨(S.mem_apery).2 S.isApery_zero,
        (Nat.ne_of_gt (N2General.Plevel_q_pos hzP)).symm, (SLe_zero_iff).2 hzS⟩
    · rcases Finset.mem_image.mp hwimage with ⟨k, hk, rfl⟩
      have hk' := Finset.mem_Icc.mp hk
      have hku : k ≤ N2General.uu S y := by omega
      have hkM : k * y ∈ N2General.Mset S y :=
        N2General.mem_Mset.mpr ⟨k, hk'.1, hku, rfl⟩
      exact mem_belowApery.mpr ⟨
        N2General.mul_y_apery (S := S) hyP hym hyc hprim hk'.1 hku,
        by
          intro heq
          subst z
          exact (Finset.disjoint_left.mp hdis) hkM hzP,
        (hinit k hk'.1 hku).2 hk'.2⟩

/-- Top primitives with `z-y ∈ S` have zero Möbius value; the others have
value `-1`. -/
lemma muS_top (S : NS) (hn : S.Pleft.card = 2)
    {y z : ℕ} (hy : y ∈ S.Pleft) (hyne : y ≠ S.mult) (hzP : z ∈ S.Plevel S.q) :
    muS S z = if z - y ∈ S then 0 else -1 := by
  obtain ⟨hyP, hym, hyc, hprim⟩ := N2Paper4.Pleft_eq_pair_of_card_two hn hy hyne
  have hmc : S.mult < S.conductor := N2General.mult_lt_conductor_of_Pleft_card_two hn
  have hypos : 0 < y := hprim.2.1
  have hu1 : 1 ≤ N2General.uu S y := (N2General.uu_props (S := S) hym hyc hprim).1
  obtain ⟨rz, hrzu, hinit⟩ := lem_n2initial S hprim.1 hypos (N2General.uu S y) (z := z)
  have hb := belowApery_top S hn hy hyne hzP hrzu hinit
  have hzA : z ∈ S.apery := N2General.Plevel_q_apery (S := S) hmc hzP
  have hz0 : z ≠ 0 := Nat.ne_of_gt (N2General.Plevel_q_pos hzP)
  have hzge : S.conductor ≤ z := ((S.inLevel_q_iff).1 ((S.mem_Plevel).1 hzP).2.1).1
  have hyz : y ≤ z := by omega
  have hrel : SLe S y z ↔ z - y ∈ S := by
    simpa using SLe_iff_sub_mem (S := S) hyz
  by_cases hzy : z - y ∈ S
  · have hrz1 : 1 ≤ rz := by
      have hr : SLe S (1 * y) z := by simpa using hrel.mpr hzy
      exact (hinit 1 le_rfl hu1).1 hr
    have hzero : 0 ∉ (Finset.Icc 1 rz).image (fun k => k * y) :=
      zero_not_mem_image_mul (S := S) hypos _ (by intro k hk; exact (Finset.mem_Icc.mp hk).1)
    have hsum : (∑ w ∈ belowApery S z, muS S w) = 0 := by
      rw [hb, Finset.sum_insert hzero, muS_zero, sum_image_mul_y S hypos,
        sum_muS_chain S hn hy hyne hrz1 hrzu]
      ring
    rw [muS_apery_eq_neg_sum_below hzA hz0, hsum]
    simp [hzy]
  · have hrz0 : rz = 0 := by
      by_contra hrzne
      have hrz1 : 1 ≤ rz := by omega
      have hr : SLe S (1 * y) z := (hinit 1 le_rfl hu1).2 hrz1
      exact hzy (hrel.mp (by simpa using hr))
    rw [muS_apery_eq_neg_sum_below hzA hz0, hb, hrz0]
    simp [muS_zero, hzy]

/-- The exceptional top primitives counted by `cor:n2mobius`. -/
def n2Bad (S : NS) (y : ℕ) : Finset ℕ :=
  (S.Plevel S.q).filter (fun z => z - y ∉ S)

lemma apery_erase_zero_n2 (S : NS) (hn : S.Pleft.card = 2)
    {y : ℕ} (hy : y ∈ S.Pleft) (hyne : y ≠ S.mult) :
    S.apery.erase 0 = N2General.Mset S y ∪ S.Plevel S.q := by
  obtain ⟨hyP, hym, hyc, hprim⟩ := N2Paper4.Pleft_eq_pair_of_card_two hn hy hyne
  have hmc : S.mult < S.conductor := N2General.mult_lt_conductor_of_Pleft_card_two hn
  have hypos : 0 < y := hprim.2.1
  ext z
  constructor
  · intro hz
    have hz' := Finset.mem_erase.mp hz
    have hzA := hz'.2
    rw [N2General.apery_eq_union (S := S) hyP hym hyc hprim hmc] at hzA
    rcases Finset.mem_union.mp hzA with hzM0 | hzP
    · rcases Finset.mem_union.mp hzM0 with hzM | hz0
      · exact Finset.mem_union_left _ hzM
      · simp only [Finset.mem_singleton] at hz0
        exact False.elim (hz'.1 hz0)
    · exact Finset.mem_union_right _ hzP
  · intro hz
    apply Finset.mem_erase.mpr
    rcases Finset.mem_union.mp hz with hzM | hzP
    · refine ⟨?_, ?_⟩
      · intro hz0
        subst z
        exact N2General.zero_not_mem_Mset hypos hzM
      · rw [N2General.apery_eq_union (S := S) hyP hym hyc hprim hmc]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ hzM)
    · refine ⟨Nat.ne_of_gt (N2General.Plevel_q_pos hzP), ?_⟩
      rw [N2General.apery_eq_union (S := S) hyP hym hyc hprim hmc]
      exact Finset.mem_union_right _ hzP

/-- **Corollary `cor:n2mobius`.** -/
theorem cor_n2mobius (S : NS) (hn : S.Pleft.card = 2)
    {y : ℕ} (hy : y ∈ S.Pleft) (hyne : y ≠ S.mult) :
    reducedMu S = ((n2Bad S y).card : ℤ) ∧ 0 ≤ reducedMu S := by
  obtain ⟨hyP, hym, hyc, hprim⟩ := N2Paper4.Pleft_eq_pair_of_card_two hn hy hyne
  have hypos : 0 < y := hprim.2.1
  have hu1 : 1 ≤ N2General.uu S y := (N2General.uu_props (S := S) hym hyc hprim).1
  have hdis := N2General.disjoint_Mset_Plevel (S := S) hyP hym hyc hprim
  have hchain : (∑ z ∈ N2General.Mset S y, muS S z) = -1 := by
    rw [N2General.Mset, sum_image_mul_y S hypos,
      sum_muS_chain S hn hy hyne hu1 le_rfl]
  have htop : (∑ z ∈ S.Plevel S.q, muS S z) = -((n2Bad S y).card : ℤ) := by
    calc
      (∑ z ∈ S.Plevel S.q, muS S z) =
          ∑ z ∈ S.Plevel S.q, (if z - y ∈ S then (0 : ℤ) else -1) := by
        apply Finset.sum_congr rfl
        intro z hz
        exact muS_top S hn hy hyne hz
      _ = -((n2Bad S y).card : ℤ) := by
        rw [Finset.sum_ite]
        simp [n2Bad]
  have hval : reducedMu S = ((n2Bad S y).card : ℤ) := by
    unfold reducedMu
    rw [apery_erase_zero_n2 S hn hy hyne, Finset.sum_union hdis, hchain, htop]
    ring
  exact ⟨hval, by rw [hval]; positivity⟩


lemma eq_of_SLe_of_inLevel_q {S : NS} {z w : ℕ}
    (hz : S.inLevel S.q z) (hw : S.inLevel S.q w) (h : SLe S z w) : z = w := by
  have hzge : S.conductor ≤ z := ((S.inLevel_q_iff).1 hz).1
  have hwlt : w < S.conductor + S.mult := ((S.inLevel_q_iff).1 hw).2
  rcases h with ⟨d, hdS, heq⟩
  by_cases hd0 : d = 0
  · simp [hd0] at heq
    exact heq
  · have hmd : S.mult ≤ d := S.mult_le hdS (Nat.pos_of_ne_zero hd0)
    omega

lemma levelF_ne_zero_of_apery_ne_zero {S : NS} {z : ℕ}
    (hzA : z ∈ S.apery) (hz0 : z ≠ 0) : S.levelF z ≠ 0 := by
  intro hlev
  have hzX : z ∈ S.Xlevel 0 :=
    (S.mem_Xlevel).2 ⟨hzA, (S.inLevel_iff_levelF_eq 0 z).2 hlev⟩
  exact hz0 ((S.mem_Xlevel_zero_iff).1 hzX)

lemma belowApery_eq_singleton_zero_of_all_top (S : NS)
    (hTop : ∀ z ∈ S.apery, z ≠ 0 → S.inLevel S.q z)
    {d : ℕ} (hdA : d ∈ S.apery) (hd0 : d ≠ 0) :
    belowApery S d = {0} := by
  have hdlev := hTop d hdA hd0
  ext z
  simp only [mem_belowApery, Finset.mem_singleton]
  constructor
  · rintro ⟨hzA, hzne, hzrel⟩
    by_cases hz0 : z = 0
    · exact hz0
    · have hzlev := hTop z hzA hz0
      exact False.elim (hzne (eq_of_SLe_of_inLevel_q hzlev hdlev hzrel))
  · intro hz0
    subst z
    exact ⟨(S.mem_apery).2 S.isApery_zero, hd0.symm,
      (SLe_zero_iff).2 ((S.mem_apery).1 hdA).1⟩

lemma muS_eq_neg_one_of_all_top (S : NS)
    (hTop : ∀ z ∈ S.apery, z ≠ 0 → S.inLevel S.q z)
    {d : ℕ} (hdA : d ∈ S.apery) (hd0 : d ≠ 0) : muS S d = -1 := by
  rw [muS_apery_eq_neg_sum_below hdA hd0,
    belowApery_eq_singleton_zero_of_all_top S hTop hdA hd0]
  simp [muS_zero]

lemma reducedMu_eq_mult_sub_two_of_all_top (S : NS)
    (hTop : ∀ z ∈ S.apery, z ≠ 0 → S.inLevel S.q z) :
    reducedMu S = (S.mult : ℤ) - 2 := by
  have h0 : (0 : ℕ) ∈ S.apery := (S.mem_apery).2 S.isApery_zero
  have hsum : (∑ d ∈ S.apery.erase 0, muS S d) = -((S.apery.erase 0).card : ℤ) := by
    calc
      (∑ d ∈ S.apery.erase 0, muS S d) = ∑ d ∈ S.apery.erase 0, (-1 : ℤ) := by
        apply Finset.sum_congr rfl
        intro d hd
        have hd' := Finset.mem_erase.mp hd
        exact muS_eq_neg_one_of_all_top S hTop hd'.2 hd'.1
      _ = -((S.apery.erase 0).card : ℤ) := by simp
  unfold reducedMu
  rw [hsum, Finset.card_erase_of_mem h0, S.apery_card]
  have hm2 : 2 ≤ S.mult := S.mult_ge_two
  omega

lemma q_eq_one_of_Pleft_card_zero (S : NS) (hn : S.Pleft.card = 0) : S.q = 1 := by
  have hmc : ¬ S.mult < S.conductor := by
    intro hlt
    have hm : S.mult ∈ S.Pleft := (S.mem_Pleft).2
      ⟨(S.mem_primitives).2 (N2General.mult_isPrimitive_gen S), hlt⟩
    rw [Finset.card_eq_zero.mp hn] at hm
    exact Finset.notMem_empty _ hm
  have hcm : S.conductor ≤ S.mult := le_of_not_gt hmc
  have hmc_le : S.mult ≤ S.conductor := S.mult_le S.conductor_mem S.conductor_pos
  have hceq : S.mult = S.conductor := le_antisymm hmc_le hcm
  unfold NS.q
  rw [← hceq]
  have hm := S.mult_pos
  have hlo : 1 ≤ (S.mult + S.mult - 1) / S.mult := by
    rw [Nat.le_div_iff_mul_le hm]
    omega
  have hhi : (S.mult + S.mult - 1) / S.mult < 2 := by
    rw [Nat.div_lt_iff_lt_mul hm]
    omega
  omega

lemma reducedMu_nonneg_of_Pleft_card_le_one (S : NS)
    (hn : S.Pleft.card ≤ 1) : 0 ≤ reducedMu S := by
  have hTop : ∀ z ∈ S.apery, z ≠ 0 → S.inLevel S.q z := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with hn0 | hn1
    · have hq1 : S.q = 1 := q_eq_one_of_Pleft_card_zero S hn0
      intro z hzA hz0
      have hle := S.apery_levelF_le_q hzA
      have hne := levelF_ne_zero_of_apery_ne_zero hzA hz0
      apply (S.inLevel_iff_levelF_eq S.q z).2
      omega
    · have hpos : 0 < S.Pleft.card := by omega
      have hm := N2General.mult_mem_Pleft_of_pos_card (S := S) hpos
      have hmc : S.mult < S.conductor := ((S.mem_Pleft).1 hm).2
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hn1
      have ham : a = S.mult := by
        have hm' : S.mult ∈ ({a} : Finset ℕ) := by rwa [← ha]
        have hma : S.mult = a := by simpa using hm'
        exact hma.symm
      have hPeq : S.Pleft = {S.mult} := by rw [ha, ham]
      intro z hzA hz0
      have hle := S.apery_levelF_le_q hzA
      have hne := levelF_ne_zero_of_apery_ne_zero hzA hz0
      have hlevq : S.levelF z = S.q := by
        by_contra hnq
        have hlt : S.levelF z < S.q := by omega
        have hi1 : 1 ≤ S.levelF z := by omega
        have hzero := N2General.alpha_eq_zero_single (S := S) hPeq hmc hi1 hlt
        have hX : z ∈ S.Xlevel (S.levelF z) :=
          (S.mem_Xlevel).2 ⟨hzA, S.inLevel_levelF z⟩
        have hcard : (S.Xlevel (S.levelF z)).card = 0 := by
          simpa [NS.alpha, hlt] using hzero
        rw [Finset.card_eq_zero.mp hcard] at hX
        exact Finset.notMem_empty _ hX
      exact (S.inLevel_iff_levelF_eq S.q z).2 hlevq
  rw [reducedMu_eq_mult_sub_two_of_all_top S hTop]
  have hm2 : 2 ≤ S.mult := S.mult_ge_two
  omega

/-- **Corollary `cor:c1n2`.** -/
theorem cor_c1n2 (S : NS) (hn : S.Pleft.card ≤ 2) :
    0 ≤ S.W0 + (reducedMu S : ℤ) := by
  by_cases hn2 : S.Pleft.card = 2
  · obtain ⟨y, hyne, hyP, hym, hyc, hprim⟩ := N2General.exists_second_primitive (S := S) hn2
    have hy : y ∈ S.Pleft := by rw [hyP]; simp
    have hmu := (cor_n2mobius S hn2 hy hyne).2
    have hW := N2Paper4.theorem_n2_strong S hn2
    linarith
  · have hn1 : S.Pleft.card ≤ 1 := by omega
    have hmu := reducedMu_nonneg_of_Pleft_card_le_one S hn1
    have hW := N2General.n_le_one_W0_nonneg S hn1
    linarith


lemma reducedMu_eq_mult_sub_two_of_q_one (S : NS) (hq : S.q = 1) :
    reducedMu S = (S.mult : ℤ) - 2 := by
  apply reducedMu_eq_mult_sub_two_of_all_top
  intro z hzA hz0
  have hle := S.apery_levelF_le_q hzA
  have hne := levelF_ne_zero_of_apery_ne_zero hzA hz0
  apply (S.inLevel_iff_levelF_eq S.q z).2
  omega


end
end Unitary
end Paper16
end NumericalSemigroup
