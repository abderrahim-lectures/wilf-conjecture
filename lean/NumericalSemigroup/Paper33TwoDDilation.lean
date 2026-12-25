import NumericalSemigroup.Paper33TwoDBase
import NumericalSemigroup.Paper33TwoDArith

/-!
# Lemma `lem:dilationlift` of Paper 33

For a 2D downset `Y` with `|Y| ≥ 2` and `t ≥ 2`,

  `vm(G(D_t(Y))) ≥ t² vm(G(Y)) + 2t² - 2`.

The proof lifts a matching `M` of `G(Y)` blockwise, lifts loops by the
central reflection of a `t × t` block, and uses a corner `c ≠ 0` of `Y` to
pair `B_0 \ {0}` with `B_c \ {tc + (t-1,t-1)}`.
-/

set_option linter.all false

namespace NumericalSemigroup.Paper33

open scoped BigOperators

noncomputable section

lemma quot_block (t : ℕ) (q : P2) (a b : ℕ) (ht : 0 < t)
    (ha : a < t) (hb : b < t) :
    ((t * q.1 + a) / t, (t * q.2 + b) / t) = q :=
  Prod.ext (mul_add_div_mod t q.1 a ht ha).1 (mul_add_div_mod t q.2 b ht hb).1

lemma mod1_block (t : ℕ) (q : P2) (a b : ℕ) (ht : 0 < t)
    (ha : a < t) :
    (t * q.1 + a) % t = a :=
  (mul_add_div_mod t q.1 a ht ha).2

lemma mod2_block (t : ℕ) (q : P2) (a b : ℕ) (ht : 0 < t)
    (hb : b < t) :
    (t * q.2 + b) % t = b :=
  (mul_add_div_mod t q.2 b ht hb).2

lemma block_point_mem (t : ℕ) (q : P2) (a b : ℕ) (ha : a < t) (hb : b < t) :
    (t * q.1 + a, t * q.2 + b) ∈ block t q :=
  mem_block.mpr ⟨a, b, ha, hb, rfl⟩

lemma sub_one_rem_lt {t : ℕ} (ht : 2 ≤ t) {r : ℕ} (hr : r < t) :
    t - 1 - r < t := by omega

lemma z2_mem_block (t : ℕ) (ht : 0 < t) : z2 ∈ block t z2 := by
  have h0 : 0 < t := ht
  have h := block_point_mem t z2 0 0 h0 h0
  simpa [z2] using h

/-- The dilation lifting lemma with the lifted matching built explicitly. -/
lemma dilation_lift_aux (Y : Finset P2) (hY : IsDown2 Y) (hcard : 2 ≤ Y.card)
    {t : ℕ} (ht : 2 ≤ t)
    (M : LoopyMatch Y) (hM : M.IsG) :
    ∃ M' : LoopyMatch (Dt t Y), M'.IsG ∧
      M'.S.card = M.S.card * (t * t) + 2 * (t * t) - 2 := by
  classical
  have htpos : 0 < t := by omega
  have ht1 : 1 ≤ t := by omega
  obtain ⟨c, hc⟩ := exists_corner2 Y hY hcard
  have hc_ne : c ≠ z2 := hc.2.1
  have hc_notin : c ∉ M.S := corner_not_mem_match hM hc
  have h0_notin : z2 ∉ M.S := fun h => hM z2 h rfl
  -- The three disjoint families of covered points.
  let BS : Finset P2 := M.S.biUnion (block t)
  let cornerPt : P2 := (t * c.1 + (t - 1), t * c.2 + (t - 1))
  let B0 : Finset P2 := (block t z2).erase z2
  let Bc : Finset P2 := (block t c).erase cornerPt
  let S' : Finset P2 := BS ∪ B0 ∪ Bc
  -- Membership of corners in blocks.
  have hcornerPt_mem : cornerPt ∈ block t c := by
    refine block_point_mem t c (t - 1) (t - 1) ?_ ?_
    · omega
    · omega
  have hB0_card : B0.card = t * t - 1 := by
    unfold B0
    rw [Finset.card_erase_of_mem (z2_mem_block t htpos), block_card]
  have hBc_card : Bc.card = t * t - 1 := by
    unfold Bc
    rw [Finset.card_erase_of_mem hcornerPt_mem, block_card]
  have hBS_card : BS.card = M.S.card * (t * t) := by
    unfold BS
    have hpair : ((M.S : Finset P2) : Set P2).PairwiseDisjoint (block t) := by
      intro y hy y' hy' hne
      rw [Function.onFun]
      exact block_disjoint htpos hne
    rw [Finset.card_biUnion hpair]
    calc ∑ y ∈ M.S, (block t y).card = ∑ _y ∈ M.S, (t * t) := by
          apply Finset.sum_congr rfl
          intro y hy
          exact block_card t y
      _ = M.S.card * (t * t) := by simp [Finset.sum_const, mul_comm]
  -- Disjointness of the three families.
  have hdisj_BS_B0 : Disjoint BS B0 := by
    rw [Finset.disjoint_left]
    intro z hzBS hz0
    rw [Finset.mem_biUnion] at hzBS
    rcases hzBS with ⟨y, hyS, hzy⟩
    have hz0' : z ∈ block t z2 := (Finset.mem_erase.mp hz0).2
    rw [block_mem_iff_div htpos] at hzy hz0'
    have : y = z2 := Prod.ext (hzy.1.symm.trans hz0'.1) (hzy.2.symm.trans hz0'.2)
    rw [this] at hyS
    exact h0_notin hyS
  have hdisj_BS_Bc : Disjoint BS Bc := by
    rw [Finset.disjoint_left]
    intro z hzBS hzc
    rw [Finset.mem_biUnion] at hzBS
    rcases hzBS with ⟨y, hyS, hzy⟩
    have hzc' : z ∈ block t c := (Finset.mem_erase.mp hzc).2
    rw [block_mem_iff_div htpos] at hzy hzc'
    have : y = c := Prod.ext (hzy.1.symm.trans hzc'.1) (hzy.2.symm.trans hzc'.2)
    rw [this] at hyS
    exact hc_notin hyS
  have hdisj_B0_Bc : Disjoint B0 Bc := by
    rw [Finset.disjoint_left]
    intro z hz0 hzc
    have hz0' : z ∈ block t z2 := (Finset.mem_erase.mp hz0).2
    have hzc' : z ∈ block t c := (Finset.mem_erase.mp hzc).2
    rw [block_mem_iff_div htpos] at hz0' hzc'
    exact hc_ne (Prod.ext (hzc'.1.symm.trans hz0'.1) (hzc'.2.symm.trans hz0'.2))
  have hdisj_BSB0_Bc : Disjoint (BS ∪ B0) Bc := by
    rw [Finset.disjoint_union_left]
    exact ⟨hdisj_BS_Bc, hdisj_B0_Bc⟩
  -- Explicit partner map.
  let partner : P2 → P2 := fun z =>
    if _h : z ∈ BS then
      (t * (M.partner (z.1 / t, z.2 / t)).1 + (t - 1 - z.1 % t),
       t * (M.partner (z.1 / t, z.2 / t)).2 + (t - 1 - z.2 % t))
    else if _h0 : z ∈ B0 then
      (t * c.1 + (t - 1 - z.1 % t), t * c.2 + (t - 1 - z.2 % t))
    else
      (t - 1 - z.1 % t, t - 1 - z.2 % t)
  have hpartner_BS : ∀ z ∈ BS, partner z =
      (t * (M.partner (z.1 / t, z.2 / t)).1 + (t - 1 - z.1 % t),
       t * (M.partner (z.1 / t, z.2 / t)).2 + (t - 1 - z.2 % t)) := by
    intro z hz
    simp [partner, hz]
  have hpartner_B0 : ∀ z ∈ B0, partner z =
      (t * c.1 + (t - 1 - z.1 % t), t * c.2 + (t - 1 - z.2 % t)) := by
    intro z hz
    have hnotBS : z ∉ BS := fun h => (Finset.disjoint_left.mp hdisj_BS_B0) h hz
    simp [partner, hnotBS, hz]
  have hpartner_Bc : ∀ z ∈ Bc, partner z =
      (t - 1 - z.1 % t, t - 1 - z.2 % t) := by
    intro z hz
    have hnotBS : z ∉ BS := fun h => (Finset.disjoint_left.mp hdisj_BS_Bc) h hz
    have hnotB0 : z ∉ B0 := fun h => (Finset.disjoint_left.mp hdisj_B0_Bc) h hz
    simp [partner, hnotBS, hnotB0]
  -- Basic residue bounds.
  have hrem1 : ∀ z : P2, z.1 % t < t := fun z => Nat.mod_lt _ htpos
  have hrem2 : ∀ z : P2, z.2 % t < t := fun z => Nat.mod_lt _ htpos
  -- `BS` is mapped into `BS`.
  have hmap_BS : ∀ z ∈ BS, partner z ∈ BS := by
    intro z hz
    rw [Finset.mem_biUnion] at hz
    rcases hz with ⟨y, hyS, hzy⟩
    have hq : (z.1 / t, z.2 / t) = y := by
      have := (block_mem_iff_div htpos).mp hzy
      exact Prod.ext this.1 this.2
    have hmemBlk : partner z ∈ block t (M.partner y) := by
      rw [hpartner_BS z (Finset.mem_biUnion.mpr ⟨y, hyS, hzy⟩), hq]
      exact block_point_mem t (M.partner y) (t - 1 - z.1 % t) (t - 1 - z.2 % t)
        (sub_one_rem_lt ht (hrem1 z)) (sub_one_rem_lt ht (hrem2 z))
    exact Finset.mem_biUnion.mpr ⟨M.partner y, M.hpartner y hyS, hmemBlk⟩
  -- `B0` is mapped into `Bc`.
  have hmap_B0 : ∀ z ∈ B0, partner z ∈ Bc := by
    intro z hz0
    have hz0blk : z ∈ block t z2 := (Finset.mem_erase.mp hz0).2
    have hz0neq : z ≠ z2 := (Finset.mem_erase.mp hz0).1
    have hq : (z.1 / t, z.2 / t) = z2 := by
      have := (block_mem_iff_div htpos).mp hz0blk
      exact Prod.ext this.1 this.2
    rw [Finset.mem_erase]
    constructor
    · -- partner z ≠ cornerPt
      intro heq
      rw [hpartner_B0 z hz0] at heq
      have h1 : t * c.1 + (t - 1 - z.1 % t) = t * c.1 + (t - 1) := by
        have := congrArg Prod.fst heq
        simpa [cornerPt] using this
      have h2 : t * c.2 + (t - 1 - z.2 % t) = t * c.2 + (t - 1) := by
        have := congrArg Prod.snd heq
        simpa [cornerPt] using this
      have hz1r : z.1 % t = 0 := by
        have := Nat.add_left_cancel h1
        omega
      have hz2r : z.2 % t = 0 := by
        have := Nat.add_left_cancel h2
        omega
      have hz1div : z.1 / t = 0 := by
        rw [show z.1 / t = z2.1 from congrArg Prod.fst hq]; rfl
      have hz2div : z.2 / t = 0 := by
        rw [show z.2 / t = z2.2 from congrArg Prod.snd hq]; rfl
      have hz1eq : z.1 = 0 := by
        have := Nat.div_add_mod z.1 t
        rw [hz1div, hz1r] at this; simpa using this.symm
      have hz2eq : z.2 = 0 := by
        have := Nat.div_add_mod z.2 t
        rw [hz2div, hz2r] at this; simpa using this.symm
      exact hz0neq (eq_z2_of_coords hz1eq hz2eq)
    · -- partner z ∈ block t c
      rw [hpartner_B0 z hz0]
      exact block_point_mem t c (t - 1 - z.1 % t) (t - 1 - z.2 % t)
        (sub_one_rem_lt ht (hrem1 z)) (sub_one_rem_lt ht (hrem2 z))
  -- `Bc` is mapped into `B0`.
  have hmap_Bc : ∀ z ∈ Bc, partner z ∈ B0 := by
    intro z hzc
    have hzcblk : z ∈ block t c := (Finset.mem_erase.mp hzc).2
    have hzcneq : z ≠ cornerPt := (Finset.mem_erase.mp hzc).1
    have hq : (z.1 / t, z.2 / t) = c := by
      have := (block_mem_iff_div htpos).mp hzcblk
      exact Prod.ext this.1 this.2
    rw [Finset.mem_erase]
    constructor
    · intro heq
      rw [hpartner_Bc z hzc] at heq
      have hz1r : z.1 % t = t - 1 := by
        have h1 : t - 1 - z.1 % t = 0 := by
          have := congrArg Prod.fst heq
          simpa [z2] using this
        have hr := hrem1 z
        omega
      have hz2r : z.2 % t = t - 1 := by
        have h2 : t - 1 - z.2 % t = 0 := by
          have := congrArg Prod.snd heq
          simpa [z2] using this
        have hr := hrem2 z
        omega
      have hzeq : z = cornerPt := by
        apply Prod.ext
        · have hd := hq
          have hd1 : z.1 / t = c.1 := congrArg Prod.fst hd
          have := Nat.div_add_mod z.1 t
          rw [hd1, hz1r] at this
          simpa [cornerPt] using this.symm
        · have hd := hq
          have hd2 : z.2 / t = c.2 := congrArg Prod.snd hd
          have := Nat.div_add_mod z.2 t
          rw [hd2, hz2r] at this
          simpa [cornerPt] using this.symm
      exact hzcneq hzeq
    · rw [hpartner_Bc z hzc]
      have hmem : (t - 1 - z.1 % t, t - 1 - z.2 % t) ∈ block t z2 := by
        have := block_point_mem t z2 (t - 1 - z.1 % t) (t - 1 - z.2 % t)
          (sub_one_rem_lt ht (hrem1 z)) (sub_one_rem_lt ht (hrem2 z))
        simpa [z2] using this
      exact hmem
  -- `S'` maps into `S'`.
  have hmap_S' : ∀ z ∈ S', partner z ∈ S' := by
    intro z hz
    rw [show S' = BS ∪ B0 ∪ Bc from rfl] at hz ⊢
    rw [Finset.mem_union] at hz
    rcases hz with hz12 | hz3
    · rw [Finset.mem_union] at hz12
      rcases hz12 with hzBS | hz0
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hmap_BS z hzBS))
      · exact Finset.mem_union_right _ (hmap_B0 z hz0)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hmap_Bc z hz3))
  -- Involution.
  have hinv : ∀ z ∈ S', partner (partner z) = z := by
    intro z hz
    rw [show S' = BS ∪ B0 ∪ Bc from rfl] at hz
    rw [Finset.mem_union] at hz
    rcases hz with hz12 | hz3
    · rw [Finset.mem_union] at hz12
      rcases hz12 with hzBS | hz0
      · -- Case z ∈ BS.
        rw [Finset.mem_biUnion] at hzBS
        rcases hzBS with ⟨y, hyS, hzy⟩
        have hq : (z.1 / t, z.2 / t) = y := by
          have := (block_mem_iff_div htpos).mp hzy
          exact Prod.ext this.1 this.2
        have hzBS' : z ∈ BS := Finset.mem_biUnion.mpr ⟨y, hyS, hzy⟩
        have hpS : M.partner y ∈ M.S := M.hpartner y hyS
        have hp_inv : M.partner (M.partner y) = y := M.hinvol y hyS
        -- compute the first partner
        have hz1 : partner z =
            (t * (M.partner y).1 + (t - 1 - z.1 % t),
             t * (M.partner y).2 + (t - 1 - z.2 % t)) := by
          rw [hpartner_BS z hzBS', hq]
        have hp_mem_BS : partner z ∈ BS := hmap_BS z hzBS'
        have hp_quot : ((partner z).1 / t, (partner z).2 / t) = M.partner y := by
          rw [hz1]
          exact quot_block t (M.partner y) (t - 1 - z.1 % t) (t - 1 - z.2 % t)
            htpos (sub_one_rem_lt ht (hrem1 z)) (sub_one_rem_lt ht (hrem2 z))
        have hp_mod1 : (partner z).1 % t = t - 1 - z.1 % t := by
          rw [hz1]
          exact mod1_block t (M.partner y) (t - 1 - z.1 % t) (t - 1 - z.2 % t)
            htpos (sub_one_rem_lt ht (hrem1 z))
        have hp_mod2 : (partner z).2 % t = t - 1 - z.2 % t := by
          rw [hz1]
          exact mod2_block t (M.partner y) (t - 1 - z.1 % t) (t - 1 - z.2 % t)
            htpos (sub_one_rem_lt ht (hrem2 z))
        rw [hpartner_BS (partner z) hp_mem_BS, hp_quot, hp_inv, hp_mod1, hp_mod2]
        apply Prod.ext
        · have hz_eq : z.1 = t * y.1 + z.1 % t := by
            have := Nat.div_add_mod z.1 t
            rw [show z.1 / t = y.1 from congrArg Prod.fst hq] at this
            exact this.symm
          have hr := hrem1 z
          omega
        · have hz_eq : z.2 = t * y.2 + z.2 % t := by
            have := Nat.div_add_mod z.2 t
            rw [show z.2 / t = y.2 from congrArg Prod.snd hq] at this
            exact this.symm
          have hr := hrem2 z
          omega
      · -- Case z ∈ B0.
        have hz0blk : z ∈ block t z2 := (Finset.mem_erase.mp hz0).2
        have hq0 : (z.1 / t, z.2 / t) = z2 := by
          have := (block_mem_iff_div htpos).mp hz0blk
          exact Prod.ext this.1 this.2
        have hz1 : partner z =
            (t * c.1 + (t - 1 - z.1 % t), t * c.2 + (t - 1 - z.2 % t)) :=
          hpartner_B0 z hz0
        have hp_mem_Bc : partner z ∈ Bc := hmap_B0 z hz0
        have hp_quot : ((partner z).1 / t, (partner z).2 / t) = c := by
          rw [hz1]
          exact quot_block t c (t - 1 - z.1 % t) (t - 1 - z.2 % t)
            htpos (sub_one_rem_lt ht (hrem1 z)) (sub_one_rem_lt ht (hrem2 z))
        have hp_mod1 : (partner z).1 % t = t - 1 - z.1 % t := by
          rw [hz1]
          exact mod1_block t c (t - 1 - z.1 % t) (t - 1 - z.2 % t)
            htpos (sub_one_rem_lt ht (hrem1 z))
        have hp_mod2 : (partner z).2 % t = t - 1 - z.2 % t := by
          rw [hz1]
          exact mod2_block t c (t - 1 - z.1 % t) (t - 1 - z.2 % t)
            htpos (sub_one_rem_lt ht (hrem2 z))
        rw [hpartner_Bc (partner z) hp_mem_Bc, hp_mod1, hp_mod2]
        apply Prod.ext
        · have hz_eq : z.1 = z.1 % t := by
            have := Nat.div_add_mod z.1 t
            rw [show z.1 / t = 0 from congrArg Prod.fst hq0] at this
            simpa using this.symm
          have hr := hrem1 z
          omega
        · have hz_eq : z.2 = z.2 % t := by
            have := Nat.div_add_mod z.2 t
            rw [show z.2 / t = 0 from congrArg Prod.snd hq0] at this
            simpa using this.symm
          have hr := hrem2 z
          omega
    · -- Case z ∈ Bc.
      have hzcblk : z ∈ block t c := (Finset.mem_erase.mp hz3).2
      have hqc : (z.1 / t, z.2 / t) = c := by
        have := (block_mem_iff_div htpos).mp hzcblk
        exact Prod.ext this.1 this.2
      have hz1 : partner z = (t - 1 - z.1 % t, t - 1 - z.2 % t) :=
        hpartner_Bc z hz3
      have hp_mem_B0 : partner z ∈ B0 := hmap_Bc z hz3
      have hp_small1 : (partner z).1 = t - 1 - z.1 % t := by rw [hz1]
      have hp_small2 : (partner z).2 = t - 1 - z.2 % t := by rw [hz1]
      have hp_div : ((partner z).1 / t, (partner z).2 / t) = z2 := by
        rw [hp_small1, hp_small2]
        have h1 : (t - 1 - z.1 % t) / t = 0 :=
          Nat.div_eq_of_lt (sub_one_rem_lt ht (hrem1 z))
        have h2 : (t - 1 - z.2 % t) / t = 0 :=
          Nat.div_eq_of_lt (sub_one_rem_lt ht (hrem2 z))
        rw [h1, h2]; rfl
      have hp_mod1 : (partner z).1 % t = t - 1 - z.1 % t := by
        rw [hp_small1]
        exact Nat.mod_eq_of_lt (sub_one_rem_lt ht (hrem1 z))
      have hp_mod2 : (partner z).2 % t = t - 1 - z.2 % t := by
        rw [hp_small2]
        exact Nat.mod_eq_of_lt (sub_one_rem_lt ht (hrem2 z))
      rw [hpartner_B0 (partner z) hp_mem_B0, hp_mod1, hp_mod2]
      apply Prod.ext
      · have hz_eq : z.1 = t * c.1 + z.1 % t := by
          have := Nat.div_add_mod z.1 t
          rw [show z.1 / t = c.1 from congrArg Prod.fst hqc] at this
          exact this.symm
        have hr := hrem1 z
        omega
      · have hz_eq : z.2 = t * c.2 + z.2 % t := by
          have := Nat.div_add_mod z.2 t
          rw [show z.2 / t = c.2 from congrArg Prod.snd hqc] at this
          exact this.symm
        have hr := hrem2 z
        omega
  -- Sum condition: `z + partner z ∈ D_t(Y)`.
  have hsumD : ∀ z ∈ S', z + partner z ∈ Dt t Y := by
    intro z hz
    have hzS' := hz
    rw [show S' = BS ∪ B0 ∪ Bc from rfl] at hz
    rw [Finset.mem_union] at hz
    rw [mem_Dt_iff htpos]
    rcases hz with hz12 | hz3
    · rw [Finset.mem_union] at hz12
      rcases hz12 with hzBS | hz0
      · -- z ∈ BS
        rw [Finset.mem_biUnion] at hzBS
        rcases hzBS with ⟨y, hyS, hzy⟩
        have hq : (z.1 / t, z.2 / t) = y := by
          have := (block_mem_iff_div htpos).mp hzy
          exact Prod.ext this.1 this.2
        have hzBS' : z ∈ BS := Finset.mem_biUnion.mpr ⟨y, hyS, hzy⟩
        have hz1 : partner z =
            (t * (M.partner y).1 + (t - 1 - z.1 % t),
             t * (M.partner y).2 + (t - 1 - z.2 % t)) := by
          rw [hpartner_BS z hzBS', hq]
        have hsumY : y + M.partner y ∈ Y := M.hsum y hyS
        have hsum_eq : z + partner z =
            (t * (y + M.partner y).1 + (t - 1),
             t * (y + M.partner y).2 + (t - 1)) := by
          rw [hz1]
          apply Prod.ext
          · have hz_eq : z.1 = t * y.1 + z.1 % t := by
              have := Nat.div_add_mod z.1 t
              rw [show z.1 / t = y.1 from congrArg Prod.fst hq] at this
              exact this.symm
            have hmul : t * ((y + M.partner y).1) =
                t * y.1 + t * (M.partner y).1 := by
              rw [show (y + M.partner y).1 = y.1 + (M.partner y).1 from rfl,
                  Nat.mul_add]
            have hr := hrem1 z
            show z.1 + (t * (M.partner y).1 + (t - 1 - z.1 % t)) =
              t * ((y + M.partner y).1) + (t - 1)
            rw [hmul]
            omega
          · have hz_eq : z.2 = t * y.2 + z.2 % t := by
              have := Nat.div_add_mod z.2 t
              rw [show z.2 / t = y.2 from congrArg Prod.snd hq] at this
              exact this.symm
            have hmul : t * ((y + M.partner y).2) =
                t * y.2 + t * (M.partner y).2 := by
              rw [show (y + M.partner y).2 = y.2 + (M.partner y).2 from rfl,
                  Nat.mul_add]
            have hr := hrem2 z
            show z.2 + (t * (M.partner y).2 + (t - 1 - z.2 % t)) =
              t * ((y + M.partner y).2) + (t - 1)
            rw [hmul]
            omega
        rw [hsum_eq]
        have hqsum : (( (t * (y + M.partner y).1 + (t - 1)) / t,
                        (t * (y + M.partner y).2 + (t - 1)) / t)) =
            (y + M.partner y) := by
          exact quot_block t (y + M.partner y) (t - 1) (t - 1) htpos
            (by omega) (by omega)
        rw [hqsum]
        exact hsumY
      · -- z ∈ B0
        have hq0 : (z.1 / t, z.2 / t) = z2 := by
          have := (block_mem_iff_div htpos).mp (Finset.mem_erase.mp hz0).2
          exact Prod.ext this.1 this.2
        have hz1 : partner z =
            (t * c.1 + (t - 1 - z.1 % t), t * c.2 + (t - 1 - z.2 % t)) :=
          hpartner_B0 z hz0
        have hsum_eq : z + partner z = cornerPt := by
          rw [hz1]
          apply Prod.ext
          · have hz_eq : z.1 = z.1 % t := by
              have := Nat.div_add_mod z.1 t
              rw [show z.1 / t = 0 from congrArg Prod.fst hq0] at this
              simpa using this.symm
            have hr := hrem1 z
            show z.1 + (t * c.1 + (t - 1 - z.1 % t)) = t * c.1 + (t - 1)
            omega
          · have hz_eq : z.2 = z.2 % t := by
              have := Nat.div_add_mod z.2 t
              rw [show z.2 / t = 0 from congrArg Prod.snd hq0] at this
              simpa using this.symm
            have hr := hrem2 z
            show z.2 + (t * c.2 + (t - 1 - z.2 % t)) = t * c.2 + (t - 1)
            omega
        rw [hsum_eq]
        have hcorner_quot : ((cornerPt.1 / t, cornerPt.2 / t) = c) := by
          unfold cornerPt
          exact quot_block t c (t - 1) (t - 1) htpos (by omega) (by omega)
        rw [hcorner_quot]
        exact hc.1
    · -- z ∈ Bc
      have hqc : (z.1 / t, z.2 / t) = c := by
        have := (block_mem_iff_div htpos).mp (Finset.mem_erase.mp hz3).2
        exact Prod.ext this.1 this.2
      have hz1 : partner z = (t - 1 - z.1 % t, t - 1 - z.2 % t) :=
        hpartner_Bc z hz3
      have hsum_eq : z + partner z = cornerPt := by
        rw [hz1]
        apply Prod.ext
        · have hz_eq : z.1 = t * c.1 + z.1 % t := by
            have := Nat.div_add_mod z.1 t
            rw [show z.1 / t = c.1 from congrArg Prod.fst hqc] at this
            exact this.symm
          have hr := hrem1 z
          show z.1 + (t - 1 - z.1 % t) = t * c.1 + (t - 1)
          omega
        · have hz_eq : z.2 = t * c.2 + z.2 % t := by
            have := Nat.div_add_mod z.2 t
            rw [show z.2 / t = c.2 from congrArg Prod.snd hqc] at this
            exact this.symm
          have hr := hrem2 z
          show z.2 + (t - 1 - z.2 % t) = t * c.2 + (t - 1)
          omega
      rw [hsum_eq]
      have hcorner_quot : ((cornerPt.1 / t, cornerPt.2 / t) = c) := by
        unfold cornerPt
        exact quot_block t c (t - 1) (t - 1) htpos (by omega) (by omega)
      rw [hcorner_quot]
      exact hc.1
  -- Membership in `D_t(Y)`.
  have hmemD : ∀ z ∈ S', z ∈ Dt t Y := by
    intro z hz
    rw [show S' = BS ∪ B0 ∪ Bc from rfl] at hz
    rw [Finset.mem_union] at hz
    rw [mem_Dt_iff htpos]
    rcases hz with hz12 | hz3
    · rw [Finset.mem_union] at hz12
      rcases hz12 with hzBS | hz0
      · rw [Finset.mem_biUnion] at hzBS
        rcases hzBS with ⟨y, hyS, hzy⟩
        have hq : (z.1 / t, z.2 / t) = y := by
          have := (block_mem_iff_div htpos).mp hzy
          exact Prod.ext this.1 this.2
        rw [hq]
        exact M.hS y hyS
      · have hq0 : (z.1 / t, z.2 / t) = z2 := by
          have := (block_mem_iff_div htpos).mp (Finset.mem_erase.mp hz0).2
          exact Prod.ext this.1 this.2
        rw [hq0]
        exact hY.1
    · have hqc : (z.1 / t, z.2 / t) = c := by
        have := (block_mem_iff_div htpos).mp (Finset.mem_erase.mp hz3).2
        exact Prod.ext this.1 this.2
      rw [hqc]
      exact hc.1
  -- Nonzero property for `G(D_t(Y))`.
  have hne0 : ∀ z ∈ S', z ≠ z2 := by
    intro z hz
    rw [show S' = BS ∪ B0 ∪ Bc from rfl] at hz
    rw [Finset.mem_union] at hz
    rcases hz with hz12 | hz3
    · rw [Finset.mem_union] at hz12
      rcases hz12 with hzBS | hz0
      · intro hzero
        rw [Finset.mem_biUnion] at hzBS
        rcases hzBS with ⟨y, hyS, hzy⟩
        have hq : (z.1 / t, z.2 / t) = y := by
          have := (block_mem_iff_div htpos).mp hzy
          exact Prod.ext this.1 this.2
        have hzeroq : (z.1 / t, z.2 / t) = z2 := by
          rw [hzero]; simp [z2]
        rw [hzeroq] at hq
        exact hM y hyS hq.symm
      · intro hzero
        exact (Finset.mem_erase.mp hz0).1 hzero
    · intro hzero
      have hzcblk : z ∈ block t c := (Finset.mem_erase.mp hz3).2
      have hq : (z.1 / t, z.2 / t) = c := by
        have := (block_mem_iff_div htpos).mp hzcblk
        exact Prod.ext this.1 this.2
      have hzeroq : (z.1 / t, z.2 / t) = z2 := by
        rw [hzero]; simp [z2]
      rw [hzeroq] at hq
      exact hc_ne hq.symm
  -- Construct the lifted matching.
  let M' : LoopyMatch (Dt t Y) := {
    S := S'
    partner := partner
    hS := hmemD
    hpartner := hmap_S'
    hinvol := hinv
    hsum := hsumD }
  refine ⟨M', hne0, ?_⟩
  -- Cardinality count.
  have hcardS' : S'.card = (BS.card + B0.card) + Bc.card := by
    unfold S'
    rw [Finset.card_union_of_disjoint hdisj_BSB0_Bc,
        Finset.card_union_of_disjoint hdisj_BS_B0]
  rw [show M'.S = S' from rfl, hcardS', hBS_card, hB0_card, hBc_card]
  set T : ℕ := t * t with hT
  have hTpos : 0 < T := by
    rw [hT]; exact Nat.mul_pos htpos htpos
  have hT2 : 2 ≤ T := by
    rw [hT]; nlinarith
  set A : ℕ := M.S.card * T with hA
  have hcomm : M.S.card * T = T * M.S.card := Nat.mul_comm _ _
  omega

/-- Paper 33, Lemma `lem:dilationlift`: for a 2D downset `Y` with `|Y| ≥ 2`
and `t ≥ 2`, `vm(G(D_t(Y))) ≥ t² vm(G(Y)) + 2t² - 2`. -/
theorem lem_dilationlift (Y : Finset P2) (hY : IsDown2 Y) (hcard : 2 ≤ Y.card)
    {t : ℕ} (ht : 2 ≤ t) :
    vmG (Dt t Y) ≥ t * t * vmG Y + 2 * (t * t) - 2 := by
  obtain ⟨M, hM, hMc⟩ := exists_vmG_matching Y
  obtain ⟨M', hM'G, hM'c⟩ := dilation_lift_aux Y hY hcard ht M hM
  have hle := le_vmG (M := M') hM'G
  rw [hM'c, hMc] at hle
  rw [Nat.mul_comm (t * t) (vmG Y)]
  exact hle

end

end NumericalSemigroup.Paper33
