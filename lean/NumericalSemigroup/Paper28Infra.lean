import NumericalSemigroup.AperyCertificate
open NumericalSemigroup NumericalSemigroup.AperyCertificate

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false

namespace M15

/-! ### Kernel-cheap bitmask summation -/

def setBit (mask x : ℕ) : ℕ := mask ||| (1 <<< x)

lemma testBit_shiftLeft_one (x y : ℕ) : (1 <<< x).testBit y = decide (x = y) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

lemma testBit_setBit (mask x y : ℕ) :
    (setBit mask x).testBit y = (decide (x = y) || mask.testBit y) := by
  unfold setBit
  rw [Nat.testBit_or, testBit_shiftLeft_one]
  exact Bool.or_comm _ _

abbrev okPair (B y z : ℕ) : Prop := 0 < y ∧ 0 < z ∧ y + z < B

def pairBits (B y : ℕ) : List ℕ → ℕ → ℕ
  | [], acc => acc
  | z :: t, acc =>
      pairBits B y t (if okPair B y z then setBit acc (y + z) else acc)

lemma pairBits_spec (B y : ℕ) (L : List ℕ) :
    ∀ (acc x : ℕ),
      (pairBits B y L acc).testBit x =
        (decide (∃ z ∈ L, 0 < y ∧ 0 < z ∧ y + z < B ∧ y + z = x) || acc.testBit x) := by
  induction L with
  | nil =>
      intro acc x
      simp [pairBits]
  | cons z t ih =>
      intro acc x
      unfold pairBits
      rw [ih]
      by_cases hc : okPair B y z
      · have hcd : 0 < y ∧ 0 < z ∧ y + z < B := hc
        have hif : (if okPair B y z then setBit acc (y + z) else acc) = setBit acc (y + z) := by
          simp [hc]
        rw [hif, testBit_setBit]
        by_cases hx : y + z = x
        · subst hx
          have hex : ∃ z' ∈ z :: t, 0 < y ∧ 0 < z' ∧ y + z' < B ∧ y + z' = y + z := by
            exact ⟨z, List.mem_cons_self .., hcd.1, hcd.2.1, hcd.2.2, rfl⟩
          have hd : decide (∃ z' ∈ z :: t, 0 < y ∧ 0 < z' ∧ y + z' < B ∧ y + z' = y + z) = true :=
            decide_eq_true hex
          rw [hd]
          simp
        · have hexiff : (∃ z' ∈ z :: t, 0 < y ∧ 0 < z' ∧ y + z' < B ∧ y + z' = x)
              ↔ (∃ z' ∈ t, 0 < y ∧ 0 < z' ∧ y + z' < B ∧ y + z' = x) := by
            constructor
            · rintro ⟨z', hz', hy, hzp, hlt, heq⟩
              rcases List.mem_cons.mp hz' with rfl | hmem
              · exact False.elim (hx heq)
              · exact ⟨z', hmem, hy, hzp, hlt, heq⟩
            · rintro ⟨z', hz', hy, hzp, hlt, heq⟩
              exact ⟨z', List.mem_cons_of_mem z hz', hy, hzp, hlt, heq⟩
          by_cases ht : ∃ z' ∈ t, 0 < y ∧ 0 < z' ∧ y + z' < B ∧ y + z' = x
          · have h' : ∃ z' ∈ z :: t, 0 < y ∧ 0 < z' ∧ y + z' < B ∧ y + z' = x := hexiff.mpr ht
            have hd' : decide (∃ z' ∈ z :: t, 0 < y ∧ 0 < z' ∧ y + z' < B ∧ y + z' = x) = true := decide_eq_true h'
            have hdt : decide (∃ z' ∈ t, 0 < y ∧ 0 < z' ∧ y + z' < B ∧ y + z' = x) = true := decide_eq_true ht
            rw [hd', hdt]
            simp [hx]
          · have h' : ¬ ∃ z' ∈ z :: t, 0 < y ∧ 0 < z' ∧ y + z' < B ∧ y + z' = x := fun hh => ht (hexiff.mp hh)
            have hd' : decide (∃ z' ∈ z :: t, 0 < y ∧ 0 < z' ∧ y + z' < B ∧ y + z' = x) = false := decide_eq_false h'
            have hdt : decide (∃ z' ∈ t, 0 < y ∧ 0 < z' ∧ y + z' < B ∧ y + z' = x) = false := decide_eq_false ht
            rw [hd', hdt]
            simp [hx]
      · have hc' : ¬ (0 < y ∧ 0 < z ∧ y + z < B) := hc
        have hif : (if okPair B y z then setBit acc (y + z) else acc) = acc := by
          simp [hc]
        rw [hif]
        have hexiff : (∃ z' ∈ z :: t, 0 < y ∧ 0 < z' ∧ y + z' < B ∧ y + z' = x)
              ↔ (∃ z' ∈ t, 0 < y ∧ 0 < z' ∧ y + z' < B ∧ y + z' = x) := by
          constructor
          · rintro ⟨z', hz', hy, hzp, hlt, heq⟩
            rcases List.mem_cons.mp hz' with rfl | hmem
            · exact False.elim (hc' ⟨hy, hzp, hlt⟩)
            · exact ⟨z', hmem, hy, hzp, hlt, heq⟩
          · rintro ⟨z', hz', hy, hzp, hlt, heq⟩
            exact ⟨z', List.mem_cons_of_mem z hz', hy, hzp, hlt, heq⟩
        by_cases ht : ∃ z' ∈ t, 0 < y ∧ 0 < z' ∧ y + z' < B ∧ y + z' = x
        · have h' : ∃ z' ∈ z :: t, 0 < y ∧ 0 < z' ∧ y + z' < B ∧ y + z' = x := hexiff.mpr ht
          have hd' : decide (∃ z' ∈ z :: t, 0 < y ∧ 0 < z' ∧ y + z' < B ∧ y + z' = x) = true := decide_eq_true h'
          have hdt : decide (∃ z' ∈ t, 0 < y ∧ 0 < z' ∧ y + z' < B ∧ y + z' = x) = true := decide_eq_true ht
          rw [hd', hdt]
        · have h' : ¬ ∃ z' ∈ z :: t, 0 < y ∧ 0 < z' ∧ y + z' < B ∧ y + z' = x := fun hh => ht (hexiff.mp hh)
          have hd' : decide (∃ z' ∈ z :: t, 0 < y ∧ 0 < z' ∧ y + z' < B ∧ y + z' = x) = false := decide_eq_false h'
          have hdt : decide (∃ z' ∈ t, 0 < y ∧ 0 < z' ∧ y + z' < B ∧ y + z' = x) = false := decide_eq_false ht
          rw [hd', hdt]

def sumMaskAux (B : ℕ) (all : List ℕ) : List ℕ → ℕ → ℕ
  | [], acc => acc
  | y :: t, acc => sumMaskAux B all t (pairBits B y all acc)

def sumMaskBounded (B : ℕ) (L : List ℕ) : ℕ := sumMaskAux B L L 0

lemma sumMaskAux_spec (B : ℕ) (all : List ℕ) :
    ∀ (ys : List ℕ) (acc x : ℕ),
      (sumMaskAux B all ys acc).testBit x =
        (decide (∃ y ∈ ys, ∃ z ∈ all, 0 < y ∧ 0 < z ∧ y + z < B ∧ y + z = x)
          || acc.testBit x) := by
  intro ys
  induction ys with
  | nil =>
      intro acc x
      simp [sumMaskAux]
  | cons y t ih =>
      intro acc x
      unfold sumMaskAux
      rw [ih, pairBits_spec]
      by_cases hy : ∃ z ∈ all, 0 < y ∧ 0 < z ∧ y + z < B ∧ y + z = x
      · have hE : ∃ y' ∈ y :: t, ∃ z ∈ all, 0 < y' ∧ 0 < z ∧ y' + z < B ∧ y' + z = x :=
          ⟨y, List.mem_cons_self .., hy⟩
        rw [decide_eq_true hE, decide_eq_true hy]
        simp
      · by_cases ht : ∃ y' ∈ t, ∃ z ∈ all, 0 < y' ∧ 0 < z ∧ y' + z < B ∧ y' + z = x
        · have hE : ∃ y' ∈ y :: t, ∃ z ∈ all, 0 < y' ∧ 0 < z ∧ y' + z < B ∧ y' + z = x :=
            ⟨ht.choose, List.mem_cons_of_mem y ht.choose_spec.1, ht.choose_spec.2⟩
          rw [decide_eq_false hy, decide_eq_true hE, decide_eq_true ht]
          simp
        · have hE : ¬ ∃ y' ∈ y :: t, ∃ z ∈ all, 0 < y' ∧ 0 < z ∧ y' + z < B ∧ y' + z = x := by
            rintro ⟨y', hy', hrest⟩
            rcases List.mem_cons.mp hy' with rfl | hmem
            · exact hy hrest
            · exact ht ⟨y', hmem, hrest⟩
          rw [decide_eq_false hy, decide_eq_false ht, decide_eq_false hE]
          simp

lemma sumMaskBounded_spec (B : ℕ) (L : List ℕ) (x : ℕ) :
    (sumMaskBounded B L).testBit x =
      decide (∃ y ∈ L, ∃ z ∈ L, 0 < y ∧ 0 < z ∧ y + z < B ∧ y + z = x) := by
  unfold sumMaskBounded
  rw [sumMaskAux_spec]
  simp

/-! ### Apéry-table bridges -/

def memWB (w : List ℕ) (m x : ℕ) : Bool := w.getD (x % m) 0 ≤ x

lemma mem_L_iff_memWB {S : NS} {w : List ℕ}
    (ht : IsAperyTable S (fun r => w.getD r 0)) {m C : ℕ}
    (hm : S.mult = m) (hc : S.conductor = C) (x : ℕ) :
    x ∈ S.L ↔ x < C ∧ memWB w m x = true := by
  rw [NS.mem_L]
  constructor
  · rintro ⟨hxS, hxlt⟩
    have h := (mem_iff_table ht x).mp hxS
    rw [hm] at h
    refine ⟨?_, by simpa [memWB] using h⟩
    rw [hc] at hxlt
    exact hxlt
  · rintro ⟨hxlt, hmem⟩
    have hmem' : w.getD (x % m) 0 ≤ x := by simpa [memWB] using hmem
    have hxS : x ∈ S := by
      apply (mem_iff_table ht x).mpr
      rw [hm]
      exact hmem'
    refine ⟨hxS, ?_⟩
    rw [hc]
    exact hxlt

lemma L_eq_list_of_card {S : NS} {w : List ℕ}
    (ht : IsAperyTable S (fun r => w.getD r 0)) {m C : ℕ}
    (hm : S.mult = m) (hc : S.conductor = C)
    (L : List ℕ) (hnd : L.Nodup)
    (hsub : ∀ x ∈ L, x < C ∧ memWB w m x = true)
    (hcard : L.length = S.L.card) : L.toFinset = S.L := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    rw [List.mem_toFinset] at hx
    have h := hsub x hx
    exact (mem_L_iff_memWB ht hm hc x).mpr h
  · rw [List.toFinset_card_of_nodup hnd, hcard]

lemma primitive_iff_not_sum_L (S : NS) {x : ℕ} (hxL : x ∈ S.L) :
    x ∈ S.primitives ↔
      0 < x ∧ ¬ ∃ y ∈ S.L, ∃ z ∈ S.L, 0 < y ∧ 0 < z ∧ y + z = x := by
  rw [NS.mem_primitives]
  have hxS : x ∈ S := (S.mem_L.mp hxL).1
  have hxc : x < S.conductor := (S.mem_L.mp hxL).2
  constructor
  · intro hp
    refine ⟨hp.2.1, ?_⟩
    rintro ⟨y, hyL, z, hzL, hypos, hzpos, hsum⟩
    have hyS := (S.mem_L.mp hyL).1
    have hzS := (S.mem_L.mp hzL).1
    exact hp.2.2 y z hyS hzS hypos hzpos hsum.symm
  · rintro ⟨hpos, hno⟩
    refine ⟨hxS, hpos, ?_⟩
    intro y z hyS hzS hypos hzpos hsum
    have hyc : y < S.conductor := by
      have hylt : y < x := by omega
      exact lt_trans hylt hxc
    have hzc : z < S.conductor := by
      have hzlt : z < x := by omega
      exact lt_trans hzlt hxc
    have hyL : y ∈ S.L := S.mem_L.mpr ⟨hyS, hyc⟩
    have hzL : z ∈ S.L := S.mem_L.mpr ⟨hzS, hzc⟩
    exact hno ⟨y, hyL, z, hzL, hypos, hzpos, hsum.symm⟩

lemma dq_eq_sumL (S : NS) :
    S.dq = ((Finset.Ico S.conductor (S.conductor + S.mult)).filter
      (fun x => ∃ y ∈ S.L, ∃ z ∈ S.L, 0 < y ∧ 0 < z ∧ y + z = x)).card := by
  classical
  have hDq : S.Dq = (S.levelFinset S.q).filter (fun x => x ∉ S.primitives) := by
    unfold NS.Dq; rfl
  rw [show S.dq = S.Dq.card from rfl, hDq, NS.levelFinset_q_eq]
  have hpred : ∀ x ∈ Finset.Ico S.conductor (S.conductor + S.mult),
      (x ∉ S.primitives) ↔
        ∃ y ∈ S.L, ∃ z ∈ S.L, 0 < y ∧ 0 < z ∧ y + z = x := by
    intro x hx
    have hxS : x ∈ S := S.mem_of_conductor_le (Finset.mem_Ico.mp hx).1
    have hxlt : x < S.conductor + S.mult := (Finset.mem_Ico.mp hx).2
    have hxpos : 0 < x := lt_of_lt_of_le S.conductor_pos (Finset.mem_Ico.mp hx).1
    rw [NS.mem_primitives]
    constructor
    · intro hnot
      unfold NS.IsPrimitive at hnot
      have hnot' : ¬ (∀ y z, y ∈ S → z ∈ S → 0 < y → 0 < z → x ≠ y + z) := by
        intro h; exact hnot ⟨hxS, hxpos, h⟩
      push_neg at hnot'
      rcases hnot' with ⟨y, z, hyS, hzS, hypos, hzpos, heq⟩
      have hylt : y < S.conductor := by
        have hzge : S.mult ≤ z := S.mult_le hzS hzpos
        have hlt' : y + z < S.conductor + S.mult := by rw [← heq]; exact hxlt
        omega
      have hzlt : z < S.conductor := by
        have hyge : S.mult ≤ y := S.mult_le hyS hypos
        have hlt' : y + z < S.conductor + S.mult := by rw [← heq]; exact hxlt
        omega
      exact ⟨y, S.mem_L.mpr ⟨hyS, hylt⟩, z, S.mem_L.mpr ⟨hzS, hzlt⟩,
        hypos, hzpos, heq.symm⟩
    · rintro ⟨y, hyL, z, hzL, hypos, hzpos, hsum⟩ hprim
      have hyS := (S.mem_L.mp hyL).1
      have hzS := (S.mem_L.mp hzL).1
      exact hprim.2.2 y z hyS hzS hypos hzpos hsum.symm
  have hfil : (Finset.Ico S.conductor (S.conductor + S.mult)).filter
        (fun x => x ∉ S.primitives) =
      (Finset.Ico S.conductor (S.conductor + S.mult)).filter
        (fun x => ∃ y ∈ S.L, ∃ z ∈ S.L, 0 < y ∧ 0 < z ∧ y + z = x) := by
    apply Finset.filter_congr
    intro x hx
    exact hpred x hx
  rw [hfil]

lemma card_Ico_filter_eq_range_card {C m : ℕ} (p : ℕ → Prop) [DecidablePred p] :
    ((Finset.Ico C (C + m)).filter p).card =
      ((Finset.range m).filter (fun t => p (C + t))).card := by
  refine Finset.card_bij (fun x hx => x - C) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter] at hx
    rw [Finset.mem_filter]
    have hxI := Finset.mem_Ico.mp hx.1
    refine ⟨Finset.mem_range.mpr ?_, ?_⟩
    · omega
    · have hxC : C + (x - C) = x := by omega
      simpa [hxC] using hx.2
  · intro x1 hx1 x2 hx2 heq
    have hx1' := Finset.mem_Ico.mp (Finset.mem_filter.mp hx1).1
    have hx2' := Finset.mem_Ico.mp (Finset.mem_filter.mp hx2).1
    omega
  · intro t ht
    rw [Finset.mem_filter] at ht
    rw [Finset.mem_range] at ht
    refine ⟨C + t, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
      simpa using ht.2
    · omega

lemma Pleft_card_eq_bits {S : NS} {w : List ℕ}
    (ht : IsAperyTable S (fun r => w.getD r 0)) {m C B : ℕ}
    (hm : S.mult = m) (hc : S.conductor = C)
    (L : List ℕ) (hnd : L.Nodup)
    (hsub : ∀ x ∈ L, x < C ∧ memWB w m x = true)
    (hL : L.toFinset = S.L) (hBC : C ≤ B) :
    S.Pleft.card =
      (L.filter (fun x => decide (0 < x) && !(sumMaskBounded B L).testBit x)).length := by
  classical
  have hLmem : ∀ x, x ∈ L ↔ x ∈ S.L := by
    intro x
    rw [← List.mem_toFinset, hL]
  have hset : S.Pleft =
      L.toFinset.filter (fun x => 0 < x ∧ (sumMaskBounded B L).testBit x = false) := by
    ext x
    rw [Finset.mem_filter, List.mem_toFinset, NS.mem_Pleft]
    constructor
    · rintro ⟨hp, hlt⟩
      have hpI : S.IsPrimitive x := NS.mem_primitives.mp hp
      have hxS : x ∈ S := hpI.1
      have hxL : x ∈ S.L := S.mem_L.mpr ⟨hxS, hlt⟩
      have hxL' : x ∈ L := (hLmem x).mpr hxL
      have hsubx := hsub x hxL'
      have hprim := (primitive_iff_not_sum_L S hxL).mp hp
      refine ⟨hxL', hprim.1, ?_⟩
      have hbit := sumMaskBounded_spec B L x
      have hno : ¬ ∃ y ∈ L, ∃ z ∈ L, 0 < y ∧ 0 < z ∧ y + z < B ∧ y + z = x := by
        rintro ⟨y, hyL, z, hzL, hy, hz, hltB, hsum⟩
        exact hprim.2 ⟨y, (hLmem y).mp hyL, z, (hLmem z).mp hzL, hy, hz, hsum⟩
      rw [hbit]
      exact decide_eq_false hno
    · rintro ⟨hxL', hpos, hbit⟩
      have hxLlist : x ∈ L := hxL'
      have hsubx := hsub x hxLlist
      have hxL : x ∈ S.L := (hLmem x).mp hxLlist
      refine ⟨?_, by rw [hc]; exact hsubx.1⟩
      apply (primitive_iff_not_sum_L S hxL).mpr
      refine ⟨hpos, ?_⟩
      rintro ⟨y, hyL, z, hzL, hy, hz, hsum⟩
      have hbitf : (sumMaskBounded B L).testBit x = false := hbit
      have hdec : decide (∃ y ∈ L, ∃ z ∈ L, 0 < y ∧ 0 < z ∧ y + z < B ∧ y + z = x) = false := by
        rw [← sumMaskBounded_spec B L x]
        exact hbitf
      have hno := (decide_eq_false_iff_not).mp hdec
      apply hno
      refine ⟨y, (hLmem y).mpr hyL, z, (hLmem z).mpr hzL, hy, hz, ?_, hsum⟩
      have : y + z < C := by rw [hsum]; exact hsubx.1
      omega
  rw [hset]
  have hnotiff : ∀ b : Bool, (!b) = true ↔ b = false := by
    intro b; cases b <;> simp
  have hfilter : L.toFinset.filter (fun x => 0 < x ∧ (sumMaskBounded B L).testBit x = false)
      = (L.filter (fun x => decide (0 < x) && !(sumMaskBounded B L).testBit x)).toFinset := by
    ext x
    simp only [Finset.mem_filter, List.mem_toFinset, List.mem_filter,
      Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hxL, hpos, hbit⟩
      exact ⟨hxL, hpos, (hnotiff _).mpr hbit⟩
    · rintro ⟨hxL, hpos, hbit⟩
      exact ⟨hxL, hpos, (hnotiff _).mp hbit⟩
  rw [hfilter, List.toFinset_card_of_nodup (List.Nodup.filter _ hnd)]

lemma dq_eq_mask_count {S : NS} {w : List ℕ}
    (ht : IsAperyTable S (fun r => w.getD r 0)) {m C : ℕ}
    (hm : S.mult = m) (hc : S.conductor = C)
    (L : List ℕ) (hnd : L.Nodup)
    (hsub : ∀ x ∈ L, x < C ∧ memWB w m x = true)
    (hL : L.toFinset = S.L) :
    S.dq = ((Finset.range m).filter
      (fun t => (sumMaskBounded (C + m) L).testBit (C + t) = true)).card := by
  classical
  rw [dq_eq_sumL, hc, hm]
  have hLmem : ∀ x, x ∈ L ↔ x ∈ S.L := by
    intro x
    rw [← List.mem_toFinset, hL]
  have hpred : ∀ x ∈ Finset.Ico C (C + m),
      (∃ y ∈ S.L, ∃ z ∈ S.L, 0 < y ∧ 0 < z ∧ y + z = x) ↔
        (sumMaskBounded (C + m) L).testBit x = true := by
    intro x hx
    have hxlt : x < C + m := (Finset.mem_Ico.mp hx).2
    constructor
    · rintro ⟨y, hyL, z, hzL, hy, hz, hsum⟩
      have hy' : y ∈ L := (hLmem y).mpr hyL
      have hz' : z ∈ L := (hLmem z).mpr hzL
      have hlt : y + z < C + m := by rw [hsum]; exact hxlt
      rw [sumMaskBounded_spec (C + m) L x]
      exact decide_eq_true ⟨y, hy', z, hz', hy, hz, hlt, hsum⟩
    · intro hbit
      have hbit' := hbit
      rw [sumMaskBounded_spec (C + m) L x] at hbit'
      rw [decide_eq_true_eq] at hbit'
      rcases hbit' with ⟨y, hy, z, hz, hypos, hzpos, hlt, hsum⟩
      exact ⟨y, (hLmem y).mp hy, z, (hLmem z).mp hz, hypos, hzpos, hsum⟩
  have hfil : (Finset.Ico C (C + m)).filter
        (fun x => ∃ y ∈ S.L, ∃ z ∈ S.L, 0 < y ∧ 0 < z ∧ y + z = x) =
      (Finset.Ico C (C + m)).filter
        (fun x => (sumMaskBounded (C + m) L).testBit x = true) := by
    apply Finset.filter_congr
    intro x hx
    exact hpred x hx
  rw [hfil]
  rw [card_Ico_filter_eq_range_card]

end M15
