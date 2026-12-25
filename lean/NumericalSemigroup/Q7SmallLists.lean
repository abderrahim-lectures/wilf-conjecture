import NumericalSemigroup.Q7SmallSoundness

/-!
# List enumerations, multiset types and capacities for the `q = 7` model
-/

open scoped BigOperators
open NumericalSemigroup
open Section5

namespace GeneralProfilesD7
namespace Q7Small

noncomputable section

/-! ## 1. `enumCWR`: completeness and distinctness -/

lemma enumCWR_subset_mem {levels : List Nat} {k : Nat} {l : List Nat}
    (hl : l ∈ enumCWR levels k) : ∀ x ∈ l, x ∈ levels := by
  induction levels generalizing k l with
  | nil =>
      cases k with
      | zero =>
          simp [enumCWR] at hl
          subst hl
          simp
      | succ k => simp [enumCWR] at hl
  | cons u us ih =>
      cases k with
      | zero =>
          simp [enumCWR] at hl
          subst hl
          simp
      | succ k =>
          simp only [enumCWR, List.mem_flatMap, List.mem_range, List.mem_map] at hl
          rcases hl with ⟨i, hi, rest, hrest, hmap⟩
          subst hmap
          intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · have hxu : x = u := List.eq_of_mem_replicate hx
            subst hxu; simp
          · exact List.mem_cons_of_mem u (ih hrest x hx)

lemma enumCWR_length {levels : List Nat} {k : Nat} {l : List Nat}
    (hl : l ∈ enumCWR levels k) : l.length = k := by
  induction levels generalizing k l with
  | nil =>
      cases k with
      | zero => simp [enumCWR] at hl; subst hl; rfl
      | succ k => simp [enumCWR] at hl
  | cons u us ih =>
      cases k with
      | zero => simp [enumCWR] at hl; subst hl; rfl
      | succ k =>
          simp only [enumCWR, List.mem_flatMap, List.mem_range, List.mem_map] at hl
          rcases hl with ⟨i, hi, rest, hrest, rfl⟩
          have hlen := ih hrest
          simp [hlen, hi]

lemma enumCWR_pairwise_le {levels : List Nat} {k : Nat} {l : List Nat}
    (hlev : levels.Pairwise (· < ·)) (hl : l ∈ enumCWR levels k) :
    l.Pairwise (· ≤ ·) := by
  induction levels generalizing k l with
  | nil =>
      cases k with
      | zero => simp [enumCWR] at hl; subst hl; simp
      | succ k => simp [enumCWR] at hl
  | cons u us ih =>
      rw [List.pairwise_cons] at hlev
      rcases hlev with ⟨hu, hus⟩
      cases k with
      | zero => simp [enumCWR] at hl; subst hl; simp
      | succ k =>
          simp only [enumCWR, List.mem_flatMap, List.mem_range, List.mem_map] at hl
          rcases hl with ⟨i, hi, rest, hrest, rfl⟩
          rw [List.pairwise_append]
          refine ⟨?_, ?_, ?_⟩
          · rw [List.pairwise_replicate]; omega
          · exact ih hus hrest
          · intro a ha b hb
            have hau : a = u := List.eq_of_mem_replicate ha
            subst hau
            have hb_us : b ∈ us := enumCWR_subset_mem hrest b hb
            exact le_of_lt (hu b hb_us)

lemma enumCWR_mem_spec {levels : List Nat} {k : Nat} {l : List Nat}
    (hlev : levels.Pairwise (· < ·)) (hlen : l.length = k)
    (hmem : ∀ x ∈ l, x ∈ levels) (hsorted : l.Pairwise (· ≤ ·)) :
    l ∈ enumCWR levels k := by
  induction levels generalizing k l with
  | nil =>
      have : l = [] := by
        cases l with
        | nil => rfl
        | cons a t => exact absurd (hmem a (List.mem_cons_self ..)) (by simp)
      subst this
      have hk : k = 0 := by rw [← hlen]; rfl
      subst hk
      simp [enumCWR]
  | cons u us ih =>
      rw [List.pairwise_cons] at hlev
      rcases hlev with ⟨hu, hus⟩
      cases k with
      | zero =>
          have : l = [] := by
            cases l with
            | nil => rfl
            | cons a t => simp at hlen
          subst this; simp [enumCWR]
      | succ k =>
          have hsplit_gen : ∀ {t : List Nat}, t.Pairwise (· ≤ ·) →
              (∀ x ∈ t, x ∈ u :: us) →
              ∃ c rest, t = List.replicate c u ++ rest ∧ u ∉ rest ∧
                rest.Pairwise (· ≤ ·) ∧ (∀ x ∈ rest, x ∈ us) := by
            intro t hsort hmemt
            induction t with
            | nil => exact ⟨0, [], by simp, by simp, by simp, by simp⟩
            | cons a t ih_t =>
                rw [List.pairwise_cons] at hsort
                rcases hsort with ⟨hale, hsortt⟩
                have ha_mem : a ∈ u :: us := hmemt a (List.mem_cons_self ..)
                by_cases hau : a = u
                · subst u
                  have ht_mem : ∀ x ∈ t, x ∈ a :: us :=
                    fun x hx => hmemt x (List.mem_cons_of_mem a hx)
                  rcases ih_t hsortt ht_mem with ⟨c, rest, hEq, hnot, hsr, hru⟩
                  refine ⟨c + 1, rest, ?_, hnot, hsr, hru⟩
                  rw [hEq, List.replicate_succ, List.cons_append]
                · have ha_us : a ∈ us := by
                    rcases List.mem_cons.mp ha_mem with h | h
                    · exact absurd h hau
                    · exact h
                  have ha_lt : u < a := hu a ha_us
                  have ht_ne_u : ∀ x ∈ t, x ≠ u := by
                    intro x hx hxu
                    have hle : a ≤ x := hale x hx
                    omega
                  have ht_us : ∀ x ∈ t, x ∈ us := by
                    intro x hx
                    rcases List.mem_cons.mp (hmemt x (List.mem_cons_of_mem a hx)) with h | h
                    · exact absurd h (ht_ne_u x hx)
                    · exact h
                  refine ⟨0, a :: t, by simp, ?_, ?_, ?_⟩
                  · intro hmem_u
                    rcases List.mem_cons.mp hmem_u with h | h
                    · exact hau h.symm
                    · exact ht_ne_u u h rfl
                  · simpa using And.intro hale hsortt
                  · intro x hx
                    rcases List.mem_cons.mp hx with rfl | hx
                    · exact ha_us
                    · exact ht_us x hx
          rcases hsplit_gen hsorted hmem with ⟨c, rest, hEq, hnotu, hsortr, hrestus⟩
          have hclen : c + rest.length = k + 1 := by
            have := congrArg List.length hEq
            simpa [hlen] using this.symm
          have hc_le : c ≤ k + 1 := by omega
          have hrestlen : rest.length = k + 1 - c := by omega
          have hrest_mem : rest ∈ enumCWR us (k + 1 - c) :=
            ih hus hrestlen hrestus hsortr
          simp only [enumCWR, List.mem_flatMap, List.mem_range, List.mem_map]
          refine ⟨k + 1 - c, by omega, rest, ?_, ?_⟩
          · have harg : k + 1 - (k + 1 - (k + 1 - c)) = k + 1 - c := by omega
            rw [harg]; exact hrest_mem
          · have hc : k + 1 - (k + 1 - c) = c := by omega
            rw [hc, ← hEq]


lemma enumCWR_nodup (levels : List Nat) (hlev : levels.Pairwise (· < ·)) :
    ∀ k : Nat, (enumCWR levels k).Nodup := by
  induction levels with
  | nil =>
      intro k
      cases k <;> simp [enumCWR]
  | cons u us ih =>
      intro k
      rw [List.pairwise_cons] at hlev
      rcases hlev with ⟨hu, hus⟩
      cases k with
      | zero => simp [enumCWR]
      | succ k =>
          simp only [enumCWR]
          rw [List.nodup_flatMap]
          constructor
          · intro i hi
            simp only [List.mem_range] at hi
            have harg : k + 1 - (k + 1 - i) = i := by omega
            rw [harg]
            apply List.Nodup.map ?_ (ih hus i)
            intro a b hab
            have hdrop := congrArg (List.drop (k + 1 - i)) hab
            simpa using hdrop
          · rw [List.pairwise_iff_getElem]
            intro i j hi hj hij
            simp only [List.length_range, List.getElem_range] at hi hj ⊢
            change List.Disjoint _ _
            rw [List.disjoint_left]
            intro l hli hlj
            simp only [List.mem_map] at hli hlj
            rcases hli with ⟨ai, hai, rfl⟩
            rcases hlj with ⟨aj, haj, hEq⟩
            have hu_not_ai : u ∉ ai := by
              intro hmem
              have hb : u ∈ us := enumCWR_subset_mem hai u hmem
              have := hu u hb
              omega
            have hu_not_aj : u ∉ aj := by
              intro hmem
              have hb : u ∈ us := enumCWR_subset_mem haj u hmem
              have := hu u hb
              omega
            have hcia : List.count u ai = 0 := List.count_eq_zero_of_not_mem hu_not_ai
            have hcaj : List.count u aj = 0 := List.count_eq_zero_of_not_mem hu_not_aj
            have hcount := congrArg (List.count u) hEq
            rw [List.count_append, List.count_append, List.count_replicate,
              List.count_replicate, hcia, hcaj] at hcount
            simp at hcount
            omega

lemma mem_supp_iff (p : List Nat) (u : Nat) :
    u ∈ supp p ↔ 1 ≤ u ∧ u ≤ 5 ∧ 0 < bCount p u := by
  simp [supp, List.mem_filter]
  omega

lemma supp_pairwise_lt (p : List Nat) : (supp p).Pairwise (· < ·) := by
  have hsub : (supp p).Sublist [1, 2, 3, 4, 5] := List.filter_sublist
  have hpw : ([1, 2, 3, 4, 5] : List Nat).Pairwise (· < ·) := by decide
  exact hpw.sublist hsub


/-! ## 2. The type list `typesOf` -/

lemma mkType_some_inv {p : List Nat} {c : Cell} {r : Nat} {cu : List Nat}
    {t : TypeInfo} (h : mkType p c r cu = some t) :
    capOf p cu ≠ 0 ∧ typeLoInt p c r cu ≤ typeHiInt p c r cu ∧
      t = { cu := cu, r := r, lo := (typeLoInt p c r cu).toNat,
            hi := (typeHiInt p c r cu).toNat, cap := capOf p cu } := by
  unfold mkType at h
  dsimp only at h
  by_cases hcap : capOf p cu = 0
  · simp [hcap] at h
  · simp only [hcap, if_false] at h
    by_cases hle : typeLoInt p c r cu ≤ typeHiInt p c r cu
    · simp only [hle, if_true] at h
      refine ⟨hcap, hle, ?_⟩
      injection h with hrec
      exact hrec.symm
    · simp [hle] at h

lemma mkType_some_cu {p : List Nat} {c : Cell} {r : Nat} {cu : List Nat}
    {t : TypeInfo} (h : mkType p c r cu = some t) : t.cu = cu := by
  have := (mkType_some_inv h).2.2
  rw [this]

lemma mkType_some_r {p : List Nat} {c : Cell} {r : Nat} {cu : List Nat}
    {t : TypeInfo} (h : mkType p c r cu = some t) : t.r = r := by
  have := (mkType_some_inv h).2.2
  rw [this]

lemma mkType_some_cap {p : List Nat} {c : Cell} {r : Nat} {cu : List Nat}
    {t : TypeInfo} (h : mkType p c r cu = some t) : t.cap = capOf p cu := by
  have := (mkType_some_inv h).2.2
  rw [this]

lemma mkType_some_cap_pos {p : List Nat} {c : Cell} {r : Nat} {cu : List Nat}
    {t : TypeInfo} (h : mkType p c r cu = some t) : 0 < capOf p cu :=
  Nat.pos_of_ne_zero (mkType_some_inv h).1

lemma mkType_some_lo {p : List Nat} {c : Cell} {r : Nat} {cu : List Nat}
    {t : TypeInfo} (h : mkType p c r cu = some t) :
    t.lo = (typeLoInt p c r cu).toNat := by
  have := (mkType_some_inv h).2.2
  rw [this]

lemma mkType_some_hi {p : List Nat} {c : Cell} {r : Nat} {cu : List Nat}
    {t : TypeInfo} (h : mkType p c r cu = some t) :
    t.hi = (typeHiInt p c r cu).toNat := by
  have := (mkType_some_inv h).2.2
  rw [this]

lemma mkType_eq_some (p : List Nat) (c : Cell) (r : Nat) (cu : List Nat)
    (hcap : capOf p cu ≠ 0)
    (hle : typeLoInt p c r cu ≤ typeHiInt p c r cu) :
    mkType p c r cu = some
      { cu := cu, r := r, lo := (typeLoInt p c r cu).toNat,
        hi := (typeHiInt p c r cu).toNat, cap := capOf p cu } := by
  unfold mkType
  dsimp only
  rw [if_neg hcap, if_pos hle]

lemma mem_typesOf_iff {p : List Nat} {c : Cell} {t : TypeInfo} :
    t ∈ typesOf p c ↔
      ∃ i ∈ List.range 6, ∃ cu ∈ enumCWR (supp p) (i + 2),
        mkType p c (i + 2) cu = some t := by
  simp [typesOf, List.mem_flatMap, List.mem_filterMap]

lemma typesOf_r_bounds {p : List Nat} {c : Cell} {t : TypeInfo}
    (ht : t ∈ typesOf p c) : 2 ≤ t.r ∧ t.r ≤ 7 := by
  rw [mem_typesOf_iff] at ht
  rcases ht with ⟨i, hi, cu, hcu, hmk⟩
  rw [List.mem_range] at hi
  have hr := mkType_some_r hmk
  omega

lemma typesOf_cu_mem_enum {p : List Nat} {c : Cell} {t : TypeInfo}
    (ht : t ∈ typesOf p c) : t.cu ∈ enumCWR (supp p) t.r := by
  rw [mem_typesOf_iff] at ht
  rcases ht with ⟨i, hi, cu, hcu, hmk⟩
  have hcuEq := mkType_some_cu hmk
  have hrEq := mkType_some_r hmk
  rw [hcuEq, hrEq]
  exact hcu

lemma typesOf_cap_pos {p : List Nat} {c : Cell} {t : TypeInfo}
    (ht : t ∈ typesOf p c) : 0 < t.cap := by
  rw [mem_typesOf_iff] at ht
  rcases ht with ⟨i, hi, cu, hcu, hmk⟩
  rw [mkType_some_cap hmk]
  exact mkType_some_cap_pos hmk

lemma typesOf_nodup (p : List Nat) (c : Cell) : (typesOf p c).Nodup := by
  unfold typesOf
  rw [List.nodup_flatMap]
  constructor
  · intro i hi
    apply List.Nodup.filterMap (f := mkType p c (i + 2))
    · intro a a' b hb hb'
      -- membership in Option
      have hba : mkType p c (i + 2) a = some b := by simpa using hb
      have hba' : mkType p c (i + 2) a' = some b := by simpa using hb'
      have h1 := mkType_some_cu hba
      have h2 := mkType_some_cu hba'
      rw [← h1, ← h2]
    · exact enumCWR_nodup (supp p) (supp_pairwise_lt p) (i + 2)
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.length_range, List.getElem_range] at hi hj ⊢
    change List.Disjoint _ _
    rw [List.disjoint_left]
    intro t hti htj
    simp only [List.mem_filterMap] at hti htj
    rcases hti with ⟨a, ha, hma⟩
    rcases htj with ⟨b, hb, hmb⟩
    have hri := mkType_some_r hma
    have hrj := mkType_some_r hmb
    omega


/-! ## 3. Levels of `B`-generators and representation lists -/

/-- The level index `⌊(a + ρ)/m⌋` of an integer `a`. -/
def levelOf (S : NS) (a : Nat) : Nat := (a + S.rho) / S.mult

lemma levelOf_eq_of_inLevel (S : NS) {j x : Nat} (h : S.inLevel j x) :
    levelOf S x = j := by
  unfold levelOf
  have hm := S.mult_pos
  have hlo : j * S.mult ≤ x + S.rho := by
    have := h.1; omega
  have hhi : x + S.rho < (j + 1) * S.mult := by
    have := h.2; omega
  have h1 : j ≤ (x + S.rho) / S.mult := by
    rw [Nat.le_div_iff_mul_le hm]
    simpa [Nat.mul_comm] using hlo
  have h2 : (x + S.rho) / S.mult < j + 1 := by
    rw [Nat.div_lt_iff_lt_mul hm]
    simpa [Nat.mul_comm] using hhi
  omega

lemma Bset_isApery (S : NS) {a : Nat} (ha : a ∈ Bset S) : S.IsApery a := by
  have hprim := (S.mem_primitives).1
    ((S.mem_Pleft).1 (Bset_subset_Pleft S ha)).1
  have hS : a ∈ S := hprim.1
  have hge := Bset_ge_mult S a ha
  have hne : a ≠ S.mult := (Finset.mem_erase.mp ha).1
  refine ⟨hS, Or.inr ?_⟩
  intro hsub
  have hposxm : 0 < a - S.mult := by omega
  exact hprim.2.2 S.mult (a - S.mult) S.mult_mem hsub S.mult_pos hposxm
    (by omega : a = S.mult + (a - S.mult))

lemma levelOf_inLevel (S : NS) {a : Nat} (ha : a ∈ Bset S) :
    S.inLevel (levelOf S a) a ∧ levelOf S a ≤ S.q := by
  have hxap : a ∈ S.apery := (S.mem_apery).mpr (Bset_isApery S ha)
  obtain ⟨j, hjq, hjlev⟩ := Depth5Bands.exists_level_of_apery (S := S) hxap
  have hjeq : levelOf S a = j := by
    rw [← levelOf_eq_of_inLevel S hjlev]
  exact ⟨hjeq ▸ hjlev, hjeq.le.trans hjq⟩

lemma levelOf_mem_supp (S : NS) (hq : S.q = 7) (hp6 : S.p 6 = 0)
    {a : Nat} (ha : a ∈ Bset S) :
    levelOf S a ∈ supp (profList S) := by
  rw [mem_supp_iff]
  have hlev := levelOf_inLevel S ha
  have hprim := (S.mem_primitives).1
    ((S.mem_Pleft).1 (Bset_subset_Pleft S ha)).1
  have hxltc := Bset_lt_conductor S ha
  have hge := Bset_ge_mult S a ha
  have hm := S.mult_pos
  have hc : S.conductor = 7 * S.mult - S.rho := by
    rw [S.conductor_eq_q_mul_sub_rho, hq]
  have hjq : levelOf S a ≤ 7 := by
    have := hlev.2; omega
  have hjpos : 1 ≤ levelOf S a := by
    by_contra hnot
    have hj0 : levelOf S a = 0 := by omega
    have hlow := hlev.1.1
    have hup := hlev.1.2
    rw [hj0] at hlow hup
    simp at hlow hup
    omega
  have hj6 : levelOf S a ≠ 6 := by
    intro h6
    have hmem : a ∈ S.Plevel 6 := by
      refine (S.mem_Plevel).mpr ⟨hprim.1, ?_, (S.mem_primitives).mpr hprim⟩
      simpa [h6] using hlev.1
    have hpos : 0 < S.p 6 := by
      unfold NS.p
      exact Finset.card_pos.mpr ⟨a, hmem⟩
    omega
  have hj7 : levelOf S a ≠ 7 := by
    intro h7
    have hlow : 7 * S.mult - S.rho ≤ a := by
      have := hlev.1.1
      simpa [h7] using this
    rw [hc] at hxltc
    omega
  have hj5 : levelOf S a ≤ 5 := by omega
  refine ⟨hjpos, hj5, ?_⟩
  interval_cases h : levelOf S a
  · -- level 1: `a ≠ m` gives `p 1 ≥ 2`
    have haP : a ∈ S.Plevel 1 := by
      refine (S.mem_Plevel).mpr ⟨hprim.1, ?_, (S.mem_primitives).mpr hprim⟩
      exact hlev.1
    have hmP : S.mult ∈ S.Plevel 1 := by
      refine (S.mem_Plevel).mpr ⟨S.mult_mem, ?_, (S.mem_primitives).mpr ?_⟩
      · unfold NS.inLevel
        have := S.rho_lt_mult; omega
      · refine ⟨S.mult_mem, S.mult_pos, ?_⟩
        intro y z hy hz hypos hzpos heq
        have hyge := S.mult_le hy hypos
        have hzge := S.mult_le hz hzpos
        omega
    have hsub : ({a, S.mult} : Finset Nat) ⊆ S.Plevel 1 := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact haP
      · rw [Finset.mem_singleton.mp hx]; exact hmP
    have hcard2 : (2 : Nat) ≤ S.p 1 := by
      have hc1 := Finset.card_le_card hsub
      have hne : a ≠ S.mult := (Finset.mem_erase.mp ha).1
      have hc2 : ({a, S.mult} : Finset Nat).card = 2 := by
        rw [Finset.card_insert_of_notMem]
        · simp
        · simp [hne]
      unfold NS.p
      omega
    rw [bCount_profList_one]
    omega
  · exact Nat.pos_of_ne_zero (by
      rw [bCount_profList_two]; exact Nat.ne_of_gt (by
        unfold NS.p
        apply Finset.card_pos.mpr
        refine ⟨a, (S.mem_Plevel).mpr ⟨hprim.1, ?_, (S.mem_primitives).mpr hprim⟩⟩
        exact hlev.1))
  · rw [bCount_profList_three]
    unfold NS.p
    apply Finset.card_pos.mpr
    refine ⟨a, (S.mem_Plevel).mpr ⟨hprim.1, ?_, (S.mem_primitives).mpr hprim⟩⟩
    exact hlev.1
  · rw [bCount_profList_four]
    unfold NS.p
    apply Finset.card_pos.mpr
    refine ⟨a, (S.mem_Plevel).mpr ⟨hprim.1, ?_, (S.mem_primitives).mpr hprim⟩⟩
    exact hlev.1
  · rw [bCount_profList_five]
    unfold NS.p
    apply Finset.card_pos.mpr
    refine ⟨a, (S.mem_Plevel).mpr ⟨hprim.1, ?_, (S.mem_primitives).mpr hprim⟩⟩
    exact hlev.1

/-- Extract a length-`r` list of `B`-generators summing to `x` from
`x ∈ sumExact B r`. -/
lemma exists_list_of_mem_sumExact {S : NS} {r x : Nat}
    (hx : x ∈ sumExact (Bset S) r) :
    ∃ l : List Nat, l.length = r ∧ (∀ a ∈ l, a ∈ Bset S) ∧ l.sum = x := by
  induction r generalizing x with
  | zero =>
      rw [mem_sumExact_zero] at hx
      refine ⟨[], by simp, by simp, by simpa using hx.symm⟩
  | succ r ih =>
      rw [mem_sumExact_succ] at hx
      rcases hx with ⟨y, hy, a, ha, rfl⟩
      rcases ih hy with ⟨l, hlen, hmem, hsum⟩
      refine ⟨l ++ [a], ?_, ?_, ?_⟩
      · simp [hlen]
      · intro b hb
        rcases List.mem_append.mp hb with hb | hb
        · exact hmem b hb
        · rw [List.mem_singleton.mp hb]; exact ha
      · simp [List.sum_append, hsum]

/-- Chosen length-`r` generator list for `x` (default empty). -/
noncomputable def repList (S : NS) (r x : Nat) : List Nat := by
  classical
  exact if h : ∃ l : List Nat, l.length = r ∧ (∀ a ∈ l, a ∈ Bset S) ∧ l.sum = x
    then Classical.choose h else []

lemma repList_spec (S : NS) {r x : Nat} (hx : x ∈ sumExact (Bset S) r) :
    (repList S r x).length = r ∧
      (∀ a ∈ repList S r x, a ∈ Bset S) ∧
      (repList S r x).sum = x := by
  unfold repList
  have h : ∃ l : List Nat, l.length = r ∧ (∀ a ∈ l, a ∈ Bset S) ∧ l.sum = x :=
    exists_list_of_mem_sumExact hx
  simp only [h, dif_pos]
  exact Classical.choose_spec h

/-- Sorted multiset of levels of the chosen representation of `x`. -/
noncomputable def cuOf (S : NS) (r x : Nat) : List Nat :=
  List.insertionSort (· ≤ ·) ((repList S r x).map (levelOf S))

lemma cuOf_length (S : NS) {r x : Nat} (hx : x ∈ sumExact (Bset S) r) :
    (cuOf S r x).length = r := by
  unfold cuOf
  have hperm := List.perm_insertionSort (· ≤ ·) ((repList S r x).map (levelOf S))
  have hlen := hperm.length_eq
  rw [hlen]
  simp [repList_spec S hx |>.1]

lemma cuOf_pairwise (S : NS) (r x : Nat) : (cuOf S r x).Pairwise (· ≤ ·) := by
  unfold cuOf
  exact List.pairwise_insertionSort (· ≤ ·) _

lemma cuOf_count_eq (S : NS) (r x u : Nat) :
    (cuOf S r x).count u = ((repList S r x).map (levelOf S)).count u := by
  unfold cuOf
  exact (List.Perm.count_eq (List.perm_insertionSort (· ≤ ·) _) u)


lemma levelOf_mem_Icc (S : NS) (hq : S.q = 7) (hp6 : S.p 6 = 0)
    {a : Nat} (ha : a ∈ Bset S) :
    levelOf S a ∈ Finset.Icc 1 5 := by
  have h := levelOf_mem_supp S hq hp6 ha
  rw [mem_supp_iff] at h
  exact Finset.mem_Icc.mpr ⟨h.1, h.2.1⟩

lemma sum_eq_sum_level_filters (S : NS) (l : List Nat)
    (hl : ∀ a ∈ l, levelOf S a ∈ Finset.Icc 1 5) :
    l.sum = ∑ u ∈ Finset.Icc 1 5,
      (l.filter (fun a => levelOf S a = u)).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
      have ha : levelOf S a ∈ Finset.Icc 1 5 := hl a (List.mem_cons_self ..)
      have ht : ∀ x ∈ t, levelOf S x ∈ Finset.Icc 1 5 :=
        fun x hx => hl x (List.mem_cons_of_mem a hx)
      have hstep : ∀ u, ((a :: t).filter (fun x => levelOf S x = u)).sum =
          (if levelOf S a = u then a else 0) +
            (t.filter (fun x => levelOf S x = u)).sum := by
        intro u
        by_cases h : levelOf S a = u
        · simp [List.filter_cons, h, List.sum_cons]
        · simp [List.filter_cons, h, List.sum_cons]
      simp_rw [hstep]
      rw [Finset.sum_add_distrib]
      have hsingle : (∑ u ∈ Finset.Icc 1 5,
          if levelOf S a = u then a else 0) = a := by
        rw [Finset.sum_eq_single (levelOf S a)]
        · simp
        · intro b hb hne
          have hnb : levelOf S a ≠ b := fun h => hne h.symm
          simp [hnb]
        · intro hnot
          exact absurd ha hnot
      rw [hsingle, List.sum_cons, ih ht]

lemma sum_eq_of_level_filters_eq (S : NS) {l₁ l₂ : List Nat}
    (h1 : ∀ a ∈ l₁, levelOf S a ∈ Finset.Icc 1 5)
    (h2 : ∀ a ∈ l₂, levelOf S a ∈ Finset.Icc 1 5)
    (heq : ∀ u ∈ Finset.Icc 1 5,
      Multiset.ofList (l₁.filter (fun a => levelOf S a = u)) =
        Multiset.ofList (l₂.filter (fun a => levelOf S a = u))) :
    l₁.sum = l₂.sum := by
  rw [sum_eq_sum_level_filters S l₁ h1, sum_eq_sum_level_filters S l₂ h2]
  apply Finset.sum_congr rfl
  intro u hu
  have hsum := congrArg Multiset.sum (heq u hu)
  simpa using hsum

lemma cuOf_mem_supp (S : NS) (hq : S.q = 7) (hp6 : S.p 6 = 0)
    {r x : Nat} (hx : x ∈ sumExact (Bset S) r) :
    ∀ u ∈ cuOf S r x, u ∈ supp (profList S) := by
  intro u hu
  unfold cuOf at hu
  have hperm := List.perm_insertionSort (· ≤ ·) ((repList S r x).map (levelOf S))
  have hu' : u ∈ (repList S r x).map (levelOf S) := (hperm.mem_iff).mp hu
  rcases List.mem_map.mp hu' with ⟨a, ha, rfl⟩
  exact levelOf_mem_supp S hq hp6 ((repList_spec S hx).2.1 a ha)

lemma cuOf_count_eq_filter_length (S : NS) (r x u : Nat) :
    (cuOf S r x).count u =
      ((repList S r x).filter (fun a => levelOf S a = u)).length := by
  rw [cuOf_count_eq, List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
  apply congrArg List.length
  apply List.filter_congr
  intro a _
  by_cases h : levelOf S a = u <;> simp [Function.comp_apply, h]


/-! ## 4. Exact-strata union and the type-capacity bound -/

/-- Union of the exact `r`-strata over all heap levels `r ≤ j ≤ 7`. -/
def stratumAll (S : NS) (r : Nat) : Finset Nat :=
  (Finset.Icc r 7).biUnion (fun j => AStrata S j r)

lemma mem_stratumAll {S : NS} {r x : Nat} :
    x ∈ stratumAll S r ↔ ∃ j ∈ Finset.Icc r 7, x ∈ AStrata S j r := by
  simp [stratumAll]

lemma stratumAll_subset_sumExact (S : NS) (hq : S.q = 7) {r : Nat} (hr : 2 ≤ r) :
    stratumAll S r ⊆ sumExact (Bset S) r := by
  intro x hx
  rw [mem_stratumAll] at hx
  rcases hx with ⟨j, hj, hxj⟩
  have hxg : x ∈ Depth5Gen.gStratum S (Bset S) j r := by
    rw [← AStrata_eq_gStratum (S := S) (u := j) (r := r) (by omega)]
    exact hxj
  exact (Depth5Gen.mem_gStratum.mp hxg).2.1

lemma card_stratumAll (S : NS) (hq : S.q = 7) {r : Nat} (hr : 2 ≤ r) :
    (stratumAll S r).card =
      ∑ j ∈ Finset.Icc r 7, Depth5Gen.gbeta S (Bset S) j r := by
  unfold stratumAll
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro j hj
    exact card_AStrata_eq_gbeta (S := S) (u := j) (r := r) (by omega)
  · intro i hi j hj hij
    exact AStrata_disjoint_level (S := S) hij

lemma mem_AStrata_levelOf (S : NS) {r x : Nat} (hx : x ∈ stratumAll S r) :
    x ∈ AStrata S (levelOf S x) r := by
  rw [mem_stratumAll] at hx
  rcases hx with ⟨j, hj, hxj⟩
  have hlev := AStrata_inLevel hxj
  have hjEq := levelOf_eq_of_inLevel S hlev
  rw [hjEq]
  exact hxj

/-- Auxiliary fold identity: folding multiplication over `List.range n`. -/
lemma foldl_congr {α β : Type*} (f₁ f₂ : β → α → β)
    (h : ∀ acc x, f₁ acc x = f₂ acc x) :
    ∀ (init : β) (l : List α), l.foldl f₁ init = l.foldl f₂ init := by
  intro init l
  induction l generalizing init with
  | nil => rfl
  | cons a t ih =>
      simp only [List.foldl_cons]
      rw [h init a, ih (f₂ init a)]

lemma foldl_mul_range (f : Nat → Nat) (n : Nat) (acc : Nat) :
    (List.range n).foldl (fun a i => a * f i) acc =
      acc * ∏ i ∈ Finset.range n, f i := by
  induction n generalizing acc with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl, List.foldl_nil]
      rw [ih, Finset.prod_range_succ, mul_assoc]

lemma capOf_eq_prod (p : List Nat) (cu : List Nat) :
    capOf p cu = ∏ u ∈ Finset.Icc 1 5,
      Nat.choose (bCount p u + cu.count u - 1) (cu.count u) := by
  let g : Nat → Nat := fun i =>
    if cu.count (i + 1) = 0 then 1
    else Nat.choose (bCount p (i + 1) + cu.count (i + 1) - 1) (cu.count (i + 1))
  have hfun : ∀ (acc i : Nat),
      (let u := i + 1
       let k := cu.count u
       if k = 0 then acc
       else acc * Nat.choose (bCount p u + k - 1) k) = acc * g i := by
    intro acc i
    dsimp only
    by_cases h : cu.count (i + 1) = 0 <;> simp [g, h]
  have hL : capOf p cu = ∏ i ∈ Finset.range 5, g i := by
    unfold capOf
    rw [foldl_congr _ (fun acc i => acc * g i) hfun 1 (List.range 5)]
    rw [foldl_mul_range]
    simp
  have hI : Finset.Icc 1 5 = Finset.Ico 1 6 := by
    ext u; simp [Finset.mem_Icc, Finset.mem_Ico]; omega
  have hR : (∏ u ∈ Finset.Icc 1 5,
      Nat.choose (bCount p u + cu.count u - 1) (cu.count u)) =
      ∏ i ∈ Finset.range 5, g i := by
    rw [hI, Finset.prod_Ico_eq_prod_range]
    apply Finset.prod_congr rfl
    intro i hi
    unfold g
    rw [Nat.add_comm i 1]
    by_cases h : cu.count (1 + i) = 0
    · rw [h]
      simp
    · simp only [h, ite_false]
  rw [hL, hR]


lemma stratumAll_levels_mem_Icc (S : NS) (hq : S.q = 7) (hp6 : S.p 6 = 0)
    {r : Nat} (hr : 2 ≤ r) {x : Nat} (hx : x ∈ stratumAll S r) :
    ∀ a ∈ repList S r x, levelOf S a ∈ Finset.Icc 1 5 := by
  have hxex : x ∈ sumExact (Bset S) r := stratumAll_subset_sumExact S hq hr hx
  intro a ha
  exact levelOf_mem_Icc S hq hp6 ((repList_spec S hxex).2.1 a ha)

/-- The per-type capacity bound: the number of exact `r`-strata elements of
type `cu` is at most `capOf (profList S) cu`. -/
lemma card_filter_cuOf_le_cap (S : NS) (hq : S.q = 7) (hp6 : S.p 6 = 0)
    {r : Nat} (hr : 2 ≤ r) (cu : List Nat) :
    (Finset.filter (fun x => cuOf S r x = cu) (stratumAll S r)).card ≤
      capOf (profList S) cu := by
  classical
  let s : Finset Nat := Finset.Icc 1 5
  let T : Finset Nat := Finset.filter (fun x => cuOf S r x = cu) (stratumAll S r)
  let B : Nat → Finset Nat := fun u => AStrata S u 1
  let U : Finset (∀ u ∈ s, Sym Nat (cu.count u)) :=
    s.pi (fun u => (B u).sym (cu.count u))
  have hT_sub : T ⊆ stratumAll S r := Finset.filter_subset _ _
  have hT_ex : ∀ x ∈ T, x ∈ sumExact (Bset S) r :=
    fun x hx => stratumAll_subset_sumExact S hq hr (hT_sub hx)
  have hT_cu : ∀ x ∈ T, cuOf S r x = cu :=
    fun x hx => (Finset.mem_filter.mp hx).2
  let defSym : ∀ u : Nat, Sym Nat (cu.count u) :=
    fun u => Sym.mk (Multiset.replicate (cu.count u) 0) (by simp)
  let F : Nat → (∀ u ∈ s, Sym Nat (cu.count u)) := fun x =>
    if hx : x ∈ T then
      fun u _hu =>
        Sym.mk (Multiset.ofList ((repList S r x).filter (fun a => levelOf S a = u)))
          (by
            have hxex := hT_ex x hx
            have hcard : (Multiset.ofList
                ((repList S r x).filter (fun a => levelOf S a = u))).card =
                (cuOf S r x).count u := by
              simp [cuOf_count_eq_filter_length S r x u]
            rw [hcard, hT_cu x hx])
    else
      fun u _hu => defSym u
  have hmaps : Set.MapsTo F T U := by
    intro x hx
    have hxT : x ∈ T := by simpa using hx
    change F x ∈ U
    rw [Finset.mem_pi]
    intro u hu
    have hFx : F x u hu = Sym.mk
        (Multiset.ofList ((repList S r x).filter (fun a => levelOf S a = u)))
        (by
          have hxex := hT_ex x hxT
          have hcard : (Multiset.ofList
              ((repList S r x).filter (fun a => levelOf S a = u))).card =
              (cuOf S r x).count u := by
            simp [cuOf_count_eq_filter_length S r x u]
          rw [hcard, hT_cu x hxT]) := by
      simp only [F, dif_pos hxT]
    rw [hFx]
    rw [Finset.mem_sym_iff]
    intro a ha
    have ha' : a ∈ (repList S r x).filter (fun a => levelOf S a = u) := by
      simpa using ha
    rw [List.mem_filter] at ha'
    have haB : a ∈ Bset S :=
      (repList_spec S (hT_ex x hxT)).2.1 a ha'.1
    exact (mem_AStrata_one).mpr ⟨haB, by
      have hlu : levelOf S a = u := of_decide_eq_true ha'.2
      have hlev := (levelOf_inLevel S haB).1
      simpa [hlu] using hlev⟩
  have hinj : Set.InjOn F T := by
    intro x hx y hy hF
    have hxT : x ∈ T := by simpa using hx
    have hyT : y ∈ T := by simpa using hy
    have hxex := hT_ex x hxT
    have hyex := hT_ex y hyT
    have hmeq : ∀ u ∈ s,
        Multiset.ofList ((repList S r x).filter (fun a => levelOf S a = u)) =
          Multiset.ofList ((repList S r y).filter (fun a => levelOf S a = u)) := by
      intro u hu
      have hval := congrFun (congrFun hF u) hu
      have hval' := congrArg (fun t : Sym Nat (cu.count u) => (t : Multiset Nat)) hval
      simpa [F, dif_pos hxT, dif_pos hyT] using hval'
    have hxlevels := stratumAll_levels_mem_Icc S hq hp6 hr (hT_sub hxT)
    have hylevels := stratumAll_levels_mem_Icc S hq hp6 hr (hT_sub hyT)
    have hsum := sum_eq_of_level_filters_eq S hxlevels hylevels hmeq
    have hxsum := (repList_spec S hxex).2.2
    have hysum := (repList_spec S hyex).2.2
    rw [hxsum, hysum] at hsum
    exact hsum
  have hcard := Finset.card_le_card_of_injOn F hmaps hinj
  have hUcard : U.card = ∏ u ∈ s, (Nat.choose
      (bCount (profList S) u + cu.count u - 1) (cu.count u)) := by
    simp only [U, Finset.card_pi]
    apply Finset.prod_congr rfl
    intro u hu
    rw [Depth5Bands.card_sym]
    have hB : B u = AStrata S u 1 := rfl
    rw [hB, AStrata_one_card_eq_bCount S hq hp6 (Finset.mem_Icc.mp hu).1]
  calc T.card ≤ U.card := hcard
    _ = ∏ u ∈ s, Nat.choose
          (bCount (profList S) u + cu.count u - 1) (cu.count u) := hUcard
    _ = capOf (profList S) cu := by
          rw [capOf_eq_prod]

end

end Q7Small
end GeneralProfilesD7
