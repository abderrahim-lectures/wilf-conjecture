import NumericalSemigroup.Paper30KunzBase
open NumericalSemigroup
open NumericalSemigroup.Paper30Census
namespace NumericalSemigroup.Paper30Walls

set_option linter.unusedSimpArgs false

lemma countUp_eq_card_filter (n : Nat) (p : Nat → Bool) :
    countUp n p = ((Finset.range n).filter (fun x => p x = true)).card := by
  induction n with
  | zero => simp [countUp]
  | succ n ih =>
      rw [countUp, ih, Finset.range_add_one, Finset.filter_insert]
      cases hp : p n
      · simp
      · simp [Finset.card_insert_of_notMem]

lemma rowOf_c_eq_nsOfCode (m : Nat) (k : List Nat) (hk : IsKunzList m k) :
    (rowOf m k).c = (nsOfCode m k hk).conductor := by
  let S := nsOfCode m k hk
  have h := rowOf_c_eq S
  rw [nsOfCode_codeK m k hk, nsOfCode_mult m k hk] at h
  exact h

lemma L_eq_filter_inCodeS (m : Nat) (k : List Nat) (hk : IsKunzList m k) :
    (nsOfCode m k hk).L =
      (Finset.range (rowOf m k).c).filter (fun x => inCodeS m k x = true) := by
  let S := nsOfCode m k hk
  have hc := rowOf_c_eq_nsOfCode m k hk
  ext x
  rw [NS.mem_L, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hxS, hxlt⟩
    refine ⟨?_, ?_⟩
    · rwa [hc]
    · simp only [inCodeS, decide_eq_true_eq]
      exact (mem_nsOfCode m k hk x).1 hxS
  · rintro ⟨hxlt, hxS⟩
    refine ⟨?_, ?_⟩
    · exact (mem_nsOfCode m k hk x).2 (by simpa [inCodeS] using hxS)
    · rwa [← hc]

lemma rowOf_ell_eq (m : Nat) (k : List Nat) (hk : IsKunzList m k) :
    (rowOf m k).ell = (nsOfCode m k hk).L.card := by
  let S := nsOfCode m k hk
  have hL := L_eq_filter_inCodeS m k hk
  have hcount := countUp_eq_card_filter (rowOf m k).c (inCodeS m k)
  calc (rowOf m k).ell
      = countUp (rowOf m k).c (inCodeS m k) := rfl
    _ = ((Finset.range (rowOf m k).c).filter
          (fun x => inCodeS m k x = true)).card := hcount
    _ = S.L.card := by rw [← hL]


lemma codeXTail_map (m : Nat) (k : List Nat) :
    codeXTail m 0 k = (List.range k.length).map (fun i => Xget m k (i + 1)) := by
  apply List.ext_getElem
  · rw [length_codeXTail, List.length_map, List.length_range]
  · intro i h1 h2
    rw [List.getElem_map, List.getElem_range]
    have hlen : i < k.length := by simpa [length_codeXTail] using h1
    rw [← nthDef_eq_getElem (codeXTail m 0 k) h1]
    rw [nthDef_codeXTail m 0 k hlen]
    unfold Xget
    have hne : i + 1 ≠ 0 := by omega
    rw [if_neg hne, show i + 1 - 1 = i by omega]
    omega

lemma Xget_mod_ns (m : Nat) (k : List Nat) (hk : IsKunzList m k)
    {r : Nat} (hr : r < m) : Xget m k r % m = r :=
  Xget_mod m k (by have := hk.1; omega) hr

lemma Xget_eq_aperyRep_nsOfCode (m : Nat) (k : List Nat) (hk : IsKunzList m k)
    {r : Nat} (hr : r < m) :
    Xget m k r = (nsOfCode m k hk).aperyRep
      ⟨r, by rw [nsOfCode_mult]; exact hr⟩ := by
  let S := nsOfCode m k hk
  have hm : S.mult = m := nsOfCode_mult m k hk
  have hkS : codeK S = k := nsOfCode_codeK m k hk
  have h := Xget_eq_aperyRep S r (by rw [hm]; exact hr)
  simpa [hm, hkS] using h

lemma mem_Xt_iff_apery (m : Nat) (k : List Nat) (hk : IsKunzList m k)
    {x : Nat} :
    x ∈ codeXTail m 0 k ↔ x ∈ (nsOfCode m k hk).apery ∧ x ≠ 0 := by
  let S := nsOfCode m k hk
  have hlen : k.length = m - 1 := hk.2.1
  have hXt : codeXTail m 0 k =
      (List.range (m - 1)).map (fun i => Xget m k (i + 1)) := by
    rw [codeXTail_map, hlen]
  constructor
  · intro hx
    rw [hXt, List.mem_map] at hx
    rcases hx with ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi
    have hr : i + 1 < m := by omega
    have hEq := Xget_eq_aperyRep_nsOfCode m k hk hr
    constructor
    · rw [NS.mem_apery, hEq]
      exact S.aperyRep_apery _
    · intro hzero
      have hmod : Xget m k (i + 1) % m = i + 1 := Xget_mod_ns m k hk hr
      rw [hzero, Nat.zero_mod] at hmod
      omega
  · rintro ⟨hxap, hxne⟩
    have hxeq : x = Xget m k (x % m) := by
      have h := NS.eq_aperyRep_of_mem_apery (S := S) hxap
      have hm : S.mult = m := nsOfCode_mult m k hk
      have hr : x % m < m := Nat.mod_lt x (by have := hk.1; omega)
      have hX := Xget_eq_aperyRep_nsOfCode m k hk hr
      rw [hX]
      simpa [hm] using h
    have hrlt : x % m < m := Nat.mod_lt x (by have := hk.1; omega)
    have hrne : x % m ≠ 0 := by
      intro h0
      apply hxne
      rw [hxeq, h0]
      simp [Xget]
    have hi : x % m - 1 < m - 1 := by omega
    rw [hXt, List.mem_map]
    refine ⟨x % m - 1, List.mem_range.mpr hi, ?_⟩
    have hsucc : x % m - 1 + 1 = x % m := by omega
    rw [hsucc, ← hxeq]

lemma decide_pair_iff (a b x : Nat) :
    decide (a + b == x) = true ↔ a + b = x := by
  simp

lemma hasPairSum_eq_true_iff (l : List Nat) (x : Nat) :
    hasPairSum l x = true ↔ ∃ a ∈ l, ∃ b ∈ l, a + b = x := by
  induction l with
  | nil => simp [hasPairSum]
  | cons a t ih =>
      change (decide (a + a == x) || t.any (fun b => decide (a + b == x)) ||
        hasPairSum t x) = true ↔ _
      rw [Bool.or_eq_true, Bool.or_eq_true]
      constructor
      · rintro ((ha | hany) | hrec)
        · exact ⟨a, List.mem_cons_self .., a, List.mem_cons_self ..,
            (decide_pair_iff a a x).1 ha⟩
        · rw [List.any_eq_true] at hany
          rcases hany with ⟨b, hb, hdec⟩
          exact ⟨a, List.mem_cons_self .., b, List.mem_cons_of_mem _ hb,
            (decide_pair_iff a b x).1 hdec⟩
        · rcases ih.1 hrec with ⟨c, hc, d, hd, hsum⟩
          exact ⟨c, List.mem_cons_of_mem _ hc, d, List.mem_cons_of_mem _ hd, hsum⟩
      · rintro ⟨c, hc, d, hd, hsum⟩
        rw [List.mem_cons] at hc hd
        rcases hc with hc | hc
        · subst c
          rcases hd with hd | hd
          · subst d
            left; left; exact (decide_pair_iff a a x).2 hsum
          · left; right; rw [List.any_eq_true]
            exact ⟨d, hd, (decide_pair_iff a d x).2 hsum⟩
        · rcases hd with hd | hd
          · subst d
            left; right; rw [List.any_eq_true]
            exact ⟨c, hc, (decide_pair_iff a c x).2 (by omega)⟩
          · right; exact ih.2 ⟨c, hc, d, hd, hsum⟩

lemma mem_primFilter_iff (xs : List Nat) (x : Nat) :
    x ∈ primFilter xs ↔ x ∈ xs ∧ ¬ ∃ a ∈ xs, ∃ b ∈ xs, a + b = x := by
  unfold primFilter
  rw [List.mem_filter]
  constructor
  · rintro ⟨hx, hnot⟩
    refine ⟨hx, ?_⟩
    intro hex
    have ht := (hasPairSum_eq_true_iff xs x).2 hex
    simp [ht] at hnot
  · rintro ⟨hx, hno⟩
    refine ⟨hx, ?_⟩
    cases h : hasPairSum xs x with
    | false => simp
    | true => exfalso; exact hno ((hasPairSum_eq_true_iff xs x).1 h)

lemma mem_primitives_iff_apery_pair (S : NS) {x : Nat} :
    x ∈ S.primitives ↔ x = S.mult ∨
      (x ∈ S.apery ∧ x ≠ 0 ∧
        ¬ ∃ a ∈ S.apery, ∃ b ∈ S.apery, a ≠ 0 ∧ b ≠ 0 ∧ a + b = x) := by
  rw [NS.mem_primitives]
  constructor
  · intro hx
    by_cases hxm : x = S.mult
    · exact Or.inl hxm
    · right
      have hSx : x ∈ S := hx.1
      have hxpos : 0 < x := hx.2.1
      have hxne : x ≠ 0 := Nat.ne_of_gt hxpos
      have hmle : S.mult ≤ x := S.mult_le hSx hxpos
      have hxgt : S.mult < x := lt_of_le_of_ne hmle (Ne.symm hxm)
      have hxap : x ∈ S.apery := by
        rw [NS.mem_apery]
        refine ⟨hSx, Or.inr ?_⟩
        intro hsub
        have hpos : 0 < x - S.mult := Nat.sub_pos_of_lt hxgt
        have hdec : x = S.mult + (x - S.mult) := (Nat.add_sub_cancel' hmle).symm
        exact hx.2.2 S.mult (x - S.mult) S.mult_mem hsub S.mult_pos hpos hdec
      refine ⟨hxap, hxne, ?_⟩
      rintro ⟨a, ha, b, hb, hane, hbne, hsum⟩
      have haS : a ∈ S := ((NS.mem_apery).1 ha).1
      have hbS : b ∈ S := ((NS.mem_apery).1 hb).1
      have hapos : 0 < a := Nat.pos_of_ne_zero hane
      have hbpos : 0 < b := Nat.pos_of_ne_zero hbne
      exact hx.2.2 a b haS hbS hapos hbpos (by omega)
  · intro h
    rcases h with hxm | ⟨hxap, hxne, hno⟩
    · subst hxm
      refine ⟨S.mult_mem, S.mult_pos, ?_⟩
      intro y z hy hz hyp hzp hEq
      have hym := S.mult_le hy hyp
      have hzm := S.mult_le hz hzp
      omega
    · have hA := (NS.mem_apery).1 hxap
      have hSx : x ∈ S := hA.1
      have hxpos : 0 < x := Nat.pos_of_ne_zero hxne
      refine ⟨hSx, hxpos, ?_⟩
      intro y z hy hz hyp hzp hEq
      have hmle_x : S.mult ≤ x := S.mult_le hSx hxpos
      have hxm_not_lt : ¬ x < S.mult := Nat.not_lt_of_ge hmle_x
      have hxsub : x - S.mult ∉ S := by
        rcases hA.2 with hlt | hnot
        · exact absurd hlt hxm_not_lt
        · exact hnot
      have hmle_y : S.mult ≤ y := S.mult_le hy hyp
      have hyap : y ∈ S.apery := by
        rw [NS.mem_apery]
        refine ⟨hy, Or.inr ?_⟩
        intro hysub
        apply hxsub
        have hEq' : (y - S.mult) + z = x - S.mult := by omega
        rw [← hEq']
        exact S.add_mem hysub hz
      have hzap : z ∈ S.apery := by
        rw [NS.mem_apery]
        refine ⟨hz, ?_⟩
        have hmle_z : S.mult ≤ z := S.mult_le hz hzp
        by_cases hlt : z < S.mult
        · exact Or.inl hlt
        · have hmlez' : S.mult ≤ z := Nat.le_of_not_gt hlt
          refine Or.inr ?_
          intro hzsub
          apply hxsub
          have hEq' : y + (z - S.mult) = x - S.mult := by omega
          rw [← hEq']
          exact S.add_mem hy hzsub
      exact hno ⟨y, hyap, z, hzap, Nat.ne_of_gt hyp, Nat.ne_of_gt hzp, by omega⟩

lemma mem_primitives_nsOfCode_iff (m : Nat) (k : List Nat) (hk : IsKunzList m k)
    {x : Nat} :
    x ∈ (nsOfCode m k hk).primitives ↔
      x = m ∨ x ∈ primFilter (codeXTail m 0 k) := by
  let S := nsOfCode m k hk
  have hm : S.mult = m := nsOfCode_mult m k hk
  constructor
  · intro hx
    have h := (mem_primitives_iff_apery_pair S).1 hx
    rcases h with hxm | ⟨hxap, hxne, hno⟩
    · left; rwa [hm] at hxm
    · right
      rw [mem_primFilter_iff]
      refine ⟨?_, ?_⟩
      · rw [mem_Xt_iff_apery m k hk]
        exact ⟨hxap, hxne⟩
      · rintro ⟨a, haXt, b, hbXt, hsum⟩
        have ha := (mem_Xt_iff_apery m k hk).1 haXt
        have hb := (mem_Xt_iff_apery m k hk).1 hbXt
        exact hno ⟨a, ha.1, b, hb.1, ha.2, hb.2, hsum⟩
  · intro h
    rcases h with hxm | hxpf
    · apply (mem_primitives_iff_apery_pair S).2
      left; rwa [hm]
    · have hpf := (mem_primFilter_iff (codeXTail m 0 k) x).1 hxpf
      have hxXt := (mem_Xt_iff_apery m k hk).1 hpf.1
      apply (mem_primitives_iff_apery_pair S).2
      right
      refine ⟨hxXt.1, hxXt.2, ?_⟩
      rintro ⟨a, haap, b, hbap, hane, hbne, hsum⟩
      exact hpf.2 ⟨a, (mem_Xt_iff_apery m k hk).2 ⟨haap, hane⟩,
        b, (mem_Xt_iff_apery m k hk).2 ⟨hbap, hbne⟩, hsum⟩

lemma Xt_nodup (m : Nat) (k : List Nat) (hk : IsKunzList m k) :
    (codeXTail m 0 k).Nodup := by
  have hlen : k.length = m - 1 := hk.2.1
  have hXt : codeXTail m 0 k =
      (List.range (m - 1)).map (fun i => Xget m k (i + 1)) := by
    rw [codeXTail_map, hlen]
  rw [hXt, List.nodup_map_iff_inj_on List.nodup_range]
  intro i hi j hj hij
  rw [List.mem_range] at hi hj
  have hmi : Xget m k (i + 1) % m = i + 1 :=
    Xget_mod_ns m k hk (by omega)
  have hmj : Xget m k (j + 1) % m = j + 1 :=
    Xget_mod_ns m k hk (by omega)
  have hres : (Xget m k (i + 1)) % m = (Xget m k (j + 1)) % m := by rw [hij]
  omega

lemma card_primitives_nsOfCode (m : Nat) (k : List Nat) (hk : IsKunzList m k) :
    (nsOfCode m k hk).primitives.card =
      1 + (primFilter (codeXTail m 0 k)).length := by
  let S := nsOfCode m k hk
  have hm : S.mult = m := nsOfCode_mult m k hk
  have hset : S.primitives = insert S.mult (primFilter (codeXTail m 0 k)).toFinset := by
    ext x
    rw [Finset.mem_insert, List.mem_toFinset]
    constructor
    · intro hx
      have h := (mem_primitives_nsOfCode_iff m k hk).1 hx
      rcases h with hxm | hxp
      · left; rw [hm]; exact hxm
      · right; exact hxp
    · rintro (hxm | hxp)
      · apply (mem_primitives_nsOfCode_iff m k hk).2
        left; rw [← hm]; exact hxm
      · apply (mem_primitives_nsOfCode_iff m k hk).2
        right; exact hxp
  have hnot : S.mult ∉ (primFilter (codeXTail m 0 k)).toFinset := by
    rw [List.mem_toFinset, mem_primFilter_iff]
    rintro ⟨hxpf, -⟩
    have hxt : m ∈ codeXTail m 0 k := by rwa [hm] at hxpf
    have hlen : k.length = m - 1 := hk.2.1
    have hXt : codeXTail m 0 k =
        (List.range (m - 1)).map (fun i => Xget m k (i + 1)) := by
      rw [codeXTail_map, hlen]
    rw [hXt, List.mem_map] at hxt
    rcases hxt with ⟨i, hi, hEq⟩
    rw [List.mem_range] at hi
    have hmodi := Xget_mod_ns m k hk (show i + 1 < m by omega)
    rw [hEq, Nat.mod_self] at hmodi
    omega
  have hnodup : (primFilter (codeXTail m 0 k)).Nodup :=
    List.filter_sublist.nodup (Xt_nodup m k hk)
  rw [hset, Finset.card_insert_of_notMem hnot,
    List.toFinset_card_of_nodup hnodup]
  omega


end NumericalSemigroup.Paper30Walls

namespace NumericalSemigroup.Paper30Walls

lemma toFinset_filter_eq (l : List Nat) (p : Nat → Prop) [DecidablePred p] :
    l.toFinset.filter p = (l.filter (fun x => decide (p x))).toFinset := by
  ext x
  simp [List.mem_filter]

lemma card_filter_insert_toFinset (m : Nat) (l : List Nat)
    (hl : l.Nodup) (hm : m ∉ l) (p : Nat → Prop) [DecidablePred p] :
    ((insert m l.toFinset).filter p).card =
      (if p m then 1 else 0) + (l.filter (fun x => decide (p x))).length := by
  rw [Finset.filter_insert]
  by_cases hpm : p m
  · rw [if_pos hpm]
    have hmnot : m ∉ l.toFinset.filter p := by
      simp [List.mem_toFinset, hm]
    rw [Finset.card_insert_of_notMem hmnot, toFinset_filter_eq,
      List.toFinset_card_of_nodup (List.filter_sublist.nodup hl)]
    rw [if_pos hpm]
    omega
  · rw [if_neg hpm]
    rw [toFinset_filter_eq,
      List.toFinset_card_of_nodup (List.filter_sublist.nodup hl)]
    rw [if_neg hpm]
    omega

lemma primitives_eq_insert_nsOfCode (m : Nat) (k : List Nat) (hk : IsKunzList m k) :
    (nsOfCode m k hk).primitives =
      insert (nsOfCode m k hk).mult (primFilter (codeXTail m 0 k)).toFinset := by
  let S := nsOfCode m k hk
  have hm : S.mult = m := nsOfCode_mult m k hk
  ext x
  rw [Finset.mem_insert, List.mem_toFinset]
  constructor
  · intro hx
    have h := (mem_primitives_nsOfCode_iff m k hk).1 hx
    rcases h with hxm | hxp
    · left; rw [hm]; exact hxm
    · right; exact hxp
  · rintro (hxm | hxp)
    · apply (mem_primitives_nsOfCode_iff m k hk).2
      left; rw [← hm]; exact hxm
    · apply (mem_primitives_nsOfCode_iff m k hk).2
      right; exact hxp

lemma mult_not_mem_primFilter_nsOfCode (m : Nat) (k : List Nat) (hk : IsKunzList m k) :
    (nsOfCode m k hk).mult ∉ primFilter (codeXTail m 0 k) := by
  let S := nsOfCode m k hk
  have hm : S.mult = m := nsOfCode_mult m k hk
  intro hmem
  rw [mem_primFilter_iff] at hmem
  have hmemxt : S.mult ∈ codeXTail m 0 k := hmem.1
  have hxt : m ∈ codeXTail m 0 k := by rwa [hm] at hmemxt
  have hlen : k.length = m - 1 := hk.2.1
  have hXt : codeXTail m 0 k =
      (List.range (m - 1)).map (fun i => Xget m k (i + 1)) := by
    rw [codeXTail_map, hlen]
  rw [hXt, List.mem_map] at hxt
  rcases hxt with ⟨i, hi, hEq⟩
  rw [List.mem_range] at hi
  have hmodi := Xget_mod_ns m k hk (show i + 1 < m by omega)
  rw [hEq, Nat.mod_self] at hmodi
  omega

lemma primFilter_nodup (m : Nat) (k : List Nat) (hk : IsKunzList m k) :
    (primFilter (codeXTail m 0 k)).Nodup :=
  List.filter_sublist.nodup (Xt_nodup m k hk)

lemma card_Pleft_nsOfCode (m : Nat) (k : List Nat) (hk : IsKunzList m k) :
    (nsOfCode m k hk).Pleft.card =
      (if m < (nsOfCode m k hk).conductor then 1 else 0) +
        ((primFilter (codeXTail m 0 k)).filter
          (fun x => decide (x < (nsOfCode m k hk).conductor))).length := by
  let S := nsOfCode m k hk
  have hm : S.mult = m := nsOfCode_mult m k hk
  have hP : S.Pleft = S.primitives.filter (fun x => x < S.conductor) := rfl
  rw [hP, primitives_eq_insert_nsOfCode m k hk]
  have hcard := card_filter_insert_toFinset S.mult (primFilter (codeXTail m 0 k))
    (primFilter_nodup m k hk) (mult_not_mem_primFilter_nsOfCode m k hk)
    (fun x => x < S.conductor)
  rw [hcard]
  simp only [hm]
  rfl

lemma Plevel_q_eq_filter_primitives (S : NS) :
    S.Plevel S.q = S.primitives.filter (fun x => S.conductor ≤ x) := by
  ext x
  rw [NS.mem_Plevel, Finset.mem_filter]
  constructor
  · rintro ⟨hxS, hlev, hprim⟩
    exact ⟨hprim, ((NS.inLevel_q_iff S).1 hlev).1⟩
  · rintro ⟨hprim, hc⟩
    refine ⟨((NS.mem_primitives).1 hprim).1, ?_, hprim⟩
    exact (NS.inLevel_q_iff S).2
      ⟨hc, S.primitive_lt_conductor_add_mult ((NS.mem_primitives).1 hprim)⟩

lemma card_p_q_nsOfCode (m : Nat) (k : List Nat) (hk : IsKunzList m k) :
    (nsOfCode m k hk).p (nsOfCode m k hk).q =
      (if (nsOfCode m k hk).conductor ≤ m then 1 else 0) +
        ((primFilter (codeXTail m 0 k)).filter
          (fun x => decide ((nsOfCode m k hk).conductor ≤ x))).length := by
  let S := nsOfCode m k hk
  have hm : S.mult = m := nsOfCode_mult m k hk
  have hp : S.p S.q = (S.Plevel S.q).card := rfl
  rw [hp, Plevel_q_eq_filter_primitives S]
  rw [primitives_eq_insert_nsOfCode m k hk]
  have hcard := card_filter_insert_toFinset S.mult (primFilter (codeXTail m 0 k))
    (primFilter_nodup m k hk) (mult_not_mem_primFilter_nsOfCode m k hk)
    (fun x => S.conductor ≤ x)
  rw [hcard]
  simp only [hm]
  rfl

lemma rowOf_n_eq (m : Nat) (k : List Nat) (hk : IsKunzList m k) :
    (rowOf m k).n = (nsOfCode m k hk).Pleft.card := by
  let S := nsOfCode m k hk
  have hc : (rowOf m k).c = S.conductor := rowOf_c_eq_nsOfCode m k hk
  have hform := card_Pleft_nsOfCode m k hk
  change (if m < (rowOf m k).c then 1 else 0) +
      ((primFilter (codeXTail m 0 k)).filter
        (fun x => decide (x < (rowOf m k).c))).length = S.Pleft.card
  rw [hc, hform]

lemma rowOf_pq_eq (m : Nat) (k : List Nat) (hk : IsKunzList m k) :
    (rowOf m k).pq = (nsOfCode m k hk).p (nsOfCode m k hk).q := by
  let S := nsOfCode m k hk
  have hc : (rowOf m k).c = S.conductor := rowOf_c_eq_nsOfCode m k hk
  have hform := card_p_q_nsOfCode m k hk
  change (if (rowOf m k).c ≤ m then 1 else 0) +
      ((primFilter (codeXTail m 0 k)).filter
        (fun x => decide ((rowOf m k).c ≤ x))).length = S.p S.q
  rw [hc, hform]

lemma rowOf_dq_eq (m : Nat) (k : List Nat) (hk : IsKunzList m k) :
    (rowOf m k).dq = (nsOfCode m k hk).dq := by
  let S := nsOfCode m k hk
  have hp := rowOf_pq_eq m k hk
  have hsum := NS.p_q_add_dq S
  have hm : S.mult = m := nsOfCode_mult m k hk
  have hsum' : S.p S.q + S.dq = m := by simpa [hm] using hsum
  change m - (rowOf m k).pq = S.dq
  rw [hp]
  change m - S.p S.q = S.dq
  omega

lemma rowOf_q_eq (m : Nat) (k : List Nat) (hk : IsKunzList m k) :
    (rowOf m k).q = (nsOfCode m k hk).q := by
  let S := nsOfCode m k hk
  have hc : (rowOf m k).c = S.conductor := rowOf_c_eq_nsOfCode m k hk
  have hm : S.mult = m := nsOfCode_mult m k hk
  change ((rowOf m k).c + m - 1) / m = S.q
  rw [hc]
  unfold NS.q
  rw [hm]

lemma rowOf_rho_eq (m : Nat) (k : List Nat) (hk : IsKunzList m k) :
    (rowOf m k).rho = (nsOfCode m k hk).rho := by
  let S := nsOfCode m k hk
  have hc : (rowOf m k).c = S.conductor := rowOf_c_eq_nsOfCode m k hk
  have hq := rowOf_q_eq m k hk
  have hm : S.mult = m := nsOfCode_mult m k hk
  change (rowOf m k).q * m - (rowOf m k).c = S.rho
  rw [hq, hc]
  unfold NS.rho
  rw [hm]

lemma rowOf_e_eq (m : Nat) (k : List Nat) (hk : IsKunzList m k) :
    (rowOf m k).e = (nsOfCode m k hk).embeddingDim := by
  let S := nsOfCode m k hk
  have hcard := card_primitives_nsOfCode m k hk
  change 1 + (primFilter (codeXTail m 0 k)).length = S.embeddingDim
  rw [← hcard]
  rfl

lemma rowOf_W_eq (m : Nat) (k : List Nat) (hk : IsKunzList m k) :
    (rowOf m k).W = (nsOfCode m k hk).W := by
  let S := nsOfCode m k hk
  have he := rowOf_e_eq m k hk
  have hell := rowOf_ell_eq m k hk
  have hc := rowOf_c_eq_nsOfCode m k hk
  change ((rowOf m k).e : Int) * ((rowOf m k).ell : Int) - ((rowOf m k).c : Int) = S.W
  rw [he, hell, hc]
  rfl

lemma rowOf_W0_eq (m : Nat) (k : List Nat) (hk : IsKunzList m k) :
    (rowOf m k).W0 = (nsOfCode m k hk).W0 := by
  let S := nsOfCode m k hk
  have hn := rowOf_n_eq m k hk
  have hell := rowOf_ell_eq m k hk
  have hq := rowOf_q_eq m k hk
  have hdq := rowOf_dq_eq m k hk
  have hrho := rowOf_rho_eq m k hk
  change ((rowOf m k).n : Int) * ((rowOf m k).ell : Int) -
      ((rowOf m k).q : Int) * ((rowOf m k).dq : Int) + ((rowOf m k).rho : Int) = S.W0
  rw [hn, hell, hq, hdq, hrho]
  rfl

end NumericalSemigroup.Paper30Walls
