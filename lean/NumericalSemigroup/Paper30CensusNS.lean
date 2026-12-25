import NumericalSemigroup.Paper30CensusTally
import NumericalSemigroup.Paper30KunzBridge
import Mathlib.Data.List.Nodup
import NumericalSemigroup.Paper30OneVar

/-!
# Paper 30: census counts transported to numerical semigroups

This file connects the packed Kunz-code census tally to the actual
`NS` structures and extracts the exact counts used in `prop:d1-census` and
`prop:census-walls`.
-/

open scoped BigOperators

namespace NumericalSemigroup.Paper30.CensusData

/-! ## Tally algebra -/

lemma tallyAdd_zero_right (t : Tally) : tallyAdd t zeroTally = t := by
  cases t; rfl

lemma tallyAdd_zero_left (t : Tally) : tallyAdd zeroTally t = t := by
  cases t; simp [tallyAdd, zeroTally]

lemma tallyAdd_comm (a b : Tally) : tallyAdd a b = tallyAdd b a := by
  cases a; cases b; simp [tallyAdd, Nat.add_comm]

lemma tallyAdd_assoc (a b c : Tally) :
    tallyAdd (tallyAdd a b) c = tallyAdd a (tallyAdd b c) := by
  cases a; cases b; cases c; simp [tallyAdd, Nat.add_assoc]

lemma tallyAdd_tallyOne_left (s : Stats) (a b : Tally) :
    tallyAdd (tallyOne s a) b = tallyAdd a (tallyAdd (tallyOne s zeroTally) b) := by
  cases a; cases b; simp [tallyAdd, tallyOne, zeroTally, Nat.add_assoc, Nat.add_comm,
    Nat.add_left_comm]

lemma foldl_tallyOne_eq (l : List Stats) (t : Tally) :
    l.foldl (fun acc s => tallyOne s acc) t = tallyAdd t (tallyStats l) := by
  induction l generalizing t with
  | nil => simp [tallyStats, tallyAdd_zero_right]
  | cons s l ih =>
      have hcons : tallyStats (s :: l) =
          tallyAdd (tallyOne s zeroTally) (tallyStats l) := by
        unfold tallyStats
        rw [List.foldl_cons, ih (tallyOne s zeroTally)]
        rfl
      rw [hcons, List.foldl_cons, ih (tallyOne s t), tallyAdd_tallyOne_left]

lemma tallyStats_nil : tallyStats [] = zeroTally := rfl

lemma tallyStats_cons (s : Stats) (l : List Stats) :
    tallyStats (s :: l) = tallyAdd (tallyOne s zeroTally) (tallyStats l) := by
  unfold tallyStats
  rw [List.foldl_cons, foldl_tallyOne_eq l (tallyOne s zeroTally)]
  rfl

lemma tallyStats_append (l1 l2 : List Stats) :
    tallyStats (l1 ++ l2) = tallyAdd (tallyStats l1) (tallyStats l2) := by
  unfold tallyStats
  rw [List.foldl_append]
  rw [foldl_tallyOne_eq l2 (List.foldl (fun acc s => tallyOne s acc) zeroTally l1)]
  rfl

lemma tallyStats_censusPairs :
    tallyStats ((censusPairs 13).map statsOfPair) = totalTally13 := by
  unfold totalTally13
  -- censusPairs 13 = flatMap of m=2..14; flatten as concatenation
  have hflat : censusPairs 13 =
      (List.range 13).flatMap (fun m0 =>
        allPairs (m0 + 2) (m0 + 2 - 1) 13 0) := rfl
  rw [hflat]
  -- range 13 = 0..12; rewrite as explicit cons list
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    List.flatMap_cons, List.flatMap_nil, List.append_nil]
  -- We will close by splitting the map over appends and using tallyStats_append
  -- and that each tallyM k is tallyStats of the corresponding mapped list.
  simp only [List.map_append, tallyStats_append]
  rw [show tallyStats ((allPairs 2 1 13 0).map statsOfPair) = tallyM 2 from rfl,
    show tallyStats ((allPairs 3 2 13 0).map statsOfPair) = tallyM 3 from rfl,
    show tallyStats ((allPairs 4 3 13 0).map statsOfPair) = tallyM 4 from rfl,
    show tallyStats ((allPairs 5 4 13 0).map statsOfPair) = tallyM 5 from rfl,
    show tallyStats ((allPairs 6 5 13 0).map statsOfPair) = tallyM 6 from rfl,
    show tallyStats ((allPairs 7 6 13 0).map statsOfPair) = tallyM 7 from rfl,
    show tallyStats ((allPairs 8 7 13 0).map statsOfPair) = tallyM 8 from rfl,
    show tallyStats ((allPairs 9 8 13 0).map statsOfPair) = tallyM 9 from rfl,
    show tallyStats ((allPairs 10 9 13 0).map statsOfPair) = tallyM 10 from rfl,
    show tallyStats ((allPairs 11 10 13 0).map statsOfPair) = tallyM 11 from rfl,
    show tallyStats ((allPairs 12 11 13 0).map statsOfPair) = tallyM 12 from rfl,
    show tallyStats ((allPairs 13 12 13 0).map statsOfPair) = tallyM 13 from rfl,
    show tallyStats ((allPairs 14 13 13 0).map statsOfPair) = tallyM 14 from rfl]


/-! ## Non-duplication of the Kunz-code enumeration -/

lemma allPairs_fst (m : Nat) :
    ∀ (s budget code : Nat) (p : Nat × Nat), p ∈ allPairs m s budget code → p.1 = m := by
  intro s
  induction s with
  | zero =>
      intro budget code p hp
      simp only [allPairs, List.mem_singleton] at hp
      subst p
      rfl
  | succ s ih =>
      intro budget code p hp
      let i := m - s - 1
      have hi_def : m - s - 1 = i := by simp [i]
      unfold allPairs at hp
      rw [hi_def, List.mem_flatMap] at hp
      rcases hp with ⟨v0, hv0mem, hpv⟩
      have hv0lt : v0 < budget := List.mem_range.mp hv0mem
      by_cases hchk : checkAdd m code i (v0 + 1) = true
      · simp only [if_pos hchk] at hpv
        exact ih (budget - (v0 + 1)) (code + (v0 + 1) * 16 ^ i) p hpv
      · simp only [if_neg hchk] at hpv
        simp at hpv

lemma allPairs_xget_lt_cutoff (m : Nat) :
    ∀ (s budget code j : Nat), 1 ≤ m → s ≤ m → code < 16 ^ (m - s) →
      budget ≤ 13 →
      ∀ p ∈ allPairs m s budget code, j < m - s → xget p.2 j = xget code j := by
  intro s
  induction s with
  | zero =>
      intro budget code j hm hs hcode hb p hp hj
      simp only [allPairs, List.mem_singleton] at hp
      subst p
      rfl
  | succ s ih =>
      intro budget code j hm hs hcode hb p hp hj
      let i := m - (s + 1)
      have hi_def : m - s - 1 = i := by
        simp [i]; omega
      have hcode_i : code < 16 ^ i := by simpa [i] using hcode
      have hj_i : j < i := by simpa [i] using hj
      unfold allPairs at hp
      rw [hi_def, List.mem_flatMap] at hp
      rcases hp with ⟨v0, hv0mem, hpv⟩
      have hv0lt : v0 < budget := List.mem_range.mp hv0mem
      let v := v0 + 1
      by_cases hchk : checkAdd m code i v = true
      · simp only [v, if_pos hchk] at hpv
        have hv16 : v < 16 := by omega
        have hcode' : code + v * 16 ^ i < 16 ^ (m - s) := by
          have hpow : m - s = i + 1 := by simp [i]; omega
          rw [hpow]
          exact add_mul_lt_pow_succ code v i hcode_i hv16
        have hle_s : s ≤ m := by omega
        have h := ih (budget - v) (code + v * 16 ^ i) j hm hle_s hcode' (by omega) p hpv
          (by omega)
        rw [h, xget_add_mul_low code v i j hj_i]
      · simp only [v, if_neg hchk] at hpv
        simp at hpv

lemma allPairs_mem_digit (m s budget code i v : Nat)
    (hm : 1 ≤ m) (hs : s ≤ m) (hcut : code < 16 ^ i) (hb : budget ≤ 13)
    (hi : m - s = i + 1) (hv16 : v < 16)
    {p : Nat × Nat} (hp : p ∈ allPairs m s (budget - v) (code + v * 16 ^ i)) :
    xget p.2 i = v := by
  have hcode' : code + v * 16 ^ i < 16 ^ (m - s) := by
    rw [hi]
    exact add_mul_lt_pow_succ code v i hcut hv16
  have h := allPairs_xget_lt_cutoff m s (budget - v) (code + v * 16 ^ i) i hm hs hcode'
    (by omega) p hp (by omega)
  rw [h, xget_add_mul_self code v i hcut hv16]

lemma allPairs_nodup_aux (m : Nat) :
    ∀ (s budget code : Nat), 1 ≤ m → s ≤ m → code < 16 ^ (m - s) →
      budget ≤ 13 → (allPairs m s budget code).Nodup := by
  intro s
  induction s with
  | zero =>
      intro budget code hm hs hcode hb
      simp [allPairs]
  | succ s ih =>
      intro budget code hm hs hcode hb
      have hb13 : budget ≤ 13 := hb
      let i := m - (s + 1)
      have hi_def : m - s - 1 = i := by simp [i]; omega
      have hcode_i : code < 16 ^ i := by simpa [i] using hcode
      have hle_s : s ≤ m := by omega
      have hpow : m - s = i + 1 := by simp [i]; omega
      unfold allPairs
      rw [hi_def]
      rw [List.nodup_flatMap]
      constructor
      · intro v0 hv0mem
        have hv0lt : v0 < budget := List.mem_range.mp hv0mem
        let v := v0 + 1
        show (if checkAdd m code i v then
            allPairs m s (budget - v) (code + v * 16 ^ i) else []).Nodup
        by_cases hchk : checkAdd m code i v = true
        · simp only [if_pos hchk]
          have hv16 : v < 16 := by omega
          have hcode' : code + v * 16 ^ i < 16 ^ (m - s) := by
            rw [hpow]
            exact add_mul_lt_pow_succ code v i hcode_i hv16
          exact ih (budget - v) (code + v * 16 ^ i) hm hle_s hcode' (by omega)
        · simp only [if_neg hchk]
          exact List.nodup_nil
      · rw [List.pairwise_iff_getElem]
        intro a b ha_mem hb_mem hab
        have hla : (List.range budget)[a] = a := List.getElem_range ha_mem
        have hlb : (List.range budget)[b] = b := List.getElem_range hb_mem
        simp only [hla, hlb]
        have hablt : a < b := by simpa using hab
        have ha_budget : a < budget := by simpa using ha_mem
        have hb_budget : b < budget := by simpa using hb_mem
        simp only [Function.onFun]
        rw [List.disjoint_left]
        intro p hp hq
        let va := a + 1
        let vb := b + 1
        have hva16 : va < 16 := by omega
        have hvb16 : vb < 16 := by omega
        have hpa : p ∈ (if checkAdd m code i va then
            allPairs m s (budget - va) (code + va * 16 ^ i) else []) := by
          simpa [va] using hp
        have hpb : p ∈ (if checkAdd m code i vb then
            allPairs m s (budget - vb) (code + vb * 16 ^ i) else []) := by
          simpa [vb] using hq
        by_cases hca : checkAdd m code i va = true
        · by_cases hcb : checkAdd m code i vb = true
          · simp only [if_pos hca] at hpa
            simp only [if_pos hcb] at hpb
            have hda := allPairs_mem_digit m s budget code i va hm hle_s hcode_i hb13 hpow hva16 hpa
            have hdb := allPairs_mem_digit m s budget code i vb hm hle_s hcode_i hb13 hpow hvb16 hpb
            have : va = vb := by rw [← hda, ← hdb]
            omega
          · simp only [if_pos hca] at hpa
            simp only [if_neg hcb] at hpb
            simp at hpb
        · simp only [if_neg hca] at hpa
          simp at hpa

lemma allPairs_nodup (m : Nat) (hm : 1 ≤ m) :
    (allPairs m (m - 1) 13 0).Nodup := by
  have hpos : 0 < 16 ^ (m - (m - 1)) := pow_pos (by norm_num : (0 : Nat) < 16) _
  exact allPairs_nodup_aux m (m - 1) 13 0 hm (by omega) hpos (by omega)

lemma censusPairs_nodup : (censusPairs 13).Nodup := by
  unfold censusPairs
  rw [List.nodup_flatMap]
  constructor
  · intro m0 hm0
    exact allPairs_nodup (m0 + 2) (by omega)
  · rw [List.pairwise_iff_getElem]
    intro a b ha_mem hb_mem hab
    have hla : (List.range 13)[a] = a := List.getElem_range ha_mem
    have hlb : (List.range 13)[b] = b := List.getElem_range hb_mem
    simp only [hla, hlb]
    have hablt : a < b := by simpa using hab
    simp only [Function.onFun]
    rw [List.disjoint_left]
    intro p hp hq
    have hpa : p.1 = a + 2 := allPairs_fst (a + 2) (a + 2 - 1) 13 0 p hp
    have hpb : p.1 = b + 2 := allPairs_fst (b + 2) (b + 2 - 1) 13 0 p hq
    omega



/-! ## Semantic bijection between census rows and numerical semigroups -/

lemma codeK_isKunzList (S : NS) (hg : S.genus ≤ 13) :
    _root_.NumericalSemigroup.Paper30Census.IsKunzList S.mult
      (_root_.NumericalSemigroup.Paper30Census.codeK S) :=
  ((_root_.NumericalSemigroup.Paper30Census.validKunz_eq_true_iff S.mult
    (_root_.NumericalSemigroup.Paper30Census.codeK S)).mp
      (_root_.NumericalSemigroup.Paper30Census.codeK_valid S hg)).1

lemma decodeCode_kunzCode (S : NS) (hg : S.genus ≤ 13) :
    decodeCode S.mult (kunzCode S) =
      _root_.NumericalSemigroup.Paper30Census.codeK S := by
  apply List.ext_getElem
  · simp [decodeCode_length, _root_.NumericalSemigroup.Paper30Census.codeK_length]
  · intro i h1 h2
    have hlen : i < S.mult - 1 := by simpa [decodeCode_length] using h1
    have hi : i + 1 < S.mult := by have := S.mult_pos; omega
    have hleft : (decodeCode S.mult (kunzCode S))[i] =
        xget (kunzCode S) (i + 1) := by
      simp [decodeCode]
    have hright : (_root_.NumericalSemigroup.Paper30Census.codeK S)[i] =
        kunzOf S (i + 1) := by
      have h := _root_.NumericalSemigroup.Paper30Census.codeK_nth S i hlen
      have hck : (_root_.NumericalSemigroup.Paper30Census.codeK S)[i] =
          _root_.NumericalSemigroup.Paper30Census.nthDef
            (_root_.NumericalSemigroup.Paper30Census.codeK S) i :=
        (_root_.NumericalSemigroup.Paper30Census.nthDef_eq_getElem _ h2).symm
      rw [hck, h]
      exact (kunzOf_eq S (by have := S.mult_pos; omega)).symm
    rw [hleft, hright, xget_kunzCode S hg hi]

lemma ns_ext {S T : NS} (h : S.carrier = T.carrier) : S = T := by
  rcases S with ⟨c1, h01, hadd1, hfin1, hex1⟩
  rcases T with ⟨c2, h02, hadd2, hfin2, hex2⟩
  simp only at h
  subst h
  rfl

lemma nsOfCode_congr (m : Nat) {k1 k2 : List Nat}
    (hk1 : _root_.NumericalSemigroup.Paper30Census.IsKunzList m k1)
    (hk2 : _root_.NumericalSemigroup.Paper30Census.IsKunzList m k2)
    (h : k1 = k2) :
    _root_.NumericalSemigroup.Paper30Census.nsOfCode m k1 hk1 =
      _root_.NumericalSemigroup.Paper30Census.nsOfCode m k2 hk2 := by
  cases h
  rfl

lemma nsOfCode_codeK_self (S : NS) (hg : S.genus ≤ 13) :
    _root_.NumericalSemigroup.Paper30Census.nsOfCode S.mult
      (_root_.NumericalSemigroup.Paper30Census.codeK S)
      (codeK_isKunzList S hg) = S := by
  let T := _root_.NumericalSemigroup.Paper30Census.nsOfCode S.mult
    (_root_.NumericalSemigroup.Paper30Census.codeK S) (codeK_isKunzList S hg)
  have hcarr : T.carrier = S.carrier := by
    ext n
    change (_root_.NumericalSemigroup.Paper30Census.Xget S.mult
      (_root_.NumericalSemigroup.Paper30Census.codeK S) (n % S.mult) ≤ n) ↔ n ∈ S
    rw [S.mem_iff_aperyRep_le]
    let r : Fin S.mult := ⟨n % S.mult, Nat.mod_lt n S.mult_pos⟩
    have hX : _root_.NumericalSemigroup.Paper30Census.Xget S.mult
        (_root_.NumericalSemigroup.Paper30Census.codeK S) r.1 = S.aperyRep r := by
      unfold _root_.NumericalSemigroup.Paper30Census.Xget
      by_cases hr0 : r.1 = 0
      · have h0 : S.aperyRep r = 0 := by
          have hreq : r = ⟨0, S.mult_pos⟩ := Fin.ext hr0
          rw [hreq, S.aperyRep_zero]
        rw [if_pos hr0, h0]
      · rw [if_neg hr0]
        have hk := _root_.NumericalSemigroup.Paper30Census.codeK_nth S (r.1 - 1)
          (by omega)
        have hsub : r.1 - 1 + 1 = r.1 := by omega
        have hk' : _root_.NumericalSemigroup.Paper30Census.nthDef
            (_root_.NumericalSemigroup.Paper30Census.codeK S) (r.1 - 1) =
            S.kunzCoord r := by
          simpa [hsub] using hk
        have hrep := S.aperyRep_eq_residue_add_mul_kunz r
        rw [hrep, hk']
        ring
    change _root_.NumericalSemigroup.Paper30Census.Xget S.mult
      (_root_.NumericalSemigroup.Paper30Census.codeK S) r.1 ≤ n ↔ S.aperyRep r ≤ n
    rw [hX]
  exact ns_ext hcarr

lemma nsOfPair_self (S : NS) (hg : S.genus ≤ 13) :
    nsOfPair (S.mult, kunzCode S) (mem_censusPairs_of_NS S hg) = S := by
  unfold nsOfPair
  exact (nsOfCode_congr S.mult (pairIsKunz (mem_censusPairs_of_NS S hg))
    (codeK_isKunzList S hg) (decodeCode_kunzCode S hg)).trans
    (nsOfCode_codeK_self S hg)

lemma nsOfPair_injOn {p q : Nat × Nat} (hp : p ∈ censusPairs 13)
    (hq : q ∈ censusPairs 13)
    (h : nsOfPair p hp = nsOfPair q hq) : p = q := by
  apply Prod.ext
  · have h1 := congrArg NS.mult h
    rw [nsOfPair_mult hp, nsOfPair_mult hq] at h1
    exact h1
  · have h2 := congrArg kunzCode h
    rw [kunzCode_nsOfPair hp, kunzCode_nsOfPair hq] at h2
    exact h2



/-! ## Tally fields as list counts -/

lemma tallyStats_cnt (l : List Stats) : (tallyStats l).cnt = l.length := by
  induction l with
  | nil => rfl
  | cons s l ih =>
      rw [tallyStats_cons]
      simp [tallyAdd, tallyOne, zeroTally, ih, Nat.add_comm]

lemma tallyStats_ell1 (l : List Stats) :
    (tallyStats l).ell1 = l.countP (fun s => decide (s.ell = 1)) := by
  induction l with
  | nil => rfl
  | cons s l ih =>
      rw [tallyStats_cons]
      simp [tallyAdd, tallyOne, zeroTally, ih, List.countP_cons, Nat.add_comm]

lemma tallyStats_cEqM (l : List Stats) :
    (tallyStats l).cEqM = l.countP (fun s => decide (s.c = s.m)) := by
  induction l with
  | nil => rfl
  | cons s l ih =>
      rw [tallyStats_cons]
      simp [tallyAdd, tallyOne, zeroTally, ih, List.countP_cons, Nat.add_comm]

lemma tallyStats_smooth (l : List Stats) :
    (tallyStats l).smooth = l.countP (fun s => decide (s.n = 0)) := by
  induction l with
  | nil => rfl
  | cons s l ih =>
      rw [tallyStats_cons]
      simp [tallyAdd, tallyOne, zeroTally, ih, List.countP_cons, Nat.add_comm]

lemma tallyStats_eEqM (l : List Stats) :
    (tallyStats l).eEqM = l.countP (fun s => decide (s.e = s.m)) := by
  induction l with
  | nil => rfl
  | cons s l ih =>
      rw [tallyStats_cons]
      simp [tallyAdd, tallyOne, zeroTally, ih, List.countP_cons, Nat.add_comm]

lemma tallyStats_wNeg (l : List Stats) :
    (tallyStats l).wNeg = l.countP (fun s => decide (s.e * s.ell < s.c)) := by
  induction l with
  | nil => rfl
  | cons s l ih =>
      rw [tallyStats_cons]
      simp [tallyAdd, tallyOne, zeroTally, ih, List.countP_cons, Nat.add_comm]

lemma tallyStats_wZero (l : List Stats) :
    (tallyStats l).wZero = l.countP (fun s => decide (s.e * s.ell = s.c)) := by
  induction l with
  | nil => rfl
  | cons s l ih =>
      rw [tallyStats_cons]
      simp [tallyAdd, tallyOne, zeroTally, ih, List.countP_cons, Nat.add_comm]

lemma tallyStats_failA (l : List Stats) :
    (tallyStats l).failA =
      l.countP (fun s => decide (s.e < (s.n - 1) * s.dq)) := by
  induction l with
  | nil => rfl
  | cons s l ih =>
      rw [tallyStats_cons]
      simp [tallyAdd, tallyOne, zeroTally, ih, List.countP_cons, Nat.add_comm]

lemma tallyStats_failB (l : List Stats) :
    (tallyStats l).failB = l.countP (fun s => decide (2 * s.e < s.dq)) := by
  induction l with
  | nil => rfl
  | cons s l ih =>
      rw [tallyStats_cons]
      simp [tallyAdd, tallyOne, zeroTally, ih, List.countP_cons, Nat.add_comm]

lemma tallyStats_failC (l : List Stats) :
    (tallyStats l).failC =
      l.countP (fun s => decide (s.e * s.ell < s.n * s.dq)) := by
  induction l with
  | nil => rfl
  | cons s l ih =>
      rw [tallyStats_cons]
      simp [tallyAdd, tallyOne, zeroTally, ih, List.countP_cons, Nat.add_comm]

lemma tallyStats_failD (l : List Stats) :
    (tallyStats l).failD =
      l.countP (fun s => decide (s.e * s.ell < (s.n - 1) * s.dq)) := by
  induction l with
  | nil => rfl
  | cons s l ih =>
      rw [tallyStats_cons]
      simp [tallyAdd, tallyOne, zeroTally, ih, List.countP_cons, Nat.add_comm]

/-! ## The census enumeration as a list of numerical semigroups -/

noncomputable def pairToNS (p : Nat × Nat) : NS :=
  if hp : p ∈ censusPairs 13 then nsOfPair p hp
  else _root_.NumericalSemigroup.NS.ordinaryNS 2 (by norm_num)

lemma pairToNS_of_mem {p : Nat × Nat} (hp : p ∈ censusPairs 13) :
    pairToNS p = nsOfPair p hp := dif_pos hp

noncomputable def censusNSList : List NS :=
  (censusPairs 13).map pairToNS

lemma censusNSList_nodup : censusNSList.Nodup := by
  unfold censusNSList
  rw [List.nodup_map_iff_inj_on censusPairs_nodup]
  intro p hp q hq hpq
  apply nsOfPair_injOn hp hq
  rw [← pairToNS_of_mem hp, ← pairToNS_of_mem hq]
  exact hpq

lemma mem_censusNSList_iff (S : NS) : S ∈ censusNSList ↔ S.genus ≤ 13 := by
  constructor
  · intro hS
    unfold censusNSList at hS
    rw [List.mem_map] at hS
    rcases hS with ⟨p, hp, hpeq⟩
    have hpt : pairToNS p = nsOfPair p hp := pairToNS_of_mem hp
    rw [← hpeq, hpt]
    exact nsOfPair_genus_le hp
  · intro hg
    unfold censusNSList
    rw [List.mem_map]
    have hp : (S.mult, kunzCode S) ∈ censusPairs 13 := mem_censusPairs_of_NS S hg
    refine ⟨(S.mult, kunzCode S), hp, ?_⟩
    rw [pairToNS_of_mem hp, nsOfPair_self S hg]

lemma censusNSList_countP (Q : NS → Bool) (P : Stats → Bool)
    (h : ∀ p (hp : p ∈ censusPairs 13),
      Q (nsOfPair p hp) = P (statsOfPair p)) :
    censusNSList.countP Q = ((censusPairs 13).map statsOfPair).countP P := by
  unfold censusNSList
  rw [List.countP_map, List.countP_map]
  apply List.countP_congr
  intro p hp
  have hpt : pairToNS p = nsOfPair p hp := pairToNS_of_mem hp
  rw [Function.comp_apply, Function.comp_apply, hpt, h p hp]



/-! ## Extracted census counts -/

lemma tally_field_eEqM_census :
    ((censusPairs 13).map statsOfPair).countP (fun s => decide (s.e = s.m)) = 398 := by
  have h := tallyStats_eEqM ((censusPairs 13).map statsOfPair)
  rw [tallyStats_censusPairs, totalTally13_eq_expected] at h
  simpa [expectedTotal13] using h.symm

lemma tally_field_ell1_census :
    ((censusPairs 13).map statsOfPair).countP (fun s => decide (s.ell = 1)) = 13 := by
  have h := tallyStats_ell1 ((censusPairs 13).map statsOfPair)
  rw [tallyStats_censusPairs, totalTally13_eq_expected] at h
  simpa [expectedTotal13] using h.symm

lemma tally_field_cEqM_census :
    ((censusPairs 13).map statsOfPair).countP (fun s => decide (s.c = s.m)) = 13 := by
  have h := tallyStats_cEqM ((censusPairs 13).map statsOfPair)
  rw [tallyStats_censusPairs, totalTally13_eq_expected] at h
  simpa [expectedTotal13] using h.symm

lemma tally_field_smooth_census :
    ((censusPairs 13).map statsOfPair).countP (fun s => decide (s.n = 0)) = 13 := by
  have h := tallyStats_smooth ((censusPairs 13).map statsOfPair)
  rw [tallyStats_censusPairs, totalTally13_eq_expected] at h
  simpa [expectedTotal13] using h.symm

lemma tally_field_wNeg_census :
    ((censusPairs 13).map statsOfPair).countP (fun s => decide (s.e * s.ell < s.c)) = 0 := by
  have h := tallyStats_wNeg ((censusPairs 13).map statsOfPair)
  rw [tallyStats_censusPairs, totalTally13_eq_expected] at h
  simpa [expectedTotal13] using h.symm

lemma tally_field_wZero_census :
    ((censusPairs 13).map statsOfPair).countP (fun s => decide (s.e * s.ell = s.c)) = 50 := by
  have h := tallyStats_wZero ((censusPairs 13).map statsOfPair)
  rw [tallyStats_censusPairs, totalTally13_eq_expected] at h
  simpa [expectedTotal13] using h.symm

lemma tally_field_failA_census :
    ((censusPairs 13).map statsOfPair).countP
      (fun s => decide (s.e < (s.n - 1) * s.dq)) = 2023 := by
  have h := tallyStats_failA ((censusPairs 13).map statsOfPair)
  rw [tallyStats_censusPairs, totalTally13_eq_expected] at h
  simpa [expectedTotal13] using h.symm

lemma tally_field_failB_census :
    ((censusPairs 13).map statsOfPair).countP
      (fun s => decide (2 * s.e < s.dq)) = 8 := by
  have h := tallyStats_failB ((censusPairs 13).map statsOfPair)
  rw [tallyStats_censusPairs, totalTally13_eq_expected] at h
  simpa [expectedTotal13] using h.symm

lemma tally_field_failC_census :
    ((censusPairs 13).map statsOfPair).countP
      (fun s => decide (s.e * s.ell < s.n * s.dq)) = 332 := by
  have h := tallyStats_failC ((censusPairs 13).map statsOfPair)
  rw [tallyStats_censusPairs, totalTally13_eq_expected] at h
  simpa [expectedTotal13] using h.symm

lemma tally_field_failD_census :
    ((censusPairs 13).map statsOfPair).countP
      (fun s => decide (s.e * s.ell < (s.n - 1) * s.dq)) = 129 := by
  have h := tallyStats_failD ((censusPairs 13).map statsOfPair)
  rw [tallyStats_censusPairs, totalTally13_eq_expected] at h
  simpa [expectedTotal13] using h.symm

lemma stats_fields_pair (p : Nat × Nat) (hp : p ∈ censusPairs 13) :
    (statsOfPair p).m = (nsOfPair p hp).mult ∧
    (statsOfPair p).c = (nsOfPair p hp).conductor ∧
    (statsOfPair p).q = (nsOfPair p hp).q ∧
    (statsOfPair p).rho = (nsOfPair p hp).rho ∧
    (statsOfPair p).e = (nsOfPair p hp).embeddingDim ∧
    (statsOfPair p).n = (nsOfPair p hp).Pleft.card ∧
    (statsOfPair p).ell = (nsOfPair p hp).L.card ∧
    (statsOfPair p).pq = (nsOfPair p hp).p (nsOfPair p hp).q ∧
    (statsOfPair p).dq = (nsOfPair p hp).dq := by
  have h := statsFromKunz_pair_eq_ns hp
  unfold statsOfPair
  rw [h]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

lemma censusNSList_length : censusNSList.length = 2413 := by
  unfold censusNSList
  rw [List.length_map]
  have h := tallyStats_cnt ((censusPairs 13).map statsOfPair)
  rw [tallyStats_censusPairs, totalTally13_eq_expected] at h
  simp only [expectedTotal13] at h
  rw [List.length_map] at h
  exact h.symm

lemma census_eEqM : censusNSList.countP
    (fun S => decide (S.embeddingDim = S.mult)) = 398 := by
  rw [censusNSList_countP _ (fun s => decide (s.e = s.m))]
  · exact tally_field_eEqM_census
  · intro p hp
    rcases stats_fields_pair p hp with ⟨hm, hc, hq, hrho, he, hn, hell, hpq, hdq⟩
    simp [he, hm]

lemma census_ell1 : censusNSList.countP
    (fun S => decide (S.L.card = 1)) = 13 := by
  rw [censusNSList_countP _ (fun s => decide (s.ell = 1))]
  · exact tally_field_ell1_census
  · intro p hp
    rcases stats_fields_pair p hp with ⟨hm, hc, hq, hrho, he, hn, hell, hpq, hdq⟩
    simp [hell]

lemma census_cEqM : censusNSList.countP
    (fun S => decide (S.conductor = S.mult)) = 13 := by
  rw [censusNSList_countP _ (fun s => decide (s.c = s.m))]
  · exact tally_field_cEqM_census
  · intro p hp
    rcases stats_fields_pair p hp with ⟨hm, hc, hq, hrho, he, hn, hell, hpq, hdq⟩
    simp [hc, hm]

lemma census_smooth : censusNSList.countP
    (fun S => decide (S.Pleft.card = 0)) = 13 := by
  rw [censusNSList_countP _ (fun s => decide (s.n = 0))]
  · exact tally_field_smooth_census
  · intro p hp
    rcases stats_fields_pair p hp with ⟨hm, hc, hq, hrho, he, hn, hell, hpq, hdq⟩
    simp [hn]

lemma census_wNeg : censusNSList.countP
    (fun S => decide (S.embeddingDim * S.L.card < S.conductor)) = 0 := by
  rw [censusNSList_countP _ (fun s => decide (s.e * s.ell < s.c))]
  · exact tally_field_wNeg_census
  · intro p hp
    rcases stats_fields_pair p hp with ⟨hm, hc, hq, hrho, he, hn, hell, hpq, hdq⟩
    simp [he, hell, hc]

lemma census_wZero : censusNSList.countP
    (fun S => decide (S.embeddingDim * S.L.card = S.conductor)) = 50 := by
  rw [censusNSList_countP _ (fun s => decide (s.e * s.ell = s.c))]
  · exact tally_field_wZero_census
  · intro p hp
    rcases stats_fields_pair p hp with ⟨hm, hc, hq, hrho, he, hn, hell, hpq, hdq⟩
    simp [he, hell, hc]

lemma census_failA : censusNSList.countP
    (fun S => decide (S.embeddingDim < (S.Pleft.card - 1) * S.dq)) = 2023 := by
  rw [censusNSList_countP _ (fun s => decide (s.e < (s.n - 1) * s.dq))]
  · exact tally_field_failA_census
  · intro p hp
    rcases stats_fields_pair p hp with ⟨hm, hc, hq, hrho, he, hn, hell, hpq, hdq⟩
    simp [he, hn, hdq]

lemma census_failB : censusNSList.countP
    (fun S => decide (2 * S.embeddingDim < S.dq)) = 8 := by
  rw [censusNSList_countP _ (fun s => decide (2 * s.e < s.dq))]
  · exact tally_field_failB_census
  · intro p hp
    rcases stats_fields_pair p hp with ⟨hm, hc, hq, hrho, he, hn, hell, hpq, hdq⟩
    simp [he, hdq]

lemma census_failC : censusNSList.countP
    (fun S => decide (S.embeddingDim * S.L.card < S.Pleft.card * S.dq)) = 332 := by
  rw [censusNSList_countP _ (fun s => decide (s.e * s.ell < s.n * s.dq))]
  · exact tally_field_failC_census
  · intro p hp
    rcases stats_fields_pair p hp with ⟨hm, hc, hq, hrho, he, hn, hell, hpq, hdq⟩
    simp [he, hell, hn, hdq]

lemma census_failD : censusNSList.countP
    (fun S => decide (S.embeddingDim * S.L.card < (S.Pleft.card - 1) * S.dq)) = 129 := by
  rw [censusNSList_countP _ (fun s => decide (s.e * s.ell < (s.n - 1) * s.dq))]
  · exact tally_field_failD_census
  · intro p hp
    have hs := stats_fields_pair p hp
    simp [hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2]


end NumericalSemigroup.Paper30.CensusData
