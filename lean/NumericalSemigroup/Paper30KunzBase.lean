import NumericalSemigroup.Paper28Foundation

/-!
# Paper 30 exact census: Kunz-code layer

Computable Kunz-vector data and the semantic bridge between Kunz codes and
`NumericalSemigroup.NS`.  All arithmetic is exact `Nat`/`Int`.
-/

set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace NumericalSemigroup
namespace Paper30Census

open scoped BigOperators

/-! ## Computable Kunz codes and rows -/

def sumL : List Nat → Nat
| [] => 0
| a::t => a + sumL t

def allPos : List Nat → Bool
| [] => true
| a::t => decide (1 ≤ a) && allPos t

def validKunz (m : Nat) (k : List Nat) : Bool :=
  decide (2 ≤ m) && decide (k.length = m - 1) && allPos k && decide (sumL k ≤ 13) &&
  (List.range (m-1)).all (fun i =>
    (List.range (m-1)).all (fun j =>
      if i+1 + (j+1) < m then decide (k[i]! + k[j]! ≥ k[i+j+1]!) else true)) &&
  (List.range (m-1)).all (fun i =>
    (List.range (m-1)).all (fun j =>
      if i+1 + (j+1) > m then decide (k[i]! + k[j]! + 1 ≥ k[i+j+1-m]!) else true))

def compsPos : Nat → Nat → List (List Nat)
| 0, _ => [[]]
| l+1, B =>
    if B < l+1 then []
    else
      (List.range (B - l)).foldr
        (fun v acc => (compsPos l (B - (v+1))).map (fun r => (v+1)::r) ++ acc) []

def nthDef : List Nat → Nat → Nat
| [], _ => 0
| a::_, 0 => a
| _::t, r+1 => nthDef t r

def codeXTail (m : Nat) : Nat → List Nat → List Nat
| _, [] => []
| r, a::t => (m * a + (r + 1)) :: codeXTail m (r + 1) t

def maxL : List Nat → Nat
| [] => 0
| a::t => max a (maxL t)

def hasPairSum : List Nat → Nat → Bool
| [], _ => false
| a::t, x => decide (a + a == x) || t.any (fun b => decide (a + b == x)) || hasPairSum t x

def primFilter (xs : List Nat) : List Nat :=
  xs.filter (fun x => !(hasPairSum xs x))

def countUp : Nat → (Nat → Bool) → Nat
| 0, _ => 0
| n+1, p => countUp n p + (if p n then 1 else 0)

structure Row where
  m : Nat
  c : Nat
  q : Nat
  rho : Nat
  e : Nat
  n : Nat
  ell : Nat
  dq : Nat
  pq : Nat
  W : Int
  W0 : Int
deriving DecidableEq, Repr

def Xget (m : Nat) (k : List Nat) (r : Nat) : Nat :=
  if r = 0 then 0 else m * nthDef k (r - 1) + r

def inCodeS (m : Nat) (k : List Nat) (x : Nat) : Bool :=
  decide (Xget m k (x % m) ≤ x)

def rowOf (m : Nat) (k : List Nat) : Row :=
  let Xt := codeXTail m 0 k
  let mx := maxL Xt
  let c := mx - m + 1
  let q := (c + m - 1) / m
  let rho := q * m - c
  let ell := countUp c (inCodeS m k)
  let prims := primFilter Xt
  let e := 1 + prims.length
  let n := (if m < c then 1 else 0) + (prims.filter (fun x => decide (x < c))).length
  let pq := (if c ≤ m then 1 else 0) + (prims.filter (fun x => decide (c ≤ x))).length
  let dq := m - pq
  let W : Int := (e : Int) * (ell : Int) - (c : Int)
  let W0 : Int := (n : Int) * (ell : Int) - (q : Int) * (dq : Int) + (rho : Int)
  ⟨m,c,q,rho,e,n,ell,dq,pq,W,W0⟩

def validCodesM (m : Nat) : List (Nat × List Nat) :=
  ((compsPos (m-1) 13).filter (fun k => validKunz m k)).map (fun k => (m,k))

def validCodes : List (Nat × List Nat) :=
  (List.range 13).foldr (fun i acc => validCodesM (i+2) ++ acc) []

def rowsM (m : Nat) : List Row := (validCodesM m).map (fun p => rowOf p.1 p.2)

def allRows : List Row := validCodes.map (fun p => rowOf p.1 p.2)

/-! ## Basic list arithmetic -/

lemma nthDef_eq_getElem (l : List Nat) {i : Nat} (h : i < l.length) :
    nthDef l i = l[i] := by
  induction l generalizing i with
  | nil => simp at h
  | cons a t ih =>
      cases i with
      | zero => simp [nthDef]
      | succ i =>
          simp only [nthDef, List.getElem_cons_succ]
          exact ih (by simpa using h)

lemma nthDef_ofFn {n : Nat} (f : Fin n → Nat) {i : Nat} (h : i < n) :
    nthDef (List.ofFn f) i = f ⟨i, h⟩ := by
  have hlen : i < (List.ofFn f).length := by simpa using h
  rw [nthDef_eq_getElem (List.ofFn f) hlen]
  exact List.getElem_ofFn hlen

lemma nthDef_codeXTail (m r : Nat) (l : List Nat) {i : Nat} (hi : i < l.length) :
    nthDef (codeXTail m r l) i = m * nthDef l i + (r + i + 1) := by
  induction l generalizing r i with
  | nil => simp at hi
  | cons a t ih =>
      cases i with
      | zero => simp [nthDef, codeXTail]
      | succ i =>
          simp only [nthDef, codeXTail]
          rw [ih (r := r + 1) (i := i) (by simpa using hi)]
          ring

lemma nthDef_le_maxL (l : List Nat) {i : Nat} (hi : i < l.length) :
    nthDef l i ≤ maxL l := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
      cases i with
      | zero =>
          simp only [nthDef, maxL]
          exact le_max_left _ _
      | succ i =>
          simp only [nthDef, maxL]
          exact le_trans (ih (by simpa using hi)) (le_max_right _ _)

lemma maxL_cons (a : Nat) (t : List Nat) : maxL (a::t) = max a (maxL t) := rfl

/-! ## Semantic Kunz predicate -/

/-- The Kunz inequalities on a list `k` of length `m - 1`, indexed from 0. -/
def IsKunzList (m : Nat) (k : List Nat) : Prop :=
  2 ≤ m ∧ k.length = m - 1 ∧
  (∀ i, i < k.length → 1 ≤ nthDef k i) ∧
  (∀ i j, i < m - 1 → j < m - 1 → i + 1 + (j + 1) < m →
      nthDef k i + nthDef k j ≥ nthDef k (i + j + 1)) ∧
  (∀ i j, i < m - 1 → j < m - 1 → i + 1 + (j + 1) > m →
      nthDef k i + nthDef k j + 1 ≥ nthDef k (i + j + 1 - m))

lemma allPos_eq_true_iff : ∀ (l : List Nat),
    allPos l = true ↔ ∀ i, i < l.length → 1 ≤ nthDef l i
  | [] => by simp [allPos]
  | a::t => by
      constructor
      · intro h i hi
        simp only [allPos, Bool.and_eq_true, decide_eq_true_eq] at h
        cases i with
        | zero => simpa [nthDef] using h.1
        | succ i =>
            have := (allPos_eq_true_iff t).1 h.2 i (by simpa using hi)
            simpa [nthDef] using this
      · intro h
        simp only [allPos, Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · simpa [nthDef] using h 0 (by simp)
        · apply (allPos_eq_true_iff t).2
          intro i hi
          simpa [nthDef] using h (i+1) (by simp; exact hi)


lemma getElem!_eq_nthDef (k : List Nat) {i : Nat} (hi : i < k.length) :
    k[i]! = nthDef k i := by
  rw [show k[i]! = k[i] by simp [hi], nthDef_eq_getElem k hi]

lemma validKunz_eq_true_iff (m : Nat) (k : List Nat) :
    validKunz m k = true ↔ IsKunzList m k ∧ sumL k ≤ 13 := by
  unfold validKunz IsKunzList
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range]
  constructor
  · rintro ⟨⟨⟨⟨⟨h2, hlen⟩, hpos⟩, hsum⟩, hlt⟩, hgt⟩
    refine ⟨⟨h2, hlen, (allPos_eq_true_iff k).1 hpos, ?_, ?_⟩, hsum⟩
    · intro i j hi hj hij
      have hcond := hlt i hi j hj
      rw [if_pos hij] at hcond
      rw [getElem!_eq_nthDef k (by rw [hlen]; omega),
        getElem!_eq_nthDef k (by rw [hlen]; omega),
        getElem!_eq_nthDef k (by rw [hlen]; omega)] at hcond
      simpa [decide_eq_true_eq] using hcond
    · intro i j hi hj hij
      have hcond := hgt i hi j hj
      rw [if_pos hij] at hcond
      rw [getElem!_eq_nthDef k (by rw [hlen]; omega),
        getElem!_eq_nthDef k (by rw [hlen]; omega),
        getElem!_eq_nthDef k (by rw [hlen]; omega)] at hcond
      simpa [decide_eq_true_eq] using hcond
  · rintro ⟨⟨h2, hlen, hpos, hlt, hgt⟩, hsum⟩
    refine ⟨⟨⟨⟨⟨h2, hlen⟩, (allPos_eq_true_iff k).2 hpos⟩, hsum⟩, ?_⟩, ?_⟩
    · intro i hi j hj
      by_cases hij : i + 1 + (j + 1) < m
      · rw [if_pos hij]
        have h := hlt i j hi hj hij
        have hk1 : i < k.length := by rw [hlen]; omega
        have hk2 : j < k.length := by rw [hlen]; omega
        have hk3 : i + j + 1 < k.length := by rw [hlen]; omega
        simp only [decide_eq_true_eq]
        rw [getElem!_eq_nthDef k hk1, getElem!_eq_nthDef k hk2,
          getElem!_eq_nthDef k hk3]
        exact h
      · rw [if_neg hij]
    · intro i hi j hj
      by_cases hij : i + 1 + (j + 1) > m
      · rw [if_pos hij]
        have h := hgt i j hi hj hij
        have hk1 : i < k.length := by rw [hlen]; omega
        have hk2 : j < k.length := by rw [hlen]; omega
        have hk3 : i + j + 1 - m < k.length := by rw [hlen]; omega
        simp only [decide_eq_true_eq]
        rw [getElem!_eq_nthDef k hk1, getElem!_eq_nthDef k hk2,
          getElem!_eq_nthDef k hk3]
        exact h
      · rw [if_neg hij]

lemma length_codeXTail (m r : Nat) (l : List Nat) :
    (codeXTail m r l).length = l.length := by
  induction l generalizing r with
  | nil => rfl
  | cons a t ih => simp [codeXTail, ih]

noncomputable def codeK (S : NS) : List Nat :=
  List.ofFn (fun i : Fin (S.mult - 1) =>
    S.kunzCoord ⟨i.1 + 1, by
      have hle := i.2
      have hm := S.mult_pos
      omega⟩)

lemma codeK_length (S : NS) : (codeK S).length = S.mult - 1 := by
  simp [codeK]

lemma codeK_nth (S : NS) (i : Nat) (hi : i < S.mult - 1) :
    nthDef (codeK S) i = S.kunzCoord ⟨i + 1, by
      have hm := S.mult_pos
      omega⟩ := by
  have h := nthDef_ofFn
    (fun j : Fin (S.mult - 1) =>
      S.kunzCoord ⟨j.1 + 1, by
        have hle := j.2
        have hm := S.mult_pos
        omega⟩) (i := i) hi
  simpa [codeK] using h

noncomputable abbrev aperyTail (S : NS) : List Nat :=
  List.ofFn (fun i : Fin (S.mult - 1) =>
    S.aperyRep ⟨i.1 + 1, by
      have hle := i.2
      have hm := S.mult_pos
      omega⟩)

lemma codeXTail_codeK (S : NS) :
    codeXTail S.mult 0 (codeK S) = aperyTail S := by
  apply List.ext_getElem
  · rw [length_codeXTail, codeK_length]
    simp [aperyTail]
  · intro i h1 h2
    have hi : i < S.mult - 1 := by
      simpa [length_codeXTail, codeK_length] using h1
    have hki : i < (codeK S).length := by simpa [codeK_length] using hi
    have hval := nthDef_codeXTail S.mult 0 (codeK S) (i := i) hki
    rw [show (codeXTail S.mult 0 (codeK S))[i] =
        nthDef (codeXTail S.mult 0 (codeK S)) i from (nthDef_eq_getElem _ h1).symm]
    rw [hval, codeK_nth S i hi]
    have hap := S.aperyRep_eq_residue_add_mul_kunz ⟨i + 1, by
      have hm := S.mult_pos; omega⟩
    have hapery : (aperyTail S)[i] = S.aperyRep ⟨i + 1, by
        have hm := S.mult_pos; omega⟩ := by
      rw [List.getElem_ofFn (by simpa using h2)]
    rw [hapery]
    rw [hap]
    ring

lemma Xget_eq_aperyRep (S : NS) (r : Nat) (hr : r < S.mult) :
    Xget S.mult (codeK S) r = S.aperyRep ⟨r, hr⟩ := by
  by_cases hr0 : r = 0
  · subst r
    simp [Xget, S.aperyRep_zero]
  · have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
    have hi : r - 1 < S.mult - 1 := by omega
    unfold Xget
    rw [if_neg hr0]
    rw [codeK_nth S (r - 1) hi]
    have hres : (⟨r - 1 + 1, by
      have hm := S.mult_pos; omega⟩ : Fin S.mult) = ⟨r, hr⟩ := by
      apply Fin.ext
      change r - 1 + 1 = r
      omega
    rw [hres, S.aperyRep_eq_residue_add_mul_kunz]
    ring

lemma Xget_zero (m : Nat) (k : List Nat) : Xget m k 0 = 0 := by simp [Xget]

lemma Xget_mod (m : Nat) (k : List Nat) {r : Nat} (hm : 0 < m) (hr : r < m) :
    Xget m k r % m = r := by
  by_cases hr0 : r = 0
  · subst r; simp [Xget]
  · unfold Xget
    rw [if_neg hr0]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

lemma Xget_le_maxL (m : Nat) (k : List Nat) (hk : IsKunzList m k)
    {r : Nat} (hr : r < m) : Xget m k r ≤ maxL (codeXTail m 0 k) := by
  have hlen : k.length = m - 1 := hk.2.1
  have hm : 0 < m := by have := hk.1; omega
  by_cases hr0 : r = 0
  · subst r
    simp only [Xget, ↓reduceIte]
    exact Nat.zero_le _
  · have hi : r - 1 < (codeXTail m 0 k).length := by
      rw [length_codeXTail, hlen]; omega
    have hval := nthDef_codeXTail m 0 k (i := r - 1) (by rw [hlen]; omega)
    have hX : Xget m k r = nthDef (codeXTail m 0 k) (r - 1) := by
      unfold Xget
      rw [if_neg hr0]
      rw [hval]
      omega
    rw [hX]
    exact nthDef_le_maxL _ hi


lemma Xget_add_le (m : Nat) (k : List Nat) (hk : IsKunzList m k)
    {a b : Nat} (ha : Xget m k (a % m) ≤ a) (hb : Xget m k (b % m) ≤ b) :
    Xget m k ((a + b) % m) ≤ a + b := by
  have hm2 : 2 ≤ m := hk.1
  have hlen : k.length = m - 1 := hk.2.1
  have hpos := hk.2.2.1
  have hltk := hk.2.2.2.1
  have hgtk := hk.2.2.2.2
  have hmpos : 0 < m := by omega
  let r := a % m
  let s := b % m
  have hr : r < m := Nat.mod_lt a hmpos
  have hs : s < m := Nat.mod_lt b hmpos
  have hmodsum : (a + b) % m = (r + s) % m := by
    rw [Nat.add_mod]
  have hr' : Xget m k r ≤ a := ha
  have hs' : Xget m k s ≤ b := hb
  by_cases hr0 : r = 0
  · have hres : (a + b) % m = s := by
      rw [hmodsum, hr0, Nat.zero_add, Nat.mod_eq_of_lt hs]
    rw [hres]
    exact le_trans hs' (Nat.le_add_left b a)
  · by_cases hs0 : s = 0
    · have hres : (a + b) % m = r := by
        rw [hmodsum, hs0, Nat.add_zero, Nat.mod_eq_of_lt hr]
      rw [hres]
      exact le_trans hr' (Nat.le_add_right a b)
    · have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
      have hspos : 0 < s := Nat.pos_of_ne_zero hs0
      have hri : r - 1 < m - 1 := by omega
      have hsi : s - 1 < m - 1 := by omega
      have hsumcases := lt_trichotomy (r + s) m
      rcases hsumcases with hlt | heq | hgt
      · have hres : (a + b) % m = r + s := by
          rw [hmodsum, Nat.mod_eq_of_lt hlt]
        have hK := hltk (r - 1) (s - 1) hri hsi (by omega)
        have hK' : nthDef k (r - 1) + nthDef k (s - 1) ≥ nthDef k (r + s - 1) := by
          have hidx : (r - 1) + (s - 1) + 1 = r + s - 1 := by omega
          rwa [hidx] at hK
        rw [hres]
        have hXsum : Xget m k r + Xget m k s =
            m * (nthDef k (r - 1) + nthDef k (s - 1)) + (r + s) := by
          unfold Xget
          rw [if_neg hr0, if_neg hs0]
          ring
        have hXres : Xget m k (r + s) = m * nthDef k (r + s - 1) + (r + s) := by
          unfold Xget
          rw [if_neg (by omega : r + s ≠ 0)]
        have hmul := Nat.mul_le_mul_left m hK'
        have hle_sum : Xget m k (r + s) ≤ Xget m k r + Xget m k s := by
          rw [hXres, hXsum]
          exact Nat.add_le_add_right hmul _
        have hle_ab : Xget m k r + Xget m k s ≤ a + b := Nat.add_le_add hr' hs'
        exact le_trans hle_sum hle_ab
      · have hres : (a + b) % m = 0 := by
          rw [hmodsum, heq, Nat.mod_self]
        rw [hres, Xget_zero]
        exact Nat.zero_le _
      · have ht_lt : r + s - m < m := by omega
        have ht_pos : 0 < r + s - m := by omega
        have hres : (a + b) % m = r + s - m := by
          rw [hmodsum, Nat.mod_eq_sub_mod (Nat.le_of_lt hgt), Nat.mod_eq_of_lt ht_lt]
        have hK := hgtk (r - 1) (s - 1) hri hsi (by omega)
        have hK' : nthDef k (r - 1) + nthDef k (s - 1) + 1 ≥
            nthDef k (r + s - m - 1) := by
          have hidx : (r - 1) + (s - 1) + 1 - m = r + s - m - 1 := by omega
          rwa [hidx] at hK
        rw [hres]
        have hXsum : Xget m k r + Xget m k s =
            m * (nthDef k (r - 1) + nthDef k (s - 1)) + (r + s) := by
          unfold Xget
          rw [if_neg hr0, if_neg hs0]
          ring
        have hXres : Xget m k (r + s - m) =
            m * nthDef k (r + s - m - 1) + (r + s - m) := by
          unfold Xget
          rw [if_neg (by omega : r + s - m ≠ 0)]
        have hmul := Nat.mul_le_mul_left m (show nthDef k (r + s - m - 1) ≤
            nthDef k (r - 1) + nthDef k (s - 1) + 1 from hK')
        have hmul' : m * nthDef k (r + s - m - 1) + (r + s - m) ≤
            m * (nthDef k (r - 1) + nthDef k (s - 1) + 1) + (r + s - m) := by
          exact Nat.add_le_add_right hmul _
        have heq_rhs : m * (nthDef k (r - 1) + nthDef k (s - 1) + 1) + (r + s - m) =
            m * (nthDef k (r - 1) + nthDef k (s - 1)) + (r + s) := by
          have hmsum : r + s - m + m = r + s := Nat.sub_add_cancel (Nat.le_of_lt hgt)
          calc
            m * (nthDef k (r - 1) + nthDef k (s - 1) + 1) + (r + s - m)
                = m * (nthDef k (r - 1) + nthDef k (s - 1)) + m + (r + s - m) := by
                    rw [Nat.mul_add, Nat.mul_one]
            _ = m * (nthDef k (r - 1) + nthDef k (s - 1)) + (m + (r + s - m)) := by
                    omega
            _ = m * (nthDef k (r - 1) + nthDef k (s - 1)) + (r + s) := by
                    rw [Nat.add_sub_cancel' (Nat.le_of_lt hgt)]
        have hle_sum : Xget m k (r + s - m) ≤ Xget m k r + Xget m k s := by
          rw [hXres, hXsum]
          exact le_trans hmul' (le_of_eq heq_rhs)
        have hle_ab : Xget m k r + Xget m k s ≤ a + b := Nat.add_le_add hr' hs'
        exact le_trans hle_sum hle_ab

/-- The numerical semigroup attached to a valid Kunz list by the Apéry vector
`X_0 = 0`, `X_r = m k_r + r`. -/
noncomputable def nsOfCode (m : Nat) (k : List Nat) (hk : IsKunzList m k) : NS where
  carrier := {n | Xget m k (n % m) ≤ n}
  zero_mem := by
    change Xget m k (0 % m) ≤ 0
    simp [Xget]
  add_mem := by
    intro a b ha hb
    exact Xget_add_le m k hk ha hb
  finite_compl := by
    apply Set.Finite.subset (Set.finite_le_nat (maxL (codeXTail m 0 k)))
    intro n hn
    change ¬ Xget m k (n % m) ≤ n at hn
    by_contra hgt
    have hlt : maxL (codeXTail m 0 k) < n := Nat.lt_of_not_le hgt
    have hle := Xget_le_maxL m k hk (Nat.mod_lt n (by have := hk.1; omega))
    omega
  exists_gap := by
    refine ⟨1, ?_⟩
    change ¬ Xget m k (1 % m) ≤ 1
    have hm : 2 ≤ m := hk.1
    have hlen : k.length = m - 1 := hk.2.1
    have hpos0 : 1 ≤ nthDef k 0 := hk.2.2.1 0 (by omega)
    have hmod : 1 % m = 1 := Nat.mod_eq_of_lt (by omega)
    have h10 : (1 : Nat) ≠ 0 := by norm_num
    unfold Xget
    rw [hmod, if_neg h10]
    simp only [Nat.sub_self]
    intro hle
    have hmul : m ≤ m * nthDef k 0 := by
      simpa using Nat.mul_le_mul_left m hpos0
    omega

lemma mem_nsOfCode (m : Nat) (k : List Nat) (hk : IsKunzList m k) (n : Nat) :
    n ∈ nsOfCode m k hk ↔ Xget m k (n % m) ≤ n := Iff.rfl

lemma sumL_eq_sum (l : List Nat) : sumL l = l.sum := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [sumL, ih]

def pairLeftEmb (i : Nat) : Nat ↪ Nat × Nat where
  toFun p := (i, p)
  inj' := by
    intro a b h
    exact congrArg Prod.snd h

lemma mem_gaps_iff_exists_kunz (S : NS) {n : Nat} :
    n ∈ S.gapsFinset ↔
      ∃ i, i < S.mult - 1 ∧ n % S.mult = i + 1 ∧
        n / S.mult < nthDef (codeK S) i := by
  have hm : 0 < S.mult := S.mult_pos
  rw [S.mem_gapsFinset]
  constructor
  · intro hnS
    let r : Fin S.mult := ⟨n % S.mult, Nat.mod_lt n hm⟩
    have hrval : r.1 = n % S.mult := rfl
    have hnotle : ¬ S.aperyRep r ≤ n := by
      intro hle
      exact hnS ((S.aperyRep_le_iff_mem r rfl).2 hle)
    have hlt : n < S.aperyRep r := Nat.lt_of_not_le hnotle
    have hkpos : 0 < S.kunzCoord r := by
      by_contra hzero
      have hk0 : S.kunzCoord r = 0 := by omega
      have hap := S.aperyRep_eq_residue_add_mul_kunz r
      rw [hk0, Nat.mul_zero, Nat.add_zero] at hap
      have hrle : r.1 ≤ n := by
        calc r.1 = n % S.mult := hrval
          _ ≤ n := Nat.mod_le n S.mult
      omega
    have hr1 : 1 ≤ r.1 := by
      have hpos := S.kunzCoord_pos_of_pos_residue r
      by_contra h0
      have hr0 : r.1 = 0 := by omega
      exact (Nat.ne_of_gt hkpos) (by
        have := S.kunzCoord_eq_zero_iff r |>.2 hr0
        exact this)
    have rlt : r.1 < S.mult := r.2
    have hi : r.1 - 1 < S.mult - 1 := by omega
    have hn_eq : n = S.mult * (n / S.mult) + r.1 := by
      simpa [r] using (Nat.div_add_mod n S.mult).symm
    have hrep : S.aperyRep r = S.mult * nthDef (codeK S) (r.1 - 1) + r.1 := by
      rw [S.aperyRep_eq_residue_add_mul_kunz r]
      have hk := codeK_nth S (r.1 - 1) hi
      have hres : (⟨r.1 - 1 + 1, by omega⟩ : Fin S.mult) = r := by
        apply Fin.ext
        change r.1 - 1 + 1 = r.1
        omega
      rw [hres] at hk
      rw [hk]
      ring
    have hmul_lt : S.mult * (n / S.mult) < S.mult * nthDef (codeK S) (r.1 - 1) := by
      have h' := hlt
      rw [hn_eq, hrep] at h'
      -- h': m*q + r1 < m*t + r1
      exact Nat.lt_of_add_lt_add_right (show S.mult * (n / S.mult) + r.1 <
        S.mult * nthDef (codeK S) (r.1 - 1) + r.1 from h')
    have hqlt := Nat.lt_of_mul_lt_mul_left hmul_lt
    refine ⟨r.1 - 1, hi, ?_, ?_⟩
    · have : r.1 - 1 + 1 = r.1 := by omega
      rw [this, hrval]
    · simpa [show r.1 - 1 + 1 = r.1 by omega] using hqlt
  · rintro ⟨i, hi, hmod, hqlt⟩
    intro hnS
    have hmpos := hm
    have hr_lt : i + 1 < S.mult := by omega
    let r : Fin S.mult := ⟨i + 1, hr_lt⟩
    have hrval : r.1 = i + 1 := rfl
    have hmod' : n % S.mult = r.1 := hmod
    have hnotle : ¬ S.aperyRep r ≤ n := by
      have hap := S.aperyRep_eq_residue_add_mul_kunz r
      have hk := codeK_nth S i hi
      have hres : (⟨i + 1, by omega⟩ : Fin S.mult) = r := Fin.ext rfl
      rw [hres] at hk
      have hkr : S.kunzCoord r = nthDef (codeK S) i := hk.symm
      rw [hap, hkr, hrval]
      have hn_eq : n = S.mult * (n / S.mult) + (i + 1) := by
        have h := (Nat.div_add_mod n S.mult).symm
        rw [hmod] at h
        exact h
      rw [hn_eq]
      intro hle
      have hle' : S.mult * nthDef (codeK S) i ≤ S.mult * (n / S.mult) := by
        omega
      have := Nat.le_of_mul_le_mul_left hle' hmpos
      omega
    exact hnotle ((S.aperyRep_le_iff_mem r hmod').1 hnS)

noncomputable def gapCodes (S : NS) : Finset (Nat × Nat) :=
  (Finset.range (S.mult - 1)).biUnion (fun i =>
    (Finset.range (nthDef (codeK S) i)).map (pairLeftEmb i))

lemma gapCodes_card (S : NS) : (gapCodes S).card = sumL (codeK S) := by
  unfold gapCodes
  rw [Finset.card_biUnion]
  · rw [sumL_eq_sum]
    have h1 : ∀ i ∈ Finset.range (S.mult - 1),
        ((Finset.range (nthDef (codeK S) i)).map (pairLeftEmb i)).card =
          nthDef (codeK S) i := by
      intro i hi
      rw [Finset.card_map, Finset.card_range]
    rw [Finset.sum_congr rfl h1]
    have h2 : ∀ (l : List Nat) (n : Nat), l.length = n →
        ∑ i ∈ Finset.range n, nthDef l i = l.sum := by
      intro l
      induction l with
      | nil => intro n hn; simp at hn; subst n; simp
      | cons a t ih =>
          intro n hn
          have hn' : n = t.length + 1 := by simp at hn; omega
          subst n
          rw [show (a :: t).length = t.length + 1 by simp]
          rw [Finset.sum_range_succ']
          simp only [nthDef, Nat.zero_add]
          have hsum := ih t.length rfl
          rw [hsum]
          simp [List.sum_cons, Nat.add_comm]
    exact h2 (codeK S) (S.mult - 1) (codeK_length S)
  · intro i hi j hj hij
    change Disjoint (Finset.map (pairLeftEmb i) (Finset.range (nthDef (codeK S) i)))
      (Finset.map (pairLeftEmb j) (Finset.range (nthDef (codeK S) j)))
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_map, Finset.mem_range] at hp1 hp2
    rcases hp1 with ⟨a, ha, rfl⟩
    rcases hp2 with ⟨b, hb, hEq⟩
    have h : (pairLeftEmb i a).1 = (pairLeftEmb j b).1 := (congrArg Prod.fst hEq).symm
    change i = j at h
    exact hij h

lemma genus_eq_sum_kunz (S : NS) :
    S.genus = sumL (codeK S) := by
  have hm : 0 < S.mult := S.mult_pos
  have hcard : S.gapsFinset.card = (gapCodes S).card := by
    apply Finset.card_bij (fun n hn => (n % S.mult - 1, n / S.mult))
    · intro n hn
      rw [mem_gaps_iff_exists_kunz] at hn
      rcases hn with ⟨i, hi, hmod, hq⟩
      simp only [gapCodes, Finset.mem_biUnion, Finset.mem_range, Finset.mem_map]
      refine ⟨i, hi, n / S.mult, ?_, ?_⟩
      · omega
      · have hsub : n % S.mult - 1 = i := by omega
        rw [hsub]
        rfl
    · intro n1 hn1 n2 hn2 hEq
      rw [mem_gaps_iff_exists_kunz] at hn1 hn2
      rcases hn1 with ⟨i1, hi1, hmod1, hq1⟩
      rcases hn2 with ⟨i2, hi2, hmod2, hq2⟩
      have hfst : n1 % S.mult - 1 = n2 % S.mult - 1 := congrArg Prod.fst hEq
      have hsnd : n1 / S.mult = n2 / S.mult := congrArg Prod.snd hEq
      have hn1eq : n1 = S.mult * (n1 / S.mult) + (i1 + 1) := by
        have h := (Nat.div_add_mod n1 S.mult).symm
        rw [hmod1] at h
        exact h
      have hn2eq : n2 = S.mult * (n2 / S.mult) + (i2 + 1) := by
        have h := (Nat.div_add_mod n2 S.mult).symm
        rw [hmod2] at h
        exact h
      have hiEq : i1 = i2 := by omega
      rw [hn1eq, hn2eq, hsnd, hiEq]
    · intro p hp
      simp only [gapCodes, Finset.mem_biUnion, Finset.mem_range, Finset.mem_map] at hp
      rcases hp with ⟨i, hi, j, hj, rfl⟩
      have hmi : i + 1 < S.mult := by omega
      let n := (i + 1) + j * S.mult
      have hmod : n % S.mult = i + 1 := by
        change ((i + 1) + j * S.mult) % S.mult = i + 1
        have h : (i + 1) + j * S.mult = (i + 1) + S.mult * j := by ring
        rw [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hmi]
      have hdiv : n / S.mult = j := by
        change ((i + 1) + j * S.mult) / S.mult = j
        have h : (i + 1) + j * S.mult = (i + 1) + S.mult * j := by ring
        rw [h, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hmi, Nat.zero_add]
      refine ⟨n, ?_, ?_⟩
      · rw [mem_gaps_iff_exists_kunz]
        refine ⟨i, hi, hmod, ?_⟩
        rw [hdiv]
        simpa using hj
      · have hsub : n % S.mult - 1 = i := by omega
        change (n % S.mult - 1, n / S.mult) = (i, j)
        rw [hsub, hdiv]
  unfold NS.genus
  rw [hcard, gapCodes_card]

lemma nsOfCode_mult (m : Nat) (k : List Nat) (hk : IsKunzList m k) :
    (nsOfCode m k hk).mult = m := by
  let S := nsOfCode m k hk
  have hm2 : 2 ≤ m := hk.1
  have hmpos : 0 < m := by omega
  have hm_mem : m ∈ S := by
    change Xget m k (m % m) ≤ m
    rw [Nat.mod_self]
    simp [Xget]
  have hsm_le : S.mult ≤ m := S.mult_le hm_mem hmpos
  have hm_le_sm : m ≤ S.mult := by
    have hspos := S.mult_pos
    have hs_mem : S.mult ∈ S := S.mult_mem
    change Xget m k (S.mult % m) ≤ S.mult at hs_mem
    by_contra hlt
    have hlt' : S.mult < m := Nat.lt_of_not_le hlt
    have hmod : S.mult % m = S.mult := Nat.mod_eq_of_lt hlt'
    rw [hmod] at hs_mem
    have hx0 : S.mult ≠ 0 := Nat.ne_of_gt hspos
    have hi : S.mult - 1 < k.length := by
      rw [hk.2.1]; omega
    have hpos := hk.2.2.1 (S.mult - 1) hi
    have hX : Xget m k S.mult = m * nthDef k (S.mult - 1) + S.mult := by
      unfold Xget
      rw [if_neg hx0]
    have hmul : m ≤ m * nthDef k (S.mult - 1) := by
      simpa using Nat.mul_le_mul_left m hpos
    omega
  exact Nat.le_antisymm hsm_le hm_le_sm

lemma nsOfCode_aperyRep (m : Nat) (k : List Nat) (hk : IsKunzList m k)
    (r : Fin (nsOfCode m k hk).mult) :
    (nsOfCode m k hk).aperyRep r = Xget m k r.1 := by
  let S := nsOfCode m k hk
  have hm : S.mult = m := nsOfCode_mult m k hk
  have hmpos : 0 < m := by have := hk.1; omega
  have hr_m : r.1 < m := lt_of_lt_of_eq r.isLt hm
  have hxmem : Xget m k r.1 ∈ S := by
    change Xget m k (Xget m k r.1 % m) ≤ Xget m k r.1
    rw [Xget_mod m k hmpos hr_m]
  have hxmod : Xget m k r.1 % S.mult = r.1 := by
    simpa [hm] using (Xget_mod m k hmpos hr_m)
  have h1 : S.aperyRep r ≤ Xget m k r.1 :=
    S.aperyRep_le r hxmem hxmod
  have h2 : Xget m k r.1 ≤ S.aperyRep r := by
    have hmem : S.aperyRep r ∈ S := (S.aperyRep_spec r).1
    change Xget m k (S.aperyRep r % m) ≤ S.aperyRep r at hmem
    have hmod : S.aperyRep r % S.mult = r.1 := S.aperyRep_mod r
    have hmodm : S.aperyRep r % m = r.1 := by simpa [hm] using hmod
    rwa [hmodm] at hmem
  exact le_antisymm h1 h2

lemma nsOfCode_codeK (m : Nat) (k : List Nat) (hk : IsKunzList m k) :
    codeK (nsOfCode m k hk) = k := by
  let S := nsOfCode m k hk
  have hm : S.mult = m := nsOfCode_mult m k hk
  have hmpos : 0 < m := by have := hk.1; omega
  apply List.ext_getElem
  · rw [codeK_length, hm]
    exact hk.2.1.symm
  · intro i h1 h2
    have hiS : i < S.mult - 1 := by
      rw [codeK_length] at h1
      exact h1
    have hi_m : i < m - 1 := by have := hiS; omega
    have hki : i < (codeK S).length := by rwa [codeK_length]
    rw [show (codeK S)[i] = nthDef (codeK S) i from (nthDef_eq_getElem _ hki).symm]
    rw [codeK_nth S i hiS]
    have hki_m : i + 1 < m := by omega
    have hiS' : i + 1 < S.mult := by omega
    rw [show k[i] = nthDef k i from (nthDef_eq_getElem k h2).symm]
    unfold NS.kunzCoord
    change S.aperyRep ⟨i + 1, hiS'⟩ / S.mult = nthDef k i
    have hrep : S.aperyRep ⟨i + 1, hiS'⟩ = Xget m k (i + 1) := by
      apply nsOfCode_aperyRep
    rw [hrep, hm]
    unfold Xget
    have hne : i + 1 ≠ 0 := by omega
    rw [if_neg hne, show i + 1 - 1 = i by omega]
    rw [Nat.mul_add_div hmpos]
    rw [Nat.div_eq_of_lt hki_m, Nat.add_zero]

lemma nsOfCode_genus (m : Nat) (k : List Nat) (hk : IsKunzList m k) :
    (nsOfCode m k hk).genus = sumL k := by
  rw [genus_eq_sum_kunz, nsOfCode_codeK]

lemma codeK_valid (S : NS) (hg : S.genus ≤ 13) :
    validKunz S.mult (codeK S) = true := by
  rw [validKunz_eq_true_iff]
  have hlen := codeK_length S
  have hm2 : 2 ≤ S.mult := S.mult_ge_two
  have hsum : sumL (codeK S) = S.genus := (genus_eq_sum_kunz S).symm
  have hsum13 : sumL (codeK S) ≤ 13 := by
    calc sumL (codeK S) = S.genus := hsum
      _ ≤ 13 := hg
  refine ⟨⟨hm2, hlen, ?_, ?_, ?_⟩, hsum13⟩
  · intro i hi
    have hki : S.kunzCoord ⟨i + 1, by omega⟩ ≠ 0 := by
      have hpos : 0 < i + 1 := by omega
      exact Nat.ne_of_gt (S.kunzCoord_pos_of_pos_residue ⟨i + 1, by omega⟩ hpos)
    rw [codeK_nth S i (by omega)]
    exact Nat.succ_le_of_lt (Nat.pos_of_ne_zero hki)
  · intro i j hi hj hij
    have ha : i + 1 < S.mult := by omega
    have hb : j + 1 < S.mult := by omega
    have hab : i + 1 + (j + 1) < S.mult := hij
    have h := S.kunz_ineq_add_lt ha hb hab
    -- h : kunzCoord ⟨a+b,_⟩ ≤ kunzCoord ⟨a,_⟩ + kunzCoord ⟨b,_⟩
    rw [codeK_nth S i (by omega), codeK_nth S j (by omega),
      codeK_nth S (i + j + 1) (by omega)]
    have hfin1 : (⟨i + 1 + (j + 1), hab⟩ : Fin S.mult) =
        ⟨(i + j + 1) + 1, by omega⟩ := Fin.ext (by ring)
    have hfin2 : (⟨i + 1, ha⟩ : Fin S.mult) = ⟨i + 1, by omega⟩ := Fin.ext rfl
    have hfin3 : (⟨j + 1, hb⟩ : Fin S.mult) = ⟨j + 1, by omega⟩ := Fin.ext rfl
    rw [hfin1, hfin2, hfin3] at h
    exact h
  · intro i j hi hj hij
    have ha : i + 1 < S.mult := by omega
    have hb : j + 1 < S.mult := by omega
    have hgt : S.mult < i + 1 + (j + 1) := hij
    have h := S.kunz_ineq_add_gt ha hb hgt
    dsimp only at h
    rw [codeK_nth S i (by omega), codeK_nth S j (by omega),
      codeK_nth S (i + j + 1 - S.mult) (by omega)]
    have hfin1 : (⟨i + 1 + (j + 1) - S.mult, by omega⟩ : Fin S.mult) =
        ⟨i + j + 1 - S.mult + 1, by omega⟩ := by
      apply Fin.ext
      change i + 1 + (j + 1) - S.mult = i + j + 1 - S.mult + 1
      have heq : i + 1 + (j + 1) = (i + j + 1) + 1 := by ring
      rw [heq]
      omega
    have hfin2 : (⟨i + 1, ha⟩ : Fin S.mult) = ⟨i + 1, by omega⟩ := Fin.ext rfl
    have hfin3 : (⟨j + 1, hb⟩ : Fin S.mult) = ⟨j + 1, by omega⟩ := Fin.ext rfl
    rw [hfin1, hfin2, hfin3] at h
    -- goal is ≥; h is ≤
    have h' : S.kunzCoord ⟨i + j + 1 - S.mult + 1, by omega⟩ ≤
        S.kunzCoord ⟨i + 1, by omega⟩ + S.kunzCoord ⟨j + 1, by omega⟩ + 1 := h
    exact h'

lemma maxL_mem (l : List Nat) (hne : l ≠ []) :
    ∃ i, ∃ hi : i < l.length, nthDef l i = maxL l := by
  induction l with
  | nil => contradiction
  | cons a t ih =>
      cases t with
      | nil => exact ⟨0, by simp, by simp [nthDef, maxL]⟩
      | cons b u =>
          by_cases hle : maxL (b::u) ≤ a
          · refine ⟨0, by simp, ?_⟩
            simp only [nthDef, maxL_cons]
            exact (max_eq_left hle).symm
          · have hgt : a < maxL (b::u) := Nat.lt_of_not_le hle
            rcases ih (by simp) with ⟨i, hi, hmax⟩
            refine ⟨i+1, ?_, ?_⟩
            · simpa [List.length_cons] using Nat.succ_lt_succ hi
            · simp only [nthDef]
              rw [hmax]
              simp only [maxL_cons]
              exact (max_eq_right (le_of_lt hgt)).symm

lemma aperyTail_nth (S : NS) (i : Nat) (hi : i < S.mult - 1) :
    nthDef (aperyTail S) i = S.aperyRep ⟨i + 1, by
      have := S.mult_pos; omega⟩ := by
  have h := nthDef_ofFn
    (fun j : Fin (S.mult - 1) =>
      S.aperyRep ⟨j.1 + 1, by have := j.2; have := S.mult_pos; omega⟩)
    (i := i) hi
  have hfin : (⟨i, hi⟩ : Fin (S.mult - 1)) = ⟨i, hi⟩ := rfl
  simpa [aperyTail] using h

lemma maxL_aperyTail_eq (S : NS) (hm2 : 2 ≤ S.mult) :
    maxL (aperyTail S) = S.apery.max' S.apery_nonempty := by
  have htail_len : (aperyTail S).length = S.mult - 1 := by simp [aperyTail]
  have hne : aperyTail S ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [htail_len] at this
    omega
  apply le_antisymm
  · rcases maxL_mem (aperyTail S) hne with ⟨i, hi, hmax⟩
    have hi' : i < S.mult - 1 := by simpa [htail_len] using hi
    rw [← hmax, aperyTail_nth S i hi']
    exact Finset.le_max' S.apery _ ((S.mem_apery).2 (S.aperyRep_apery _))
  · apply Finset.max'_le
    intro x hx
    rcases (S.mem_apery_iff_exists_aperyRep).1 hx with ⟨r, rfl⟩
    by_cases hr0 : r.1 = 0
    · have hrep0 : S.aperyRep r = 0 := by
        have hr : r = ⟨0, S.mult_pos⟩ := Fin.ext hr0
        rw [hr]
        exact S.aperyRep_zero
      rw [hrep0]
      exact Nat.zero_le _
    · have hrpos : 0 < r.1 := Nat.pos_of_ne_zero hr0
      have hlt : r.1 - 1 < S.mult - 1 := by
        have := r.2; omega
      have hval : nthDef (aperyTail S) (r.1 - 1) = S.aperyRep r := by
        rw [aperyTail_nth S (r.1 - 1) hlt]
        congr 1
        apply Fin.ext
        change r.1 - 1 + 1 = r.1
        omega
      rw [← hval]
      exact nthDef_le_maxL _ (by simpa [htail_len] using hlt)

lemma rowOf_c_eq (S : NS) :
    (rowOf S.mult (codeK S)).c = S.conductor := by
  have hm2 : 2 ≤ S.mult := S.mult_ge_two
  have hmax : maxL (codeXTail S.mult 0 (codeK S)) = S.apery.max' S.apery_nonempty := by
    rw [codeXTail_codeK, maxL_aperyTail_eq S hm2]
  have hap := S.apery_max
  have hc : S.conductor = S.frob + 1 := rfl
  unfold rowOf
  dsimp only
  rw [hmax]
  -- maxL aperyTail = frob + m
  rw [hap]
  rw [hc]
  omega


end Paper30Census
end NumericalSemigroup
