import Mathlib

/-!
# Binomial representations and Kruskal–Macaulay shadow functions

For `k ≥ 1` and `n : ℕ`, the `k`-binomial representation of `n` is the unique
strictly increasing tuple `r : Fin k → ℕ` with
`n = ∑ i, Nat.choose (r i) (i.1 + 1)`.
(Equivalently `0 ≤ r 0 < r 1 < ... < r (k-1)`.)

This file proves existence and uniqueness (Eliahou 2018, Proposition 5.3 in the
uniform form; the standard form with positive terms is the same tuple with
zero-binomial padding), defines the Kruskal–Macaulay shadow function
`kmShadow k n = ∑ i, C(r i - 1, i)` and the Macaulay raise
`macaulayRaise k n = ∑ i, C(r i + 1, i + 2)`.
-/

namespace NumericalSemigroup.Macaulay

open Nat Finset

/-- `IsBinomRep k n r` says `r : Fin k → ℕ` is the `k`-binomial representation
of `n`: strictly increasing and `n = ∑ i, choose (r i) (i+1)`. -/
def IsBinomRep (k n : ℕ) (r : Fin k → ℕ) : Prop :=
  StrictMono r ∧ (∑ i : Fin k, Nat.choose (r i) (i.1 + 1)) = n

/-- Sum over `Fin (k+1)` after `Fin.snoc`. -/
lemma sum_choose_snoc (k : ℕ) (r : Fin k → ℕ) (m : ℕ) :
    (∑ i : Fin (k + 1), Nat.choose (Fin.snoc (α := fun _ => ℕ) r m i) (i.1 + 1))
      = (∑ i : Fin k, Nat.choose (r i) (i.1 + 1)) + Nat.choose m (k + 1) := by
  rw [Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_last]

/-- Hockey-stick identity: `∑_{i=0}^{k-1} C(N+i, i+1) = C(N+k, k) - 1`. -/
lemma sum_choose_pred (N : ℕ) : ∀ k : ℕ,
    (∑ i ∈ Finset.range k, Nat.choose (N + i) (i + 1)) = Nat.choose (N + k) k - 1
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ, sum_choose_pred N k]
    have h := Nat.choose_succ_succ (N + k) k
    have hpos : 1 ≤ Nat.choose (N + k) k := Nat.choose_pos (by omega)
    have heq : N + (k + 1) = (N + k) + 1 := by ring
    rw [heq, h]
    simp only [Nat.succ_eq_add_one]
    omega

/-- Strictly increasing tuples have `i ≤ r i`. -/
lemma le_of_strictMono_fin {k : ℕ} {r : Fin k → ℕ} (hr : StrictMono r) (i : Fin k) :
    i.1 ≤ r i := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ k' =>
    induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have hlt := hr (Fin.castSucc_lt_succ (i := j))
      simp only [Fin.val_succ]
      simp only [Fin.val_castSucc] at ih hlt
      omega

/-- General increment bound for strictly increasing tuples. -/
lemma strictMono_add_le {k : ℕ} {f : Fin k → ℕ} (hf : StrictMono f)
    (i j : Fin k) (hij : i ≤ j) : f i + (j.1 - i.1) ≤ f j := by
  have h : ∀ t (ht : i.1 + t < k), f i + t ≤ f ⟨i.1 + t, ht⟩ := by
    intro t
    induction t with
    | zero =>
      intro ht
      have : (⟨i.1 + 0, ht⟩ : Fin k) = i := by ext; simp
      rw [this]
      simp
    | succ t ih =>
      intro ht
      have ht' : i.1 + t < k := by omega
      have hstep : f ⟨i.1 + t, ht'⟩ < f ⟨i.1 + (t + 1), ht⟩ := by
        apply hf
        rw [Fin.lt_def]
        simp only [Fin.val_mk]
        omega
      have ih' := ih ht'
      omega
  have hj : j.1 = i.1 + (j.1 - i.1) := by omega
  have hk : i.1 + (j.1 - i.1) < k := by omega
  have hres := h (j.1 - i.1) hk
  have heq : (⟨i.1 + (j.1 - i.1), hk⟩ : Fin k) = j := by
    ext; exact hj.symm
  rwa [heq] at hres

/-- Bound on the sum of binomials of an increasing tuple below its top. -/
lemma sum_choose_init_le {k : ℕ} {r : Fin (k + 1) → ℕ} (hr : StrictMono r) :
    (∑ i : Fin k, Nat.choose (r i.castSucc) (i.1 + 1))
      ≤ Nat.choose (r (Fin.last k)) k - 1 := by
  set m := r (Fin.last k)
  have hm : k ≤ m := le_of_strictMono_fin hr (Fin.last k)
  have hbound : ∀ i : Fin k, r i.castSucc ≤ m - (k - i.1) := by
    intro i
    have hle : i.castSucc ≤ Fin.last k := Fin.le_last i.castSucc
    have h := strictMono_add_le hr i.castSucc (Fin.last k) hle
    simp only [Fin.val_castSucc, Fin.val_last] at h
    omega
  calc
    (∑ i : Fin k, Nat.choose (r i.castSucc) (i.1 + 1))
        ≤ ∑ i : Fin k, Nat.choose (m - (k - i.1)) (i.1 + 1) :=
          Finset.sum_le_sum fun i _ => Nat.choose_le_choose _ (hbound i)
    _ = ∑ i : Fin k, Nat.choose ((m - k) + i.1) (i.1 + 1) := by
          apply Finset.sum_congr rfl
          intro i _
          congr 1
          omega
    _ = ∑ i ∈ Finset.range k, Nat.choose ((m - k) + i) (i + 1) :=
          Fin.sum_univ_eq_sum_range (fun i => Nat.choose ((m - k) + i) (i + 1)) k
    _ = Nat.choose ((m - k) + k) k - 1 := sum_choose_pred (m - k) k
    _ = Nat.choose m k - 1 := by rw [Nat.sub_add_cancel hm]

/-- `n < C(n+k+1, k+1)` for all `n, k`. -/
lemma lt_choose_add_self (n : ℕ) : ∀ k : ℕ, n < Nat.choose (n + k + 1) (k + 1)
  | 0 => by simp [Nat.choose_one_right]
  | k + 1 => by
    have ih := lt_choose_add_self n k
    have h := Nat.choose_succ_succ (n + k + 1) (k + 1)
    have heq : n + (k + 1) + 1 = (n + k + 1) + 1 := by ring
    rw [heq, h]
    omega

/-- Largest `m ≤ n + k` with `C(m,k) ≤ n`. -/
def greedyTop (k n : ℕ) : ℕ :=
  Nat.findGreatest (fun m => Nat.choose m k ≤ n) (n + k)

lemma greedyTop_spec_eq (k n : ℕ) (hk : 1 ≤ k) :
    greedyTop k n ≤ n + k ∧ Nat.choose (greedyTop k n) k ≤ n ∧
      ∀ m, greedyTop k n < m → m ≤ n + k → n < Nat.choose m k := by
  have hiff := Nat.findGreatest_eq_iff (P := fun m => Nat.choose m k ≤ n)
    (k := n + k) (m := greedyTop k n)
  have hspec := hiff.mp rfl
  refine ⟨hspec.1, ?_, ?_⟩
  · by_cases h0 : greedyTop k n = 0
    · rw [h0]
      have hz : Nat.choose 0 k = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [hz]
      exact Nat.zero_le n
    · exact hspec.2.1 h0
  · intro m hm hle
    have hnot := hspec.2.2 hm hle
    exact Nat.lt_of_not_ge hnot

lemma choose_greedyTop_le (k : ℕ) (hk : 1 ≤ k) (n : ℕ) :
    Nat.choose (greedyTop k n) k ≤ n :=
  (greedyTop_spec_eq k n hk).2.1

lemma lt_choose_greedyTop_succ (k : ℕ) (hk : 1 ≤ k) (n : ℕ) :
    n < Nat.choose (greedyTop k n + 1) k := by
  have hs := greedyTop_spec_eq k n hk
  by_cases hle : greedyTop k n + 1 ≤ n + k
  · exact hs.2.2 _ (by omega) hle
  · have heq : greedyTop k n = n + k := by omega
    rw [heq]
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have h := lt_choose_add_self n k'
    have hle2 : Nat.choose (n + k' + 1) (k' + 1) ≤ Nat.choose (n + (k' + 1) + 1) (k' + 1) :=
      Nat.choose_le_choose _ (by omega)
    exact lt_of_lt_of_le h hle2

lemma sub_choose_greedyTop_lt (k : ℕ) (hk : 1 ≤ k) (n : ℕ) :
    n - Nat.choose (greedyTop k n) k < Nat.choose (greedyTop k n) (k - 1) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have h1 : Nat.choose (greedyTop (k' + 1) n) (k' + 1) ≤ n :=
    choose_greedyTop_le (k' + 1) (by omega) n
  have h2 : n < Nat.choose (greedyTop (k' + 1) n + 1) (k' + 1) :=
    lt_choose_greedyTop_succ (k' + 1) (by omega) n
  have hpas : Nat.choose (greedyTop (k' + 1) n + 1) (k' + 1) =
      Nat.choose (greedyTop (k' + 1) n) k' + Nat.choose (greedyTop (k' + 1) n) (k' + 1) := by
    simpa [Nat.succ_eq_add_one] using Nat.choose_succ_succ (greedyTop (k' + 1) n) k'
  have hk1 : k' + 1 - 1 = k' := by omega
  rw [hk1]
  omega

/-- Strict monotonicity of `Fin.snoc` when all entries are below the new top. -/
lemma strictMono_snoc_of {k : ℕ} {r : Fin k → ℕ} {m : ℕ} (hr : StrictMono r)
    (hm : ∀ i : Fin k, r i < m) : StrictMono (Fin.snoc (α := fun _ => ℕ) r m) := by
  intro i j hij
  rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
  · rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
    · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      apply hr
      exact Fin.castSucc_lt_castSucc_iff.mp hij
    · rw [Fin.snoc_castSucc, Fin.snoc_last]
      exact hm i'
  · rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
    · exfalso
      exact (not_lt_of_ge (Fin.le_last j'.castSucc)) hij
    · exfalso
      exact Fin.lt_irrefl _ hij

/-- Existence of binomial representations (for `k ≥ 1`). -/
lemma exists_isBinomRep (k : ℕ) (hk : 1 ≤ k) :
    ∀ n : ℕ, ∃ r : Fin k → ℕ, IsBinomRep k n r := by
  induction k with
  | zero => omega
  | succ k ih =>
    intro n
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · refine ⟨fun _ => n, ?_, ?_⟩
      · intro i j hij
        rw [Fin.lt_def] at hij
        simp at hij
      · simp
    · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      let m := greedyTop (k' + 2) n
      let b := n - Nat.choose m (k' + 2)
      have hk2 : 1 ≤ k' + 1 := by omega
      obtain ⟨r', hr'⟩ := ih hk2 b
      have hb_lt : b < Nat.choose m (k' + 1) := by
        have h := sub_choose_greedyTop_lt (k' + 2) (by omega) n
        have hsub : k' + 2 - 1 = k' + 1 := by omega
        rw [hsub] at h
        exact h
      have hm_bound : ∀ i : Fin (k' + 1), r' i < m := by
        intro i
        by_contra hge
        have hge' : m ≤ r' i := Nat.le_of_not_gt hge
        have htop_le : r' i ≤ r' (Fin.last k') := by
          apply hr'.1.monotone
          exact Fin.le_last i
        have htop : m ≤ r' (Fin.last k') := le_trans hge' htop_le
        have hterm : Nat.choose (r' (Fin.last k')) (k' + 1) ≤
            ∑ j : Fin (k' + 1), Nat.choose (r' j) (j.1 + 1) := by
          have := Finset.single_le_sum (f := fun j : Fin (k' + 1) =>
              Nat.choose (r' j) (j.1 + 1))
            (fun j _ => Nat.zero_le _) (Finset.mem_univ (Fin.last k'))
          simpa [Fin.val_last] using this
        have hsum_ge : Nat.choose m (k' + 1) ≤
            ∑ j : Fin (k' + 1), Nat.choose (r' j) (j.1 + 1) :=
          le_trans (Nat.choose_le_choose (k' + 1) htop) hterm
        rw [hr'.2] at hsum_ge
        omega
      refine ⟨Fin.snoc (α := fun _ => ℕ) r' m, ?_, ?_⟩
      · exact strictMono_snoc_of hr'.1 hm_bound
      · rw [sum_choose_snoc, hr'.2]
        have hle := choose_greedyTop_le (k' + 2) (by omega) n
        change b + Nat.choose m (k' + 2) = n
        simp only [b, m] at hle ⊢
        omega

/-- Initial part of a representation. -/
lemma isBinomRep_init {k n : ℕ} {r : Fin (k + 1) → ℕ} (hr : IsBinomRep (k + 1) n r) :
    IsBinomRep k (n - Nat.choose (r (Fin.last k)) (k + 1)) (Fin.init r) := by
  constructor
  · intro i j hij
    apply hr.1
    exact Fin.castSucc_lt_castSucc_iff.mp hij
  · have hsum := hr.2
    rw [Fin.sum_univ_castSucc] at hsum
    simp only [Fin.init]
    rw [← hsum]
    exact (Nat.add_sub_cancel _ _).symm

/-- Uniqueness of binomial representations. -/
lemma isBinomRep_unique {k n : ℕ} {r s : Fin k → ℕ}
    (hr : IsBinomRep k n r) (hs : IsBinomRep k n s) : r = s := by
  induction k generalizing n with
  | zero => funext i; exact Fin.elim0 i
  | succ k ih =>
    have htop_eq : ∀ {t : Fin (k + 1) → ℕ}, IsBinomRep (k + 1) n t →
        t (Fin.last k) = greedyTop (k + 1) n := by
      intro t ht
      have hle : Nat.choose (t (Fin.last k)) (k + 1) ≤ n := by
        rw [← ht.2]
        have := Finset.single_le_sum (f := fun j : Fin (k + 1) =>
            Nat.choose (t j) (j.1 + 1))
          (fun j _ => Nat.zero_le _) (Finset.mem_univ (Fin.last k))
        simpa [Fin.val_last] using this
      have hlt : n < Nat.choose (t (Fin.last k) + 1) (k + 1) := by
        have hinit := sum_choose_init_le ht.1
        have hsum := ht.2
        rw [Fin.sum_univ_castSucc] at hsum
        simp only [Fin.val_castSucc, Fin.val_last] at hsum hinit
        have hpas := Nat.choose_succ_succ (t (Fin.last k)) k
        have htopge : k ≤ t (Fin.last k) := by
          simpa using le_of_strictMono_fin ht.1 (Fin.last k)
        have hpos : 1 ≤ Nat.choose (t (Fin.last k)) k := Nat.choose_pos htopge
        simp only [Nat.succ_eq_add_one] at hpas
        omega
      have hbound : t (Fin.last k) ≤ n + (k + 1) := by
        by_contra hgt
        have hmono : Nat.choose (n + (k + 1) + 1) (k + 1) ≤ Nat.choose (t (Fin.last k)) (k + 1) :=
          Nat.choose_le_choose _ (by omega)
        have hbig1 := lt_choose_add_self n k
        have hbig2 : n < Nat.choose (n + (k + 1) + 1) (k + 1) := by
          have heq : n + (k + 1) + 1 = n + k + 2 := by ring
          rw [heq]
          exact lt_of_lt_of_le hbig1 (Nat.choose_le_choose _ (by omega))
        omega
      have hno : ∀ m, t (Fin.last k) < m → m ≤ n + (k + 1) →
          ¬ (Nat.choose m (k + 1) ≤ n) := by
        intro m hm hle' hP
        have hmono : Nat.choose (t (Fin.last k) + 1) (k + 1) ≤ Nat.choose m (k + 1) :=
          Nat.choose_le_choose _ (by omega)
        omega
      have := (Nat.findGreatest_eq_iff (P := fun m => Nat.choose m (k + 1) ≤ n)
        (k := n + (k + 1)) (m := t (Fin.last k))).mpr
        ⟨hbound, fun _ => hle, hno⟩
      exact this.symm
    have hrinit := isBinomRep_init hr
    have hsinit := isBinomRep_init hs
    have htop : r (Fin.last k) = s (Fin.last k) := by rw [htop_eq hr, htop_eq hs]
    have hinit_eq : Fin.init r = Fin.init s := by
      apply ih (n := n - Nat.choose (r (Fin.last k)) (k + 1))
      · exact hrinit
      · rw [htop]
        exact hsinit
    have : Fin.snoc (α := fun _ => ℕ) (Fin.init r) (r (Fin.last k)) =
        Fin.snoc (α := fun _ => ℕ) (Fin.init s) (s (Fin.last k)) := by
      rw [hinit_eq, htop]
    rwa [Fin.snoc_init_self, Fin.snoc_init_self] at this

/-! ### The canonical representation, shadow function and Macaulay raise -/

/-- The `k`-binomial representation of `n` (zero tuple for `k = 0`). -/
noncomputable def binomRep (k n : ℕ) : Fin k → ℕ :=
  if h : 1 ≤ k then Classical.choose (exists_isBinomRep k h n) else fun _ => 0

lemma isBinomRep_binomRep (k : ℕ) (hk : 1 ≤ k) (n : ℕ) :
    IsBinomRep k n (binomRep k n) := by
  rw [binomRep]
  simp only [dif_pos hk]
  exact Classical.choose_spec (exists_isBinomRep k hk n)

lemma eq_binomRep_iff {k n : ℕ} (hk : 1 ≤ k) (r : Fin k → ℕ) :
    r = binomRep k n ↔ IsBinomRep k n r := by
  constructor
  · rintro rfl
    exact isBinomRep_binomRep k hk n
  · intro hr
    exact isBinomRep_unique hr (isBinomRep_binomRep k hk n)

/-- The `i`-th Kruskal–Macaulay shadow term `C(x-1, i)` with `C(-1,0) = 0`. -/
def shadowTerm (x i : ℕ) : ℕ :=
  if x = 0 then 0 else Nat.choose (x - 1) i

/-- Kruskal–Macaulay shadow function `∂^k(n)`. -/
noncomputable def kmShadow (k n : ℕ) : ℕ :=
  ∑ i : Fin k, shadowTerm (binomRep k n i) i.1

/-- Macaulay raise `n^{<k>}` (Eliahou's notation, with `k` terms). -/
noncomputable def macaulayRaise (k n : ℕ) : ℕ :=
  ∑ i : Fin k, Nat.choose (binomRep k n i + 1) (i.1 + 2)

lemma kmShadow_eq_sum {k n : ℕ} (r : Fin k → ℕ) (hr : IsBinomRep k n r) :
    kmShadow k n = ∑ i : Fin k, shadowTerm (r i) i.1 := by
  unfold kmShadow
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [(eq_binomRep_iff hk r).mpr hr]

lemma macaulayRaise_eq_sum {k n : ℕ} (r : Fin k → ℕ) (hr : IsBinomRep k n r) :
    macaulayRaise k n = ∑ i : Fin k, Nat.choose (r i + 1) (i.1 + 2) := by
  unfold macaulayRaise
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [(eq_binomRep_iff hk r).mpr hr]

lemma isBinomRep_zero (k : ℕ) : IsBinomRep k 0 (fun i : Fin k => i.1) := by
  constructor
  · intro i j hij
    exact hij
  · apply Finset.sum_eq_zero
    intro i _
    exact Nat.choose_eq_zero_of_lt (Nat.lt_succ_self i.1)

lemma binomRep_zero (k : ℕ) (hk : 1 ≤ k) :
    binomRep k 0 = fun i : Fin k => i.1 := by
  exact ((eq_binomRep_iff hk (fun i : Fin k => i.1)).mpr (isBinomRep_zero k)).symm

@[simp] lemma kmShadow_zero (k : ℕ) (hk : 1 ≤ k) : kmShadow k 0 = 0 := by
  rw [kmShadow_eq_sum _ (isBinomRep_zero k)]
  apply Finset.sum_eq_zero
  intro i _
  unfold shadowTerm
  split_ifs with h
  · rfl
  · exact Nat.choose_eq_zero_of_lt (by omega)

/-- The `k`-binomial representation of `1`. -/
def oneRep (k : ℕ) : Fin k → ℕ := fun i => if i.1 + 1 = k then k else i.1

lemma isBinomRep_one (k : ℕ) (hk : 1 ≤ k) : IsBinomRep k 1 (oneRep k) := by
  constructor
  · intro i j hij
    unfold oneRep
    split_ifs with hj hi
    · omega
    · have := i.isLt
      omega
    · have := j.isLt
      omega
    · exact hij
  · unfold oneRep
    have hterm : Nat.choose (if (k - 1) + 1 = k then k else k - 1) ((k - 1) + 1) = 1 := by
      have hkk : (k - 1) + 1 = k := by omega
      simp [hkk]
    refine (Finset.sum_eq_single (⟨k - 1, by omega⟩ : Fin k) ?_ ?_).trans hterm
    · intro i _ hne
      have hine : i.1 + 1 ≠ k := by
        intro h
        apply hne
        ext
        change i.1 = k - 1
        omega
      rw [if_neg hine]
      exact Nat.choose_eq_zero_of_lt (Nat.lt_succ_self i.1)
    · intro h
      exact absurd (Finset.mem_univ _) h

@[simp] lemma kmShadow_one (k : ℕ) (hk : 1 ≤ k) : kmShadow k 1 = 1 := by
  have hrep := isBinomRep_one k hk
  rw [kmShadow_eq_sum _ hrep]
  unfold oneRep
  have hterm : shadowTerm (if (k - 1) + 1 = k then k else k - 1) (k - 1) = 1 := by
    have hkk : (k - 1) + 1 = k := by omega
    have hk0 : k ≠ 0 := by omega
    simp [hkk, shadowTerm, hk0]
  refine (Finset.sum_eq_single (⟨k - 1, by omega⟩ : Fin k) ?_ ?_).trans hterm
  · intro i _ hne
    have hine : i.1 + 1 ≠ k := by
      intro h
      apply hne
      ext
      change i.1 = k - 1
      omega
    unfold shadowTerm
    rw [if_neg hine]
    by_cases hi0 : i.1 = 0
    · simp [hi0]
    · rw [if_neg hi0]
      have hpos : 0 < i.1 := Nat.pos_of_ne_zero hi0
      exact Nat.choose_eq_zero_of_lt (by omega)
  · intro h
    exact absurd (Finset.mem_univ _) h

end NumericalSemigroup.Macaulay
