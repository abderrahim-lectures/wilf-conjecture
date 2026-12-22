import Mathlib
import NumericalSemigroup.MacaulayReal.BinomRepBase

/-!
# Numerical core for Macaulay's shadow theorem

Following Ábrego–Fernández-Merchant–Llano (arXiv:0809.3549), we prove the
numerical inequality
`a < kmShadow (k+1) n → kmShadow k a + kmShadow (k+1) (n - a) ≥ kmShadow (k+1) n`
and the basic increment lemma `kmShadow k (a+1) = kmShadow k a + (0 or 1)`.
-/

namespace NumericalSemigroup.Macaulay

open Nat Finset

/-! ### Sums and shadows of strictly increasing tuples -/

/-- Sum of binomials of a tuple. -/
def sumC {k : ℕ} (s : Fin k → ℕ) : ℕ :=
  ∑ i : Fin k, Nat.choose (s i) (i.1 + 1)

/-- Kruskal–Macaulay shadow sum of a tuple. -/
def shadowC {k : ℕ} (s : Fin k → ℕ) : ℕ :=
  ∑ i : Fin k, shadowTerm (s i) i.1

lemma sumC_update_add {k : ℕ} (s : Fin k → ℕ) (i : Fin k) (x : ℕ) :
    sumC (Function.update s i x) + Nat.choose (s i) (i.1 + 1)
      = sumC s + Nat.choose x (i.1 + 1) := by
  unfold sumC
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have h : ∑ j ∈ Finset.univ.erase i,
        Nat.choose (Function.update s i x j) (j.1 + 1)
      = ∑ j ∈ Finset.univ.erase i, Nat.choose (s j) (j.1 + 1) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [h]
  simp [Function.update_self]
  omega

lemma shadowC_update_add {k : ℕ} (s : Fin k → ℕ) (i : Fin k) (x : ℕ) :
    shadowC (Function.update s i x) + shadowTerm (s i) i.1
      = shadowC s + shadowTerm x i.1 := by
  unfold shadowC
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have h : ∑ j ∈ Finset.univ.erase i,
        shadowTerm (Function.update s i x j) j.1
      = ∑ j ∈ Finset.univ.erase i, shadowTerm (s j) j.1 := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [h]
  simp [Function.update_self]
  omega

/-- `∑_{i<t} C(N+i, i+1) + 1 = C(N+t, t)`. -/
lemma sum_choose_run_add_one (N : ℕ) : ∀ t : ℕ,
    (∑ i ∈ Finset.range t, Nat.choose (N + i) (i + 1)) + 1 = Nat.choose (N + t) t
  | 0 => by simp
  | t + 1 => by
    rw [Finset.sum_range_succ]
    have ih := sum_choose_run_add_one N t
    have hpas := Nat.choose_succ_succ (N + t) t
    have hpas' : Nat.choose (N + t + 1) (t + 1) =
        Nat.choose (N + t) t + Nat.choose (N + t) (t + 1) := by
      simpa [Nat.succ_eq_add_one] using hpas
    have heq : N + (t + 1) = N + t + 1 := by ring
    rw [heq, hpas']
    omega

/-- Hockey-stick: `∑_{j=0}^{k} C(N+j, j) = C(N+k+1, k)`. -/
lemma sum_range_choose_add (N : ℕ) : ∀ k : ℕ,
    (∑ j ∈ Finset.range (k + 1), Nat.choose (N + j) j) = Nat.choose (N + k + 1) k
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ, sum_range_choose_add N k]
    have h := Nat.choose_succ_succ (N + k + 1) k
    simp only [Nat.succ_eq_add_one] at h
    have heq : N + (k + 1) + 1 = N + k + 1 + 1 := by ring
    have h1 : N + (k + 1) = N + k + 1 := by ring
    rw [heq, h1, h]

/-- Sum of shadow terms over a consecutive run:
`∑_{i<t} shadowTerm (N+1+i) i = C(N+t, t-1)` for `t ≥ 1`. -/
lemma sum_shadowTerm_run (N : ℕ) : ∀ t : ℕ, 1 ≤ t →
    (∑ i ∈ Finset.range t, shadowTerm (N + 1 + i) i) = Nat.choose (N + t) (t - 1)
  | 0, ht => absurd ht (by omega)
  | t + 1, ht => by
    rw [Finset.sum_range_succ]
    rcases Nat.eq_zero_or_pos t with rfl | ht'
    · simp [shadowTerm]
    · have ih := sum_shadowTerm_run N t (by omega)
      have hterm : shadowTerm (N + 1 + t) t = Nat.choose (N + t) t := by
        unfold shadowTerm
        rw [if_neg (by omega : N + 1 + t ≠ 0)]
        congr 1
        omega
      rw [ih, hterm]
      have hsub : t + 1 - 1 = t := by omega
      have hsub2 : t - 1 + 1 = t := by omega
      rw [hsub]
      have hpas := Nat.choose_succ_succ (N + t) (t - 1)
      have hpas' : Nat.choose (N + t + 1) t =
          Nat.choose (N + t) (t - 1) + Nat.choose (N + t) t := by
        simpa [Nat.succ_eq_add_one, hsub2] using hpas
      have hN : N + (t + 1) = N + t + 1 := by ring
      rw [hN, hpas']


/-! ### Tuple evaluation helpers -/

/-- Totalized evaluation of a tuple. -/
noncomputable def tupleFun {k : ℕ} (s : Fin k → ℕ) (i : ℕ) : ℕ :=
  if h : i < k then s ⟨i, h⟩ else 0

lemma tupleFun_of_lt {k : ℕ} (s : Fin k → ℕ) {i : ℕ} (hi : i < k) :
    tupleFun s i = s ⟨i, hi⟩ := by
  simp [tupleFun, hi]

lemma sumC_eq_range {k : ℕ} (s : Fin k → ℕ) :
    sumC s = ∑ i ∈ Finset.range k, Nat.choose (tupleFun s i) (i + 1) := by
  unfold sumC
  rw [← Fin.sum_univ_eq_sum_range (fun i => Nat.choose (tupleFun s i) (i + 1)) k]
  apply Finset.sum_congr rfl
  intro i _
  have hik : i.1 < k := i.isLt
  simp [tupleFun, hik]

lemma shadowC_eq_range {k : ℕ} (s : Fin k → ℕ) :
    shadowC s = ∑ i ∈ Finset.range k, shadowTerm (tupleFun s i) i := by
  unfold shadowC
  rw [← Fin.sum_univ_eq_sum_range (fun i => shadowTerm (tupleFun s i) i) k]
  apply Finset.sum_congr rfl
  intro i _
  have hik : i.1 < k := i.isLt
  simp [tupleFun, hik]

/-- Minimal index `i` with `i < s i` (or `k` if none). -/
noncomputable def firstGtDiag {k : ℕ} (s : Fin k → ℕ) : ℕ :=
  if h : ∃ j : ℕ, ∃ hj : j < k, j < s ⟨j, hj⟩ then Nat.find h else k

lemma firstGtDiag_spec {k : ℕ} {s : Fin k → ℕ}
    (h : ∃ j : ℕ, ∃ hj : j < k, j < s ⟨j, hj⟩) :
    ∃ hj : firstGtDiag s < k, firstGtDiag s < s ⟨firstGtDiag s, hj⟩ := by
  unfold firstGtDiag
  rw [dif_pos h]
  exact Nat.find_spec h

lemma firstGtDiag_eq_k {k : ℕ} {s : Fin k → ℕ}
    (h : ¬ ∃ j : ℕ, ∃ hj : j < k, j < s ⟨j, hj⟩) : firstGtDiag s = k := by
  unfold firstGtDiag
  rw [dif_neg h]

lemma firstGtDiag_min {k : ℕ} {s : Fin k → ℕ} {j : ℕ}
    (hj : j < firstGtDiag s) (hjk : j < k) : ¬ (j < s ⟨j, hjk⟩) := by
  intro hlt
  have h : ∃ j : ℕ, ∃ hj : j < k, j < s ⟨j, hj⟩ := ⟨j, hjk, hlt⟩
  have hfind : firstGtDiag s = Nat.find h := by
    unfold firstGtDiag
    rw [dif_pos h]
  rw [hfind] at hj
  exact Nat.find_min h hj ⟨hjk, hlt⟩

/-- End of the initial consecutive run `s i = s 0 + i`. -/
noncomputable def firstRunEnd (s0 : ℕ) {k : ℕ} (s : Fin k → ℕ) : ℕ :=
  if h : ∃ j : ℕ, ∃ hj : j < k, s0 + j < s ⟨j, hj⟩ then Nat.find h else k

lemma firstRunEnd_spec {k s0 : ℕ} {s : Fin k → ℕ}
    (h : ∃ j : ℕ, ∃ hj : j < k, s0 + j < s ⟨j, hj⟩) :
    ∃ hj : firstRunEnd s0 s < k, s0 + firstRunEnd s0 s < s ⟨firstRunEnd s0 s, hj⟩ := by
  unfold firstRunEnd
  rw [dif_pos h]
  exact Nat.find_spec h

lemma firstRunEnd_eq_k {k s0 : ℕ} {s : Fin k → ℕ}
    (h : ¬ ∃ j : ℕ, ∃ hj : j < k, s0 + j < s ⟨j, hj⟩) : firstRunEnd s0 s = k := by
  unfold firstRunEnd
  rw [dif_neg h]

lemma firstRunEnd_min {k s0 : ℕ} {s : Fin k → ℕ} {j : ℕ}
    (hj : j < firstRunEnd s0 s) (hjk : j < k) : ¬ (s0 + j < s ⟨j, hjk⟩) := by
  intro hlt
  have h : ∃ j : ℕ, ∃ hj : j < k, s0 + j < s ⟨j, hj⟩ := ⟨j, hjk, hlt⟩
  have hfind : firstRunEnd s0 s = Nat.find h := by
    unfold firstRunEnd
    rw [dif_pos h]
  rw [hfind] at hj
  exact Nat.find_min h hj ⟨hjk, hlt⟩

/-- Below the first gap, a strictly increasing tuple is the identity. -/
lemma eval_eq_of_lt_firstGtDiag {k : ℕ} {s : Fin k → ℕ} (hs : StrictMono s)
    {j : ℕ} (hj : j < firstGtDiag s) (hjk : j < k) : s ⟨j, hjk⟩ = j := by
  have hge : j ≤ s ⟨j, hjk⟩ := le_of_strictMono_fin hs ⟨j, hjk⟩
  have hle : s ⟨j, hjk⟩ ≤ j := Nat.le_of_not_lt (firstGtDiag_min hj hjk)
  omega

/-- Below the first run end, `s j = s 0 + j`. -/
lemma eval_eq_add_of_lt_firstRunEnd {k s0 : ℕ} {s : Fin k → ℕ} (hs : StrictMono s)
    (hk : 0 < k) (hs0 : s0 = s ⟨0, hk⟩)
    {j : ℕ} (hj : j < firstRunEnd s0 s) (hjk : j < k) : s ⟨j, hjk⟩ = s0 + j := by
  have hge : s0 + j ≤ s ⟨j, hjk⟩ := by
    have := strictMono_add_le hs ⟨0, hk⟩ ⟨j, hjk⟩ (by
      rw [Fin.le_def]; simp)
    rwa [← hs0] at this
  have hle : s ⟨j, hjk⟩ ≤ s0 + j := Nat.le_of_not_lt (firstRunEnd_min hj hjk)
  omega


/-- Splitting a range sum at `t`. -/
lemma sum_range_split {n t : ℕ} (ht : t ≤ n) (f : ℕ → ℕ) :
    (∑ i ∈ Finset.range n, f i)
      = (∑ i ∈ Finset.range t, f i) + (∑ j ∈ Finset.range (n - t), f (t + j)) := by
  conv_lhs => rw [show n = t + (n - t) by omega]
  rw [Finset.sum_range_add]

lemma sumC_split {k t : ℕ} (ht : t ≤ k) (s : Fin k → ℕ) :
    sumC s = (∑ i ∈ Finset.range t, Nat.choose (tupleFun s i) (i + 1))
      + (∑ j ∈ Finset.range (k - t), Nat.choose (tupleFun s (t + j)) (t + j + 1)) := by
  rw [sumC_eq_range s]
  exact sum_range_split ht (fun i => Nat.choose (tupleFun s i) (i + 1))

lemma shadowC_split {k t : ℕ} (ht : t ≤ k) (s : Fin k → ℕ) :
    shadowC s = (∑ i ∈ Finset.range t, shadowTerm (tupleFun s i) i)
      + (∑ j ∈ Finset.range (k - t), shadowTerm (tupleFun s (t + j)) (t + j)) := by
  rw [shadowC_eq_range s]
  exact sum_range_split ht (fun i => shadowTerm (tupleFun s i) i)

/-- Short-tuple increment: if `s 0 = 0`, one can increase the sum by `1` and the
shadow by `1`. -/
lemma short_step {k : ℕ} {s : Fin (k + 1) → ℕ} (hs : StrictMono s)
    (hs0 : s (0 : Fin (k + 1)) = 0) :
    ∃ s' : Fin (k + 1) → ℕ, StrictMono s' ∧ sumC s' = sumC s + 1 ∧
      shadowC s' = shadowC s + 1 := by
  by_cases h : ∃ j : ℕ, ∃ hj : j < k + 1, j < s ⟨j, hj⟩
  · obtain ⟨hu_lt, hu_gt⟩ := firstGtDiag_spec h
    set u := firstGtDiag s with hu_def
    have hu_gt' : u < s ⟨u, hu_lt⟩ := hu_gt
    have hu_pos : 0 < u := by
      by_contra hz
      have hu0 : u = 0 := by omega
      have h0eq : (⟨u, hu_lt⟩ : Fin (k + 1)) = (0 : Fin (k + 1)) := by ext; simp [hu0]
      have hs_eq0 : s ⟨u, hu_lt⟩ = 0 := by rw [h0eq]; exact hs0
      rw [hs_eq0] at hu_gt'
      omega
    let i0 : Fin (k + 1) := ⟨u - 1, by omega⟩
    let s' : Fin (k + 1) → ℕ := Function.update s i0 u
    have hs_i0 : s i0 = u - 1 := by
      have hlt : i0.1 < u := by simp [i0]; omega
      have := eval_eq_of_lt_firstGtDiag hs hlt i0.isLt
      simpa [i0, hu_def] using this
    refine ⟨s', ?_, ?_, ?_⟩
    · intro i j hij
      have hijv : i.1 < j.1 := Fin.lt_def.mp hij
      by_cases hj : j = i0
      · subst hj
        have hne : i ≠ i0 := ne_of_lt hij
        rw [show s' i = s i by simp [s', Function.update_of_ne hne]]
        have hi_lt_u : i.1 < u := by
          have hlt := Fin.lt_def.mp hij
          simp only [i0, Fin.val_mk] at hlt
          omega
        rw [eval_eq_of_lt_firstGtDiag hs hi_lt_u i.isLt]
        rw [show s' i0 = u by simp [s', Function.update_self]]
        omega
      · by_cases hi : i = i0
        · subst hi
          rw [show s' i0 = u by simp [s', Function.update_self]]
          rw [show s' j = s j by simp [s', Function.update_of_ne hj]]
          have hju : u ≤ j.1 := by
            have hlt := Fin.lt_def.mp hij
            simp only [i0, Fin.val_mk] at hlt
            omega
          have hle : (⟨u, hu_lt⟩ : Fin (k + 1)) ≤ j := by
            rw [Fin.le_def]; exact hju
          exact lt_of_lt_of_le hu_gt' (hs.monotone hle)
        · rw [show s' i = s i by simp [s', Function.update_of_ne hi]]
          rw [show s' j = s j by simp [s', Function.update_of_ne hj]]
          exact hs hij
    · have hupd := sumC_update_add s i0 u
      have h1 : Nat.choose (s i0) (i0.1 + 1) = 0 := by
        rw [hs_i0]
        have hi0v : i0.1 + 1 = u := by simp [i0]; omega
        rw [hi0v]
        exact Nat.choose_eq_zero_of_lt (by omega)
      have h2 : Nat.choose u (i0.1 + 1) = 1 := by
        have hi0v : i0.1 + 1 = u := by simp [i0]; omega
        rw [hi0v]
        exact Nat.choose_self u
      change sumC s' + Nat.choose (s i0) (i0.1 + 1) = sumC s + Nat.choose u (i0.1 + 1) at hupd
      rw [h1, h2] at hupd
      omega
    · have hupd := shadowC_update_add s i0 u
      have h1 : shadowTerm (s i0) i0.1 = 0 := by
        rw [hs_i0]
        have hi0v : i0.1 = u - 1 := by simp [i0]
        unfold shadowTerm
        by_cases hz : u - 1 = 0
        · simp [hz]
        · rw [if_neg hz, hi0v]
          have hpos : 0 < u - 1 := Nat.pos_of_ne_zero hz
          exact Nat.choose_eq_zero_of_lt (by omega)
      have h2 : shadowTerm u i0.1 = 1 := by
        have hi0v : i0.1 = u - 1 := by simp [i0]
        rw [hi0v]
        unfold shadowTerm
        rw [if_neg (Nat.ne_of_gt hu_pos)]
        exact Nat.choose_self (u - 1)
      change shadowC s' + shadowTerm (s i0) i0.1 = shadowC s + shadowTerm u i0.1 at hupd
      rw [h1, h2] at hupd
      omega
  · -- no gap: s i = i
    have hs_eq : ∀ i : Fin (k + 1), s i = i.1 := by
      intro i
      have hle : s i ≤ i.1 := Nat.le_of_not_lt (by
        intro hlt
        exact h ⟨i.1, i.isLt, hlt⟩)
      exact le_antisymm hle (le_of_strictMono_fin hs i)
    have hsum_s : sumC s = 0 := by
      unfold sumC
      apply Finset.sum_eq_zero
      intro i _
      rw [hs_eq i]
      exact Nat.choose_eq_zero_of_lt (Nat.lt_succ_self i.1)
    have hsh_s : shadowC s = 0 := by
      unfold shadowC
      apply Finset.sum_eq_zero
      intro i _
      rw [hs_eq i]
      unfold shadowTerm
      by_cases hi0 : i.1 = 0
      · simp [hi0]
      · rw [if_neg hi0]
        have hpos : 0 < i.1 := Nat.pos_of_ne_zero hi0
        exact Nat.choose_eq_zero_of_lt (by omega)
    refine ⟨oneRep (k + 1), (isBinomRep_one (k + 1) (by omega)).1, ?_, ?_⟩
    · have h1 : sumC (oneRep (k + 1)) = 1 :=
        (isBinomRep_one (k + 1) (by omega)).2
      rw [h1, hsum_s]
    · have hkm := kmShadow_eq_sum (oneRep (k + 1)) (isBinomRep_one (k + 1) (by omega))
      have h1 : shadowC (oneRep (k + 1)) = 1 := by
        have : shadowC (oneRep (k + 1)) = kmShadow (k + 1) 1 := by
          rw [hkm]; rfl
        rw [this, kmShadow_one (k + 1) (by omega)]
      rw [h1, hsh_s]

/-- Long-tuple increment: if `s 0 ≠ 0`, one can increase the sum by `1` keeping the
shadow unchanged. -/
lemma long_step {k : ℕ} {s : Fin (k + 1) → ℕ} (hs : StrictMono s)
    (hs0 : s (0 : Fin (k + 1)) ≠ 0) :
    ∃ s' : Fin (k + 1) → ℕ, StrictMono s' ∧ sumC s' = sumC s + 1 ∧
      shadowC s' = shadowC s := by
  let s0 := s (0 : Fin (k + 1))
  set t := firstRunEnd s0 s with ht_def
  have hk0 : 0 < k + 1 := by omega
  have hs0eq : s0 = s ⟨0, hk0⟩ := by simp [s0]
  have hs0pos : 1 ≤ s0 := by omega
  have ht_le : t ≤ k + 1 := by
    by_cases h : ∃ j : ℕ, ∃ hj : j < k + 1, s0 + j < s ⟨j, hj⟩
    · have hspec := firstRunEnd_spec (k := k + 1) (s0 := s0) (s := s) h
      rw [← ht_def] at hspec
      exact le_of_lt hspec.1
    · rw [show t = k + 1 from by rw [ht_def]; exact firstRunEnd_eq_k h]
  have ht_pos : 0 < t := by
    by_cases h : ∃ j : ℕ, ∃ hj : j < k + 1, s0 + j < s ⟨j, hj⟩
    · by_contra hz
      have ht0 : t = 0 := by omega
      have hfind : t = Nat.find h := by
        rw [ht_def]
        unfold firstRunEnd
        rw [dif_pos h]
      rw [ht0] at hfind
      have hp := Nat.find_spec h
      rw [← hfind] at hp
      obtain ⟨h0, hlt⟩ := hp
      have hzero : (⟨0, h0⟩ : Fin (k + 1)) = (0 : Fin (k + 1)) := by ext; simp
      rw [hzero] at hlt
      simp [s0] at hlt
    · rw [show t = k + 1 from by rw [ht_def]; exact firstRunEnd_eq_k h]; omega
  let s' : Fin (k + 1) → ℕ := fun i =>
    if i.1 < t - 1 then i.1
    else if i.1 = t - 1 then s0 + t
    else s i
  have hs'_lt : ∀ i : Fin (k + 1), i.1 < t - 1 → s' i = i.1 := by
    intro i hi; simp [s', hi]
  have hs'_eq : ∀ i : Fin (k + 1), i.1 = t - 1 → s' i = s0 + t := by
    intro i hi
    have h1 : ¬ (i.1 < t - 1) := by omega
    simp [s', h1, hi]
  have hs'_gt : ∀ i : Fin (k + 1), t - 1 < i.1 → s' i = s i := by
    intro i hi
    have h1 : ¬ (i.1 < t - 1) := by omega
    have h2 : i.1 ≠ t - 1 := by omega
    simp [s', h1, h2]
  have hs_lt_t : ∀ i (hit : i < t) (hik : i < k + 1), s ⟨i, hik⟩ = s0 + i := by
    intro i hit hik
    exact eval_eq_add_of_lt_firstRunEnd hs hk0 hs0eq hit hik
  have hgt_t : ∀ j : Fin (k + 1), t ≤ j.1 → s0 + t < s j := by
    intro j hj
    have htk : t < k + 1 := by omega
    have hspec_t : s0 + t < s ⟨t, htk⟩ := by
      by_cases h : ∃ j : ℕ, ∃ hj : j < k + 1, s0 + j < s ⟨j, hj⟩
      · have hs' := firstRunEnd_spec (k := k + 1) (s0 := s0) (s := s) h
        rw [← ht_def] at hs'
        exact hs'.2
      · exfalso
        have htk' : t = k + 1 := by rw [ht_def]; exact firstRunEnd_eq_k h
        omega
    have hle : (⟨t, htk⟩ : Fin (k + 1)) ≤ j := by rw [Fin.le_def]; exact hj
    exact lt_of_lt_of_le hspec_t (hs.monotone hle)
  have hstrict : StrictMono s' := by
    intro i j hij
    have hijv : i.1 < j.1 := Fin.lt_def.mp hij
    by_cases hj1 : j.1 < t - 1
    · rw [hs'_lt j hj1, hs'_lt i (by omega)]
      exact hijv
    · by_cases hj2 : j.1 = t - 1
      · have hi1 : i.1 < t - 1 := by omega
        rw [hs'_eq j hj2, hs'_lt i hi1]
        omega
      · have hjgt : t - 1 < j.1 := by omega
        have hgt : s0 + t < s j := hgt_t j (by omega)
        rw [hs'_gt j hjgt]
        by_cases hi1 : i.1 < t - 1
        · rw [hs'_lt i hi1]; omega
        · by_cases hi2 : i.1 = t - 1
          · rw [hs'_eq i hi2]; exact hgt
          · have higt : t - 1 < i.1 := by omega
            rw [hs'_gt i higt]
            exact hs hij
  -- sum identity
  have hsum' : sumC s' = sumC s + 1 := by
    have hsplit_s' := sumC_split ht_le s'
    have hsplit_s := sumC_split ht_le s
    have htail : (∑ j ∈ Finset.range (k + 1 - t), Nat.choose (tupleFun s' (t + j)) (t + j + 1))
        = ∑ j ∈ Finset.range (k + 1 - t), Nat.choose (tupleFun s (t + j)) (t + j + 1) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjlt : t + j < k + 1 := by
        have := Finset.mem_range.mp hj; omega
      rw [tupleFun_of_lt s' hjlt, tupleFun_of_lt s hjlt]
      have hgt : t - 1 < t + j := by omega
      rw [hs'_gt ⟨t + j, hjlt⟩ hgt]
    have hfirst_s' : (∑ i ∈ Finset.range t, Nat.choose (tupleFun s' i) (i + 1))
        = Nat.choose (s0 + t) t := by
      have ht_split : t = (t - 1) + 1 := by omega
      rw [ht_split, Finset.sum_range_succ]
      have hzero : (∑ i ∈ Finset.range (t - 1), Nat.choose (tupleFun s' i) (i + 1)) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have hit : i < t - 1 := Finset.mem_range.mp hi
        have hik : i < k + 1 := by omega
        rw [tupleFun_of_lt s' hik, hs'_lt ⟨i, hik⟩ hit]
        exact Nat.choose_eq_zero_of_lt (Nat.lt_succ_self i)
      rw [hzero, zero_add]
      have hik : t - 1 < k + 1 := by omega
      rw [tupleFun_of_lt s' hik, hs'_eq ⟨t - 1, hik⟩ rfl]
      congr 1
      omega
    have hfirst_s : (∑ i ∈ Finset.range t, Nat.choose (tupleFun s i) (i + 1))
        = Nat.choose (s0 + t) t - 1 := by
      have h := sum_choose_run_add_one s0 t
      have heq : (∑ i ∈ Finset.range t, Nat.choose (tupleFun s i) (i + 1))
          = ∑ i ∈ Finset.range t, Nat.choose (s0 + i) (i + 1) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hit : i < t := Finset.mem_range.mp hi
        have hik : i < k + 1 := by omega
        rw [tupleFun_of_lt s hik, hs_lt_t i hit hik]
      rw [heq]
      omega
    have hposC : 1 ≤ Nat.choose (s0 + t) t := Nat.choose_pos (by omega)
    rw [hsplit_s', hsplit_s, hfirst_s', hfirst_s, htail]
    omega
  -- shadow identity
  have hshadow' : shadowC s' = shadowC s := by
    have hsplit_s' := shadowC_split ht_le s'
    have hsplit_s := shadowC_split ht_le s
    have htail : (∑ j ∈ Finset.range (k + 1 - t), shadowTerm (tupleFun s' (t + j)) (t + j))
        = ∑ j ∈ Finset.range (k + 1 - t), shadowTerm (tupleFun s (t + j)) (t + j) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjlt : t + j < k + 1 := by
        have := Finset.mem_range.mp hj; omega
      rw [tupleFun_of_lt s' hjlt, tupleFun_of_lt s hjlt]
      have hgt : t - 1 < t + j := by omega
      rw [hs'_gt ⟨t + j, hjlt⟩ hgt]
    have hfirst_s' : (∑ i ∈ Finset.range t, shadowTerm (tupleFun s' i) i)
        = Nat.choose (s0 + t - 1) (t - 1) := by
      have ht_split : t = (t - 1) + 1 := by omega
      rw [ht_split, Finset.sum_range_succ]
      have hzero : (∑ i ∈ Finset.range (t - 1), shadowTerm (tupleFun s' i) i) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have hit : i < t - 1 := Finset.mem_range.mp hi
        have hik : i < k + 1 := by omega
        rw [tupleFun_of_lt s' hik, hs'_lt ⟨i, hik⟩ hit]
        simp only [Fin.val_mk]
        unfold shadowTerm
        by_cases hi0 : i = 0
        · simp [hi0]
        · rw [if_neg hi0]
          have hpos : 0 < i := Nat.pos_of_ne_zero hi0
          exact Nat.choose_eq_zero_of_lt (by omega)
      rw [hzero, zero_add]
      have hik : t - 1 < k + 1 := by omega
      rw [tupleFun_of_lt s' hik, hs'_eq ⟨t - 1, hik⟩ rfl]
      unfold shadowTerm
      have hne : s0 + t ≠ 0 := by omega
      rw [if_neg hne]
      congr 1
      omega
    have hfirst_s : (∑ i ∈ Finset.range t, shadowTerm (tupleFun s i) i)
        = Nat.choose (s0 + t - 1) (t - 1) := by
      have heq : (∑ i ∈ Finset.range t, shadowTerm (tupleFun s i) i)
          = ∑ i ∈ Finset.range t, shadowTerm (s0 + i) i := by
        apply Finset.sum_congr rfl
        intro i hi
        have hit : i < t := Finset.mem_range.mp hi
        have hik : i < k + 1 := by omega
        rw [tupleFun_of_lt s hik, hs_lt_t i hit hik]
      rw [heq]
      have h := sum_shadowTerm_run (s0 - 1) t ht_pos
      have heq2 : (∑ i ∈ Finset.range t, shadowTerm (s0 + i) i)
          = ∑ i ∈ Finset.range t, shadowTerm ((s0 - 1) + 1 + i) i := by
        apply Finset.sum_congr rfl
        intro i _
        congr 2
        omega
      rw [heq2, h]
      congr 1
      omega
    rw [hsplit_s', hsplit_s, hfirst_s', hfirst_s, htail]
  exact ⟨s', hstrict, hsum', hshadow'⟩


/-- First form of Ábrego–Fernández-Merchant–Llano Lemma 1: the shadow function
increases by `1` at `a → a+1` exactly when the representation of `a` is short. -/
theorem kmShadow_succ_eq (k : ℕ) (hk : 1 ≤ k) (a : ℕ) :
    kmShadow k (a + 1) = kmShadow k a +
      (if binomRep k a ⟨0, by omega⟩ = 0 then 1 else 0) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  let s := binomRep (k' + 1) a
  have hrep : IsBinomRep (k' + 1) a s := isBinomRep_binomRep _ (by omega) a
  have hkm : kmShadow (k' + 1) a = shadowC s := by
    rw [kmShadow_eq_sum s hrep]; rfl
  by_cases hs0 : s (0 : Fin (k' + 1)) = 0
  · obtain ⟨s', hs', hsum', hsh'⟩ := short_step hrep.1 hs0
    have hrep' : IsBinomRep (k' + 1) (a + 1) s' := by
      refine ⟨hs', ?_⟩
      change sumC s' = a + 1
      have hsum_s : sumC s = a := hrep.2
      rw [hsum', hsum_s]
    have hkm' : kmShadow (k' + 1) (a + 1) = shadowC s' := by
      rw [kmShadow_eq_sum s' hrep']; rfl
    rw [hkm', hkm, hsh']
    have hs0b : binomRep (k' + 1) a ⟨0, by omega⟩ = 0 := by simpa using hs0
    rw [hs0b, if_pos rfl]
  · obtain ⟨s', hs', hsum', hsh'⟩ := long_step hrep.1 hs0
    have hrep' : IsBinomRep (k' + 1) (a + 1) s' := by
      refine ⟨hs', ?_⟩
      change sumC s' = a + 1
      have hsum_s : sumC s = a := hrep.2
      rw [hsum', hsum_s]
    have hkm' : kmShadow (k' + 1) (a + 1) = shadowC s' := by
      rw [kmShadow_eq_sum s' hrep']; rfl
    rw [hkm', hkm, hsh']
    have hs0b : ¬ (binomRep (k' + 1) a ⟨0, by omega⟩ = 0) := by simpa using hs0
    rw [if_neg hs0b]
    omega

lemma kmShadow_succ_le (k : ℕ) (hk : 1 ≤ k) (a : ℕ) :
    kmShadow k (a + 1) ≤ kmShadow k a + 1 := by
  rw [kmShadow_succ_eq k hk a]
  split_ifs <;> omega

lemma kmShadow_succ_ge (k : ℕ) (hk : 1 ≤ k) (a : ℕ) :
    kmShadow k a ≤ kmShadow k (a + 1) := by
  rw [kmShadow_succ_eq k hk a]
  split_ifs <;> omega

lemma kmShadow_mono (k : ℕ) (hk : 1 ≤ k) {a b : ℕ} (hab : a ≤ b) :
    kmShadow k a ≤ kmShadow k b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact le_trans ih (kmShadow_succ_ge k hk n)

lemma kmShadow_short_iff (k : ℕ) (hk : 1 ≤ k) (a : ℕ) :
    kmShadow k (a + 1) = kmShadow k a + 1 ↔ binomRep k a ⟨0, by omega⟩ = 0 := by
  rw [kmShadow_succ_eq k hk a]
  by_cases h : binomRep k a ⟨0, by omega⟩ = 0 <;> simp [h]



/-! ### Top-term decompositions and Lemma 3 -/

lemma sumC_eq_init_add {k : ℕ} (s : Fin (k + 1) → ℕ) :
    sumC s = sumC (Fin.init s) + Nat.choose (s (Fin.last k)) (k + 1) := by
  unfold sumC
  rw [Fin.sum_univ_castSucc]
  rfl

lemma shadowC_eq_init_add {k : ℕ} (s : Fin (k + 1) → ℕ) :
    shadowC s = shadowC (Fin.init s) + shadowTerm (s (Fin.last k)) k := by
  unfold shadowC
  rw [Fin.sum_univ_castSucc]
  rfl

lemma strictMono_init {k : ℕ} {s : Fin (k + 1) → ℕ} (hs : StrictMono s) :
    StrictMono (Fin.init s) := by
  intro i j hij
  exact hs (by simpa using Fin.castSucc_lt_castSucc_iff.mp hij)

lemma kmShadow_decomp {k : ℕ} {s : Fin (k + 1) → ℕ} (hs : StrictMono s) :
    kmShadow (k + 1) (sumC s)
      = kmShadow k (sumC (Fin.init s)) + shadowTerm (s (Fin.last k)) k := by
  have hrep : IsBinomRep (k + 1) (sumC s) s := ⟨hs, rfl⟩
  have hinit : IsBinomRep k (sumC (Fin.init s)) (Fin.init s) := ⟨strictMono_init hs, rfl⟩
  rw [kmShadow_eq_sum s hrep, kmShadow_eq_sum (Fin.init s) hinit]
  exact shadowC_eq_init_add s

lemma kmShadow_succ_le_of_le {k : ℕ} {a b : ℕ} (h : a ≤ b) :
    kmShadow (k + 1) a ≤ kmShadow (k + 1) b :=
  kmShadow_mono (k + 1) (by omega) h

/-- `shadowTerm x i ≤ C(x, i+1)` for all `x, i`. -/
lemma shadowTerm_le_choose (x i : ℕ) : shadowTerm x i ≤ Nat.choose x (i + 1) := by
  unfold shadowTerm
  by_cases hx : x = 0
  · simp [hx]
  · rw [if_neg hx]
    have hpas := Nat.choose_succ_succ (x - 1) i
    have hx' : x - 1 + 1 = x := by omega
    simp only [Nat.succ_eq_add_one] at hpas
    rw [hx'] at hpas
    omega

lemma shadowC_le_sumC {k : ℕ} (s : Fin k → ℕ) : shadowC s ≤ sumC s := by
  unfold shadowC sumC
  apply Finset.sum_le_sum
  intro i _
  exact shadowTerm_le_choose (s i) i.1

/-- The tuple `0,1,...,k-1, M` (length `k+1`). -/
def topTuple (k M : ℕ) : Fin (k + 1) → ℕ :=
  Fin.snoc (α := fun _ => ℕ) (fun i : Fin k => i.1) M

lemma strictMono_topTuple {k M : ℕ} (hM : k ≤ M) : StrictMono (topTuple k M) := by
  apply strictMono_snoc_of
  · intro i j hij; exact hij
  · intro i
    have := i.isLt
    omega

lemma sumC_topTuple (k M : ℕ) :
    sumC (topTuple k M) = Nat.choose M (k + 1) := by
  unfold sumC topTuple
  rw [sum_choose_snoc]
  have h0 : (∑ i : Fin k, Nat.choose (i.1) (i.1 + 1)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    exact Nat.choose_eq_zero_of_lt (Nat.lt_succ_self i.1)
  rw [h0, zero_add]

lemma shadowC_topTuple (k M : ℕ) (hM : 1 ≤ M) (hkM : k ≤ M) :
    shadowC (topTuple k M) = Nat.choose (M - 1) k := by
  unfold shadowC
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  have h0 : (∑ i : Fin k, shadowTerm (topTuple k M i.castSucc) i.1) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [topTuple, Fin.snoc_castSucc]
    unfold shadowTerm
    by_cases hi : i.1 = 0
    · simp [hi]
    · rw [if_neg hi]
      have hpos : 0 < i.1 := Nat.pos_of_ne_zero hi
      exact Nat.choose_eq_zero_of_lt (by omega)
  rw [h0, zero_add]
  change shadowTerm (topTuple k M (Fin.last k)) k = Nat.choose (M - 1) k
  rw [topTuple, Fin.snoc_last]
  unfold shadowTerm
  rw [if_neg (by omega : M ≠ 0)]

/-- Monotonicity of `kmShadow` under binomial coefficient comparison. -/
lemma kmShadow_topTuple (k M : ℕ) (hM : 1 ≤ M) (hkM : k ≤ M) :
    kmShadow (k + 1) (Nat.choose M (k + 1)) = Nat.choose (M - 1) k := by
  have hrep : IsBinomRep (k + 1) (Nat.choose M (k + 1)) (topTuple k M) :=
    ⟨strictMono_topTuple hkM, sumC_topTuple k M⟩
  rw [kmShadow_eq_sum (topTuple k M) hrep]
  have := shadowC_topTuple k M hM hkM
  unfold shadowC at this
  exact this

/-- Upper bound `n < C(top+1, k+1)` for a strict tuple of length `k+1`. -/
lemma sumC_lt_choose_top_succ {k : ℕ} {s : Fin (k + 1) → ℕ} (hs : StrictMono s) :
    sumC s < Nat.choose (s (Fin.last k) + 1) (k + 1) := by
  have hinit := sum_choose_init_le hs
  have hsum := sumC_eq_init_add s
  -- sum_choose_init_le gives sum over Fin k of s i.castSucc; equals sumC (init s)
  have hinit' : sumC (Fin.init s) ≤ Nat.choose (s (Fin.last k)) k - 1 := by
    unfold sumC
    simpa [Fin.init] using hinit
  have htop : k ≤ s (Fin.last k) := by
    simpa using le_of_strictMono_fin hs (Fin.last k)
  have hpos : 1 ≤ Nat.choose (s (Fin.last k)) k := Nat.choose_pos htop
  have hpas := Nat.choose_succ_succ (s (Fin.last k)) k
  have hpas' : Nat.choose (s (Fin.last k) + 1) (k + 1) =
      Nat.choose (s (Fin.last k)) k + Nat.choose (s (Fin.last k)) (k + 1) := by
    simpa [Nat.succ_eq_add_one] using hpas
  rw [hsum, hpas']
  omega

/-- Top coefficient of a strict tuple is at least the length minus one. -/
lemma top_ge {k : ℕ} {s : Fin (k + 1) → ℕ} (hs : StrictMono s) : k ≤ s (Fin.last k) := by
  simpa using le_of_strictMono_fin hs (Fin.last k)

/-- Top coefficient bound (Lemma 3 of arXiv:0809.3549). -/
theorem top_lt_of_lt_kmShadow {k' n a : ℕ} (han : a ≤ n)
    (ha : a < kmShadow (k' + 2) n) :
    binomRep (k' + 1) a (Fin.last k') < binomRep (k' + 2) n (Fin.last (k' + 1)) ∧
      binomRep (k' + 2) n (Fin.last (k' + 1)) ≤
        binomRep (k' + 2) (n - a) (Fin.last (k' + 1)) + 1 := by
  let r := binomRep (k' + 1) a
  let s := binomRep (k' + 2) n
  let q := binomRep (k' + 2) (n - a)
  have hr : IsBinomRep (k' + 1) a r := isBinomRep_binomRep _ (by omega) a
  have hs : IsBinomRep (k' + 2) n s := isBinomRep_binomRep _ (by omega) n
  have hq : IsBinomRep (k' + 2) (n - a) q := isBinomRep_binomRep _ (by omega) (n - a)
  have hs_sum : sumC s = n := hs.2
  have hq_sum : sumC q = n - a := hq.2
  have hr_sum : sumC r = a := hr.2
  let atop := r (Fin.last k')
  let ntop := s (Fin.last (k' + 1))
  let btop := q (Fin.last (k' + 1))
  have hs_top : s (Fin.last (k' + 1)) = ntop := rfl
  have hn_lt : n < Nat.choose (ntop + 1) (k' + 1 + 1) := by
    have h := sumC_lt_choose_top_succ hs.1
    rw [hs_sum] at h
    simpa [s, ntop, hs_top] using h
  have hq_lt : n - a < Nat.choose (btop + 1) (k' + 1 + 1) := by
    have h := sumC_lt_choose_top_succ hq.1
    rw [hq_sum] at h
    simpa [q, btop] using h
  constructor
  · by_contra hlt
    push Not at hlt
    have hat_ge : ntop ≤ atop := hlt
    have ha_ge : Nat.choose ntop (k' + 1) ≤ a := by
      have htop : Nat.choose atop (k' + 1) ≤ a := by
        rw [← hr_sum]
        exact Finset.single_le_sum (f := fun i : Fin (k' + 1) =>
            Nat.choose (r i) (i.1 + 1)) (fun i _ => Nat.zero_le _)
          (Finset.mem_univ (Fin.last k'))
      exact le_trans (Nat.choose_le_choose (k' + 1) hat_ge) htop
    have hmono : kmShadow (k' + 2) n ≤
        kmShadow (k' + 2) (Nat.choose (ntop + 1) (k' + 2)) :=
      kmShadow_mono (k' + 2) (by omega) (le_of_lt hn_lt)
    have hnt_ge : 1 ≤ ntop + 1 := by omega
    have hntk : k' + 1 ≤ ntop + 1 := by
      have := top_ge hs.1
      have htop : s (Fin.last (k' + 1)) = ntop := rfl
      rw [htop] at this
      omega
    have heval : kmShadow (k' + 2) (Nat.choose (ntop + 1) (k' + 2)) = Nat.choose ntop (k' + 1) := by
      have := kmShadow_topTuple (k' + 1) (ntop + 1) hnt_ge hntk
      simpa using this
    omega
  · by_contra hle
    push Not at hle
    have hle' : btop + 1 < ntop := hle
    have hb_lt : n - a < Nat.choose (ntop - 1) (k' + 1 + 1) := by
      have hble : btop + 1 ≤ ntop - 1 := by omega
      have hlechoose : Nat.choose (btop + 1) (k' + 1 + 1) ≤
          Nat.choose (ntop - 1) (k' + 1 + 1) := Nat.choose_le_choose _ hble
      omega
    have hnt_ge : k' + 1 ≤ ntop := by
      have := top_ge hs.1
      have htop : s (Fin.last (k' + 1)) = ntop := rfl
      rw [htop] at this
      exact this
    have hsum_init := sumC_eq_init_add s
    rw [hs_sum, hs_top] at hsum_init
    have hinit_sum : sumC (Fin.init s) = n - Nat.choose ntop (k' + 1 + 1) := by omega
    have hdecomp : kmShadow (k' + 2) n =
        shadowC (Fin.init s) + Nat.choose (ntop - 1) (k' + 1) := by
      have h := kmShadow_decomp hs.1
      rw [hs_sum] at h
      have hinitrep : IsBinomRep (k' + 1) (sumC (Fin.init s)) (Fin.init s) :=
        ⟨strictMono_init hs.1, rfl⟩
      have h2 : kmShadow (k' + 1 + 1) n =
          shadowC (Fin.init s) + shadowTerm (s (Fin.last (k' + 1))) (k' + 1) := by
        rw [h, kmShadow_eq_sum (Fin.init s) hinitrep]
        rfl
      have h3 : shadowTerm (s (Fin.last (k' + 1))) (k' + 1) =
          Nat.choose (ntop - 1) (k' + 1) := by
        have hst : s (Fin.last (k' + 1)) = ntop := rfl
        rw [hst]
        unfold shadowTerm
        rw [if_neg (by omega : ntop ≠ 0)]
      have h2' : kmShadow (k' + 2) n =
          shadowC (Fin.init s) + shadowTerm (s (Fin.last (k' + 1))) (k' + 1) := h2
      rw [h2', h3]
    have hshadow_le : shadowC (Fin.init s) ≤ sumC (Fin.init s) := shadowC_le_sumC (Fin.init s)
    have hpas := Nat.choose_succ_succ (ntop - 1) (k' + 1)
    have hsub : ntop - 1 + 1 = ntop := by omega
    simp only [Nat.succ_eq_add_one] at hpas
    rw [hsub] at hpas
    have hCle : Nat.choose (ntop - 1) (k' + 1 + 1) ≤ n := by
      have hle1 : Nat.choose (ntop - 1) (k' + 1 + 1) ≤ Nat.choose ntop (k' + 1 + 1) :=
        Nat.choose_le_choose _ (by omega)
      omega
    have hchoose_eq : n - Nat.choose (ntop - 1) (k' + 1 + 1) =
        Nat.choose (ntop - 1) (k' + 1) + sumC (Fin.init s) := by omega
    omega


/-! ### Extended representations (for Case 1 of Theorem 1) -/

/-- Sum with bottom index starting at 0: `∑_{i=0}^{L-1} C(A_i, i)`. -/
def sumExt {L : ℕ} (A : Fin L → ℕ) : ℕ :=
  ∑ i : Fin L, Nat.choose (A i) i.1

lemma sumExt_eq_range {L : ℕ} (A : Fin L → ℕ) :
    sumExt A = ∑ i ∈ Finset.range L, Nat.choose (tupleFun A i) i := by
  unfold sumExt
  rw [← Fin.sum_univ_eq_sum_range (fun i => Nat.choose (tupleFun A i) i) L]
  apply Finset.sum_congr rfl
  intro i _
  have hik : i.1 < L := i.isLt
  simp [tupleFun, hik]

lemma sumExt_eq_one_add_sumC {K : ℕ} (A : Fin (K + 1) → ℕ) :
    sumExt A = 1 + sumC (fun i : Fin K => A i.succ) := by
  unfold sumExt sumC
  rw [Fin.sum_univ_succ]
  simp [Fin.val_succ]

lemma strictMono_succ_tail {K : ℕ} {A : Fin (K + 1) → ℕ} (hA : StrictMono A) :
    StrictMono (fun i : Fin K => A i.succ) := by
  intro i j hij
  exact hA (Fin.succ_lt_succ_iff.mpr hij)

/-- Shadow of a number given by an extended tuple. -/
lemma kmShadow_sumExt {K : ℕ} {A : Fin (K + 1) → ℕ} (hA : StrictMono A) :
    kmShadow K (sumExt A) = ∑ i : Fin K, shadowTerm (A i.succ) i.1 := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · unfold kmShadow
    simp
  · have htail_strict : StrictMono (fun i : Fin K => A i.succ) := strictMono_succ_tail hA
    have htail_rep : IsBinomRep K (sumC (fun i : Fin K => A i.succ))
        (fun i : Fin K => A i.succ) := ⟨htail_strict, rfl⟩
    have hnonzero : (fun i : Fin K => A i.succ) ⟨0, by omega⟩ ≠ 0 := by
      have hlt : (0 : Fin (K + 1)) < (⟨0, hK⟩ : Fin K).succ := by
        rw [Fin.lt_def]
        simp [Fin.val_succ]
      have h0 := hA hlt
      have h0nonneg : 0 ≤ A (0 : Fin (K + 1)) := Nat.zero_le _
      have : 0 < A (⟨0, hK⟩ : Fin K).succ := by omega
      simpa using Nat.ne_of_gt this
    have hsum := sumExt_eq_one_add_sumC A
    rw [hsum, show 1 + sumC (fun i : Fin K => A i.succ)
        = sumC (fun i : Fin K => A i.succ) + 1 by omega,
      kmShadow_succ_eq K hK]
    have hne : binomRep K (sumC (fun i : Fin K => A i.succ)) ⟨0, by omega⟩ ≠ 0 := by
      have hEq : binomRep K (sumC (fun i : Fin K => A i.succ)) = fun i => A i.succ :=
        ((eq_binomRep_iff hK (fun i : Fin K => A i.succ)).mpr htail_rep).symm
      rw [hEq]
      exact hnonzero
    rw [if_neg hne, add_zero]
    rw [kmShadow_eq_sum (fun i : Fin K => A i.succ) htail_rep]

/-- Extended tuple constructed from `r` at its first strict diagonal crossing `u`. -/
noncomputable def extTuple {K : ℕ} (r : Fin K → ℕ) {u : ℕ} (hu : u < K) : Fin (K + 1) → ℕ :=
  fun i => if i.1 ≤ u + 1 then r ⟨u, hu⟩ - u - 2 + i.1
           else r ⟨i.1 - 1, by omega⟩

lemma extTuple_strictMono {K : ℕ} {r : Fin K → ℕ} (hr : StrictMono r) {u : ℕ} (hu : u < K)
    (hext : u + 2 ≤ r ⟨u, hu⟩) : StrictMono (extTuple r hu) := by
  intro i j hij
  have hijv : i.1 < j.1 := Fin.lt_def.mp hij
  unfold extTuple
  by_cases hi : i.1 ≤ u + 1
  · by_cases hj : j.1 ≤ u + 1
    · rw [if_pos hi, if_pos hj]
      omega
    · rw [if_pos hi, if_neg hj]
      have hle : r ⟨u, hu⟩ ≤ r ⟨j.1 - 1, by omega⟩ := by
        apply hr.monotone
        rw [Fin.le_def]
        simp only [Fin.val_mk]
        omega
      have hle2 : r ⟨u, hu⟩ - u - 2 + i.1 ≤ r ⟨u, hu⟩ - 1 := by omega
      omega
  · have hj : ¬ j.1 ≤ u + 1 := by omega
    rw [if_neg hi, if_neg hj]
    apply hr
    rw [Fin.lt_def]
    simp only [Fin.val_mk]
    omega

lemma sumExt_extTuple {K : ℕ} {r : Fin K → ℕ} (hr : StrictMono r) {u : ℕ} (hu : u < K)
    (hbelow : ∀ i (hi : i < u), r ⟨i, by omega⟩ = i) (hext : u + 2 ≤ r ⟨u, hu⟩) :
    sumExt (extTuple r hu) = sumC r := by
  rw [sumExt_eq_range]
  set N := r ⟨u, hu⟩ - u - 2 with hN
  have hNru : N + u + 2 = r ⟨u, hu⟩ := by omega
  have hu2le : u + 2 ≤ K + 1 := by omega
  -- split the range K+1 at u+2
  rw [sum_range_split hu2le (fun i => Nat.choose (tupleFun (extTuple r hu) i) i)]
  -- first part i < u+2
  have hfirst : (∑ i ∈ Finset.range (u + 2),
      Nat.choose (tupleFun (extTuple r hu) i) i) = Nat.choose (r ⟨u, hu⟩) (u + 1) := by
    have heq : (∑ i ∈ Finset.range (u + 2),
        Nat.choose (tupleFun (extTuple r hu) i) i)
        = ∑ i ∈ Finset.range (u + 2), Nat.choose (N + i) i := by
      apply Finset.sum_congr rfl
      intro i hi
      have hik : i < K + 1 := by
        have := Finset.mem_range.mp hi; omega
      rw [tupleFun_of_lt _ hik]
      have his : i ≤ u + 1 := by
        have := Finset.mem_range.mp hi; omega
      simp [extTuple, his, N]
    rw [heq]
    have h := sum_range_choose_add N (u + 1)
    -- h : ∑ j∈range (u+2) C(N+j, j) = C(N+(u+1)+1, u+1)
    convert h using 2
    omega
  -- second part
  have hsecond : (∑ j ∈ Finset.range (K + 1 - (u + 2)),
      Nat.choose (tupleFun (extTuple r hu) (u + 2 + j)) (u + 2 + j))
      = ∑ j ∈ Finset.range (K - (u + 1)),
          Nat.choose (tupleFun r (u + 1 + j)) (u + 1 + j + 1) := by
    have hlen : K + 1 - (u + 2) = K - (u + 1) := by omega
    rw [hlen]
    apply Finset.sum_congr rfl
    intro j hj
    have hjlt : u + 1 + j < K := by
      have := Finset.mem_range.mp hj; omega
    have hik : u + 2 + j < K + 1 := by omega
    rw [tupleFun_of_lt _ hik, tupleFun_of_lt r hjlt]
    have hnot : ¬ (u + 2 + j ≤ u + 1) := by omega
    simp only [extTuple, if_neg hnot]
    have hidx : (⟨u + 2 + j - 1, by omega⟩ : Fin K) = ⟨u + 1 + j, hjlt⟩ := by
      ext
      simp only [Fin.val_mk]
      omega
    have hbot : u + 2 + j = u + 1 + j + 1 := by omega
    rw [hidx, hbot]
  rw [hfirst, hsecond]
  -- compare with sumC r
  rw [sumC_eq_range]
  have husplit := sum_range_split (show u + 1 ≤ K by omega)
    (fun i => Nat.choose (tupleFun r i) (i + 1))
  rw [husplit]
  have hzero : (∑ i ∈ Finset.range (u + 1), Nat.choose (tupleFun r i) (i + 1))
      = Nat.choose (r ⟨u, hu⟩) (u + 1) := by
    rw [show u + 1 = u + 1 from rfl]
    have hsplit2 := Finset.sum_range_succ (fun i => Nat.choose (tupleFun r i) (i + 1)) u
    rw [hsplit2]
    have hz : (∑ i ∈ Finset.range u, Nat.choose (tupleFun r i) (i + 1)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hiu : i < u := Finset.mem_range.mp hi
      have hik : i < K := by omega
      rw [tupleFun_of_lt r hik, hbelow i hiu]
      exact Nat.choose_eq_zero_of_lt (Nat.lt_succ_self i)
    rw [hz, zero_add]
    have hik : u < K := hu
    rw [tupleFun_of_lt r hik]
  rw [hzero]



/-! ### Case 1(i) transformation -/

lemma strictMono_min {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f g : α → β} (hf : StrictMono f) (hg : StrictMono g) :
    StrictMono (fun x => min (f x) (g x)) := by
  intro i j hij
  have hfi := hf hij
  have hgi := hg hij
  change min (f i) (g i) < min (f j) (g j)
  rcases le_total (f i) (g i) with h | h
  · rw [min_eq_left h]
    exact lt_min hfi (lt_of_le_of_lt h hgi)
  · rw [min_eq_right h]
    exact lt_min (lt_of_le_of_lt h hfi) hgi

lemma strictMono_max {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f g : α → β} (hf : StrictMono f) (hg : StrictMono g) :
    StrictMono (fun x => max (f x) (g x)) := by
  intro i j hij
  have hfi := hf hij
  have hgi := hg hij
  change max (f i) (g i) < max (f j) (g j)
  rcases le_total (f i) (g i) with h | h
  · rw [max_eq_right h]
    exact lt_of_lt_of_le hgi (le_max_right _ _)
  · rw [max_eq_left h]
    exact lt_of_lt_of_le hfi (le_max_left _ _)

lemma strictMono_cons_of {K : ℕ} {x : ℕ} {g : Fin K → ℕ} (hg : StrictMono g)
    (hx : ∀ j : Fin K, x < g j) :
    StrictMono (Fin.cons (α := fun _ => ℕ) x g) := by
  intro i j hij
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
  · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · exact absurd hij (lt_irrefl _)
    · rw [Fin.cons_zero, Fin.cons_succ]
      exact hx j'
  · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · exact absurd hij (Fin.not_lt_zero i'.succ)
    · rw [Fin.cons_succ, Fin.cons_succ]
      exact hg (Fin.succ_lt_succ_iff.mp hij)

lemma strictMono_snoc_of_lt {K : ℕ} {g : Fin K → ℕ} {x : ℕ} (hg : StrictMono g)
    (hx : ∀ j : Fin K, g j < x) :
    StrictMono (Fin.snoc (α := fun _ => ℕ) g x) := strictMono_snoc_of hg hx

/-- The `α`-representation of Case 1(i). -/
def alphaRep {K : ℕ} (A : Fin (K + 1) → ℕ) (q : Fin (K + 1) → ℕ) : Fin K → ℕ :=
  fun j => min (A j.succ) (q j.castSucc)

/-- The extended tuple of `β` in Case 1(i). -/
def betaExt {K : ℕ} (A : Fin (K + 1) → ℕ) (q : Fin (K + 1) → ℕ) : Fin (K + 2) → ℕ :=
  Fin.cons (α := fun _ => ℕ) (A 0)
    (Fin.snoc (α := fun _ => ℕ)
      (fun j : Fin K => max (A j.succ) (q j.castSucc)) (q (Fin.last K)))

lemma sumC_le_sumC {K : ℕ} {f g : Fin K → ℕ} (h : ∀ i, f i ≤ g i) :
    sumC f ≤ sumC g := by
  unfold sumC
  exact Finset.sum_le_sum fun i _ => Nat.choose_le_choose _ (h i)


lemma alphaRep_strictMono {K : ℕ} {A : Fin (K + 1) → ℕ} {q : Fin (K + 1) → ℕ}
    (hA : StrictMono A) (hq : StrictMono q) : StrictMono (alphaRep A q) := by
  unfold alphaRep
  apply strictMono_min
  · intro i j hij
    exact hA (Fin.succ_lt_succ_iff.mpr hij)
  · intro i j hij
    exact hq (Fin.castSucc_lt_castSucc_iff.mpr hij)

lemma betaExt_strictMono {K : ℕ} {A : Fin (K + 1) → ℕ} {q : Fin (K + 1) → ℕ}
    (hA : StrictMono A) (hq : StrictMono q)
    (hlast : A (Fin.last K) < q (Fin.last K)) :
    StrictMono (betaExt A q) := by
  unfold betaExt
  apply strictMono_cons_of
  · apply strictMono_snoc_of_lt
    · exact strictMono_max
        (fun i j hij => hA (Fin.succ_lt_succ_iff.mpr hij))
        (fun i j hij => hq (Fin.castSucc_lt_castSucc_iff.mpr hij))
    · intro j
      have h1 : q j.castSucc < q (Fin.last K) := by
        apply hq
        rw [Fin.lt_def]
        simp only [Fin.val_castSucc, Fin.val_last]
        exact j.isLt
      have h2 : A j.succ ≤ A (Fin.last K) := by
        apply hA.monotone
        rw [Fin.le_def]
        simp only [Fin.val_succ, Fin.val_last]
        exact Nat.succ_le_of_lt j.isLt
      exact max_lt (lt_of_le_of_lt h2 hlast) h1
  · intro j
    rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
    · rw [Fin.snoc_castSucc]
      apply lt_of_lt_of_le _ (le_max_left _ _)
      apply hA
      rw [Fin.lt_def]
      simp only [Fin.val_zero, Fin.val_succ]
      omega
    · rw [Fin.snoc_last]
      exact lt_of_le_of_lt (hA.monotone (by
        rw [Fin.le_def]; simp only [Fin.val_zero, Fin.val_last]; omega)) hlast

lemma choose_min_add_max (x y i : ℕ) :
    Nat.choose (min x y) i + Nat.choose (max x y) i = Nat.choose x i + Nat.choose y i := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h]; omega

lemma shadowTerm_min_add_max (x y i : ℕ) :
    shadowTerm (min x y) i + shadowTerm (max x y) i = shadowTerm x i + shadowTerm y i := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h]; omega

lemma sumExt_betaExt {K : ℕ} (A : Fin (K + 1) → ℕ) (q : Fin (K + 1) → ℕ) :
    sumExt (betaExt A q) + sumC (alphaRep A q) = sumExt A + sumC q := by
  let h : Fin K → ℕ := fun j => max (A j.succ) (q j.castSucc)
  let g : Fin (K + 1) → ℕ := Fin.snoc (α := fun _ => ℕ) h (q (Fin.last K))
  have hg : sumC g = sumC h + Nat.choose (q (Fin.last K)) (K + 1) := sum_choose_snoc K h (q (Fin.last K))
  have hbeta : sumExt (betaExt A q) = 1 + sumC g := by
    simpa [g, betaExt, Fin.cons_succ] using sumExt_eq_one_add_sumC (betaExt A q)
  have hA_sum : sumExt A = 1 + sumC (fun j : Fin K => A j.succ) := sumExt_eq_one_add_sumC A
  have hq_sum : sumC q = sumC (fun j : Fin K => q j.castSucc) + Nat.choose (q (Fin.last K)) (K + 1) := by
    have h := sumC_eq_init_add q
    have hfun : Fin.init q = (fun j : Fin K => q j.castSucc) := rfl
    rwa [hfun] at h
  have hminmax : sumC h + sumC (alphaRep A q) =
      sumC (fun j : Fin K => A j.succ) + sumC (fun j : Fin K => q j.castSucc) := by
    unfold sumC alphaRep
    change (∑ j : Fin K, Nat.choose (max (A j.succ) (q j.castSucc)) (j.1 + 1)) +
        (∑ j : Fin K, Nat.choose (min (A j.succ) (q j.castSucc)) (j.1 + 1)) = _
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have hch := choose_min_add_max (A j.succ) (q j.castSucc) (j.1 + 1)
    change Nat.choose (max (A j.succ) (q j.castSucc)) (j.1 + 1) +
        Nat.choose (min (A j.succ) (q j.castSucc)) (j.1 + 1) =
      Nat.choose (A j.succ) (j.1 + 1) + Nat.choose (q j.castSucc) (j.1 + 1)
    omega
  rw [hbeta, hg, hA_sum, hq_sum]
  omega

end NumericalSemigroup.Macaulay
