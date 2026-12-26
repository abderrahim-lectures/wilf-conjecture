import NumericalSemigroup.Paper6Constraints

/-!
# Paper 6, Section 6: residue-sum packing infrastructure

This file proves the two finite combinatorial inputs to `lem:rs` and `lem:rsg`:

* `sum_distinct_in_range`: the sum of `k` distinct integers in `[0, m-1]` lies
  between `k(k-1)/2` and `k(2m-k-1)/2`;
* `sym_sum_double_count`: double counting of multiset sums,
  `b * ∑_{μ ∈ B.sym r} s(μ) = r * B_r * ∑_{x ∈ B} x`.
-/

open scoped BigOperators
open NumericalSemigroup Section5 Depth5Gen Depth5Bands
open NumericalSemigroup.GeneralProfileBands
open NumericalSemigroup.Paper6Constraints

namespace NumericalSemigroup.Paper6Constraints

noncomputable section

/-! ## Extremal sums of distinct integers in a range -/

/-- A strictly increasing map `Fin k ↪o ℕ` dominates the identity. -/
lemma fin_le_orderEmb {k : ℕ} (e : Fin k ↪o ℕ) (i : Fin k) : (i : ℕ) ≤ e i := by
  have h : ∀ n (hn : n < k), n ≤ e ⟨n, hn⟩ := by
    intro n
    induction n with
    | zero => intro hn; exact Nat.zero_le _
    | succ n ih =>
        intro hn
        have hn' : n < k := by omega
        have hlt : e ⟨n, hn'⟩ < e ⟨n + 1, hn⟩ :=
          e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self n))
        have hle := ih hn'
        omega
  exact h i.val i.isLt

/-- Lower bound on the sum of a finset of distinct naturals below `m`:
`k (k-1) ≤ 2 ∑ x`. -/
lemma sum_range_lower (R : Finset ℕ) {m : ℕ} (hR : R ⊆ Finset.range m) :
    (R.card : ℤ) * ((R.card : ℤ) - 1) ≤
      2 * ∑ x ∈ R, (x : ℤ) := by
  classical
  by_cases hk0 : R.card = 0
  · have hz : R = ∅ := Finset.card_eq_zero.mp hk0
    simp [hz]
  · have hk1 : 1 ≤ R.card := by omega
    let e : Fin R.card ↪o ℕ := R.orderEmbOfFin rfl
    have hsum_eq : ∑ x ∈ R, (x : ℤ) = ∑ i : Fin R.card, ((e i : ℕ) : ℤ) := by
      have h1 : ∑ x ∈ R, (x : ℤ) = ∑ x : ↥R, ((x : ℕ) : ℤ) := by
        rw [Finset.univ_eq_attach R]
        exact (Finset.sum_attach R (fun x : ℕ => (x : ℤ))).symm
      rw [h1]
      let e' : Fin R.card ≃o ↥R := R.orderIsoOfFin rfl
      have h2 : (∑ i : Fin R.card, ((e i : ℕ) : ℤ)) =
          ∑ x : ↥R, ((x : ℕ) : ℤ) := by
        apply Fintype.sum_equiv e'
        intro i
        have hcoe := Finset.coe_orderIsoOfFin_apply R (rfl : R.card = R.card) i
        exact congrArg (fun x : ℕ => (x : ℤ)) hcoe.symm
      exact h2.symm
    have hid_le : ∑ i : Fin R.card, ((i : ℕ) : ℤ) ≤
        ∑ i : Fin R.card, ((e i : ℕ) : ℤ) := by
      apply Finset.sum_le_sum
      intro i _
      exact_mod_cast fin_le_orderEmb e i
    have hid : 2 * ∑ i : Fin R.card, ((i : ℕ) : ℤ) =
        (R.card : ℤ) * ((R.card : ℤ) - 1) := by
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (i : ℤ)) R.card]
      have h2 := congrArg (fun n : ℕ => (n : ℤ)) (Finset.sum_range_id_mul_two R.card)
      have hkcast : ((R.card - 1 : ℕ) : ℤ) = (R.card : ℤ) - 1 := by omega
      push_cast at h2
      rw [hkcast] at h2
      linarith
    rw [hsum_eq, ← hid]
    exact mul_le_mul_of_nonneg_left hid_le (by norm_num)

/-- Upper bound on the sum of a finset of distinct naturals below `m`:
`2 ∑ x ≤ k (2m - k - 1)`. -/
lemma sum_range_upper (R : Finset ℕ) {m : ℕ} (hR : R ⊆ Finset.range m) :
    2 * ∑ x ∈ R, (x : ℤ) ≤
      (R.card : ℤ) * (2 * (m : ℤ) - (R.card : ℤ) - 1) := by
  classical
  let g : ℕ → ℕ := fun x => m - 1 - x
  let R' := R.image g
  have hmemR : ∀ x ∈ R, x < m := fun x hx => Finset.mem_range.mp (hR hx)
  have hR' : R' ⊆ Finset.range m := by
    intro y hy
    rw [Finset.mem_image] at hy
    rcases hy with ⟨x, hx, rfl⟩
    rw [Finset.mem_range]
    have hxlt := hmemR x hx
    dsimp [g]
    omega
  have hg_inj : Set.InjOn g ↑R := by
    intro x hx y hy hxy
    have hxlt := hmemR x hx
    have hylt := hmemR y hy
    dsimp [g] at hxy
    omega
  have hcardR' : R'.card = R.card := Finset.card_image_of_injOn hg_inj
  have hsumR' : ∑ y ∈ R', (y : ℤ) =
      (R.card : ℤ) * ((m : ℤ) - 1) - ∑ x ∈ R, (x : ℤ) := by
    dsimp [R']
    rw [Finset.sum_image hg_inj]
    have hterm : ∀ x ∈ R, ((g x : ℕ) : ℤ) = ((m : ℤ) - 1) - (x : ℤ) := by
      intro x hx
      have hxlt := hmemR x hx
      have hlic : ((m - 1 - x : ℕ) : ℤ) = ((m - 1 : ℕ) : ℤ) - (x : ℤ) := by
        have hle : x ≤ m - 1 := by omega
        omega
      have hm1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
      dsimp [g]
      omega
    rw [Finset.sum_congr rfl hterm]
    rw [Finset.sum_sub_distrib]
    simp [Finset.sum_const, Finset.card_univ]
    ring
  have hlow := sum_range_lower R' hR'
  rw [hcardR', hsumR'] at hlow
  nlinarith only [hlow]

/-- Sum bounds for any finite family of distinct integers in `[0, m-1]`. -/
lemma sum_distinct_in_range {α : Type*} (s : Finset α) (f : α → ℤ) {m : ℕ}
    (h0 : ∀ a ∈ s, 0 ≤ f a) (hm : ∀ a ∈ s, f a < (m : ℤ))
    (hinj : ∀ a ∈ s, ∀ b ∈ s, f a = f b → a = b) :
    (s.card : ℤ) * ((s.card : ℤ) - 1) ≤ 2 * ∑ a ∈ s, f a ∧
      2 * ∑ a ∈ s, f a ≤ (s.card : ℤ) * (2 * (m : ℤ) - (s.card : ℤ) - 1) := by
  classical
  let g : α → ℕ := fun a => (f a).toNat
  let R := s.image g
  have hg_inj : Set.InjOn g ↑s := by
    intro a ha b hb hab
    apply hinj a ha b hb
    have hfa := h0 a ha
    have hfb := h0 b hb
    dsimp [g] at hab
    omega
  have hRsub : R ⊆ Finset.range m := by
    intro y hy
    rw [Finset.mem_image] at hy
    rcases hy with ⟨a, ha, rfl⟩
    rw [Finset.mem_range]
    have hfa := h0 a ha
    have hfam := hm a ha
    dsimp [g]
    omega
  have hcardR : R.card = s.card := Finset.card_image_of_injOn hg_inj
  have hsumR : ∑ y ∈ R, (y : ℤ) = ∑ a ∈ s, f a := by
    dsimp [R]
    rw [Finset.sum_image hg_inj]
    apply Finset.sum_congr rfl
    intro a ha
    have hfa := h0 a ha
    dsimp [g]
    omega
  have hlow := sum_range_lower R hRsub
  have hup := sum_range_upper R hRsub
  rw [hcardR, hsumR] at hlow hup
  exact ⟨hlow, hup⟩

/-! ## Double counting of multiset sums -/

/-- For a finite set `B` and a size `r`, the total multiplicity of any element
of `B` over all `r`-multisets from `B` is the same. -/
lemma sym_count_const (B : Finset ℕ) (r : ℕ) {x y : ℕ} (hx : x ∈ B) (hy : y ∈ B) :
    (∑ μ ∈ B.sym r, Multiset.count x (μ : Multiset ℕ)) =
      ∑ μ ∈ B.sym r, Multiset.count y (μ : Multiset ℕ) := by
  classical
  by_cases hxy : x = y
  · subst hxy; rfl
  · let e : ℕ ≃ ℕ := Equiv.swap x y
    let s : Finset (Sym ℕ r) := B.sym r
    let F : Sym ℕ r → Sym ℕ r := fun μ => Sym.map e μ
    have hFmem : ∀ μ ∈ s, F μ ∈ s := by
      intro μ hμ
      rw [Finset.mem_sym_iff] at hμ ⊢
      intro a ha
      rw [Sym.mem_map] at ha
      rcases ha with ⟨b, hb, rfl⟩
      have hbB := hμ b hb
      by_cases hbx : b = x
      · subst hbx
        simpa [e] using hy
      · by_cases hby : b = y
        · subst hby
          simpa [e] using hx
        · have hbe : e b = b := Equiv.swap_apply_of_ne_of_ne hbx hby
          show e b ∈ B
          rw [hbe]
          exact hbB
    have hFinj : Function.Injective F := Sym.map_injective e.injective r
    have hFimg : s.image F = s := by
      apply Finset.eq_of_subset_of_card_le
      · intro ν hν
        rw [Finset.mem_image] at hν
        rcases hν with ⟨μ, hμ, rfl⟩
        exact hFmem μ hμ
      · rw [Finset.card_image_of_injective s hFinj]
    calc (∑ μ ∈ B.sym r, Multiset.count x (μ : Multiset ℕ))
        = ∑ μ ∈ s, Multiset.count x (μ : Multiset ℕ) := rfl
      _ = ∑ ν ∈ s.image F, Multiset.count x (ν : Multiset ℕ) := by rw [hFimg]
      _ = ∑ μ ∈ s, Multiset.count x (F μ : Multiset ℕ) := by
            rw [Finset.sum_image]
            intro a ha b hb hab
            exact hFinj hab
      _ = ∑ μ ∈ s, Multiset.count y (μ : Multiset ℕ) := by
            apply Finset.sum_congr rfl
            intro μ hμ
            have hcoe : ((F μ : Sym ℕ r) : Multiset ℕ) =
                Multiset.map e (μ : Multiset ℕ) := rfl
            rw [hcoe]
            have hc := Multiset.count_map_eq_count' e (μ : Multiset ℕ) e.injective y
            have hey : e y = x := Equiv.swap_apply_right x y
            rw [hey] at hc
            exact hc
      _ = ∑ μ ∈ B.sym r, Multiset.count y (μ : Multiset ℕ) := rfl

/-- Double counting of multiset sums:
`|B| * ∑_{μ ∈ B.sym r} s(μ) = r * |B.sym r| * ∑_{x ∈ B} x`. -/
lemma sym_sum_double_count (B : Finset ℕ) (r : ℕ) :
    (B.card : ℤ) * (∑ μ ∈ (B.sym r), (symSum μ : ℤ)) =
      (r : ℤ) * (((B.sym r).card : ℤ)) * (∑ x ∈ B, (x : ℤ)) := by
  classical
  by_cases hB : B.Nonempty
  · let s : Finset (Sym ℕ r) := B.sym r
    let N : ℕ → ℕ := fun x => ∑ μ ∈ s, Multiset.count x (μ : Multiset ℕ)
    have hNcast : ∀ x : ℕ, (N x : ℤ) =
        ∑ μ ∈ s, (Multiset.count x (μ : Multiset ℕ) : ℤ) := by
      intro x
      dsimp [N]
      push_cast
      rfl
    have hsub_mem : ∀ μ ∈ s, ∀ x ∈ (μ : Multiset ℕ).toFinset, x ∈ B := by
      intro μ hμ x hx
      rw [Multiset.mem_toFinset] at hx
      exact (Finset.mem_sym_iff.mp hμ) x hx
    -- Step 1: the weighted column sums give the total sum of multiset sums
    have hsym : ∑ μ ∈ s, (symSum μ : ℤ) = ∑ x ∈ B, ((N x : ℕ) : ℤ) * (x : ℤ) := by
      calc ∑ μ ∈ s, (symSum μ : ℤ)
          = ∑ μ ∈ s, ∑ x ∈ B, (Multiset.count x (μ : Multiset ℕ) : ℤ) * (x : ℤ) := by
              apply Finset.sum_congr rfl
              intro μ hμ
              have hsum_eq := Finset.sum_multiset_count_of_subset
                (μ : Multiset ℕ) B (hsub_mem μ hμ)
              have hcast := congrArg (fun n : ℕ => (n : ℤ)) hsum_eq
              simpa [symSum, smul_eq_mul, Sym.val_eq_coe] using hcast
        _ = ∑ x ∈ B, (∑ μ ∈ s, (Multiset.count x (μ : Multiset ℕ) : ℤ)) * (x : ℤ) := by
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro x hx
              rw [Finset.sum_mul]
        _ = ∑ x ∈ B, ((N x : ℕ) : ℤ) * (x : ℤ) := by
              apply Finset.sum_congr rfl
              intro x hx
              rw [hNcast x]
    -- Step 2: each element of `B` has the same total multiplicity
    rcases hB with ⟨x0, hx0⟩
    have hNconst : ∀ x ∈ B, (N x : ℤ) = (N x0 : ℤ) := by
      intro x hx
      have h := sym_count_const B r hx hx0
      dsimp [N, s]
      exact_mod_cast h
    -- Step 3: total multiplicity is `r * |B.sym r|`
    have hsum_full : ∑ x ∈ B, (N x : ℤ) = (r : ℤ) * ((s.card : ℤ)) := by
      calc ∑ x ∈ B, (N x : ℤ)
          = ∑ x ∈ B, ∑ μ ∈ s, (Multiset.count x (μ : Multiset ℕ) : ℤ) := by
              apply Finset.sum_congr rfl
              intro x hx
              rw [hNcast x]
        _ = ∑ μ ∈ s, ∑ x ∈ B, (Multiset.count x (μ : Multiset ℕ) : ℤ) := by
              rw [Finset.sum_comm]
        _ = ∑ μ ∈ s, (r : ℤ) := by
              apply Finset.sum_congr rfl
              intro μ hμ
              have hsub : (μ : Multiset ℕ).toFinset ⊆ B := hsub_mem μ hμ
              have hcard' := Multiset.toFinset_sum_count_eq (μ : Multiset ℕ)
              have hsum_ext : ∑ x ∈ B, Multiset.count x (μ : Multiset ℕ) =
                  ∑ x ∈ (μ : Multiset ℕ).toFinset, Multiset.count x (μ : Multiset ℕ) := by
                exact (Finset.sum_subset hsub (by
                  intro x hxB hxnot
                  rw [Multiset.count_eq_zero]
                  intro hmem
                  exact hxnot (Multiset.mem_toFinset.mpr hmem))).symm
              have hNμ : ∑ x ∈ B, Multiset.count x (μ : Multiset ℕ) = r := by
                rw [hsum_ext, hcard']
                exact Sym.card_coe
              have := congrArg (fun n : ℕ => (n : ℤ)) hNμ
              simpa using this
        _ = (r : ℤ) * (s.card : ℤ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              ring
    -- Step 4: combine
    have hbN : (B.card : ℤ) * (N x0 : ℤ) = (r : ℤ) * (s.card : ℤ) := by
      have h := hsum_full
      have hsum_const : ∑ x ∈ B, (N x : ℤ) = (B.card : ℤ) * (N x0 : ℤ) := by
        rw [Finset.sum_congr rfl (fun x hx => hNconst x hx)]
        simp [Finset.sum_const, nsmul_eq_mul]
      linarith
    rw [hsym]
    calc (B.card : ℤ) * (∑ x ∈ B, ((N x : ℕ) : ℤ) * (x : ℤ))
        = ∑ x ∈ B, ((B.card : ℤ) * (N x : ℤ)) * (x : ℤ) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro x hx
            ring
      _ = ∑ x ∈ B, ((r : ℤ) * (s.card : ℤ)) * (x : ℤ) := by
            apply Finset.sum_congr rfl
            intro x hx
            rw [hNconst x hx, hbN]
      _ = (r : ℤ) * (s.card : ℤ) * (∑ x ∈ B, (x : ℤ)) := by
            rw [Finset.mul_sum]
  · have hBempty : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB
    subst hBempty
    simp

end

end NumericalSemigroup.Paper6Constraints
