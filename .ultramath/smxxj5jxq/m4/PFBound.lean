import NumericalSemigroup.Basic

/-!
# The pseudo-Frobenius bound `|PF(S) ∩ [1, m-1]| ≤ e - 2`

This file formalizes Theorem 6.2 of `results/counterexample-construction-3.md`:
for every numerical semigroup `S` with `q = ⌈c/m⌉ ≥ 2`,
`|PF(S) ∩ [1, m-1]| ≤ e(S) - 2`.

The proof is elementary:
1. `x ↦ x + m` injects `B = PF(S) ∩ [1, m-1]` into `P \ {m}`.
2. If `|B| = e - 1`, then `P = {m} ∪ {m + b : b ∈ B}`, and `B ∪ {0}` is
   closed under addition modulo `m` (strong induction on the sum).
3. A finite nonempty subset of `[0, m-1]` closed under addition modulo `m`
   and containing `0` is the subgroup `{0, d, 2d, ..., m - d}` of `ℤ/mℤ`
   for a divisor `d` of `m`.
4. Hence all primitives are multiples of `d`, forcing `d = 1`; then
   `P = {m, m+1, ..., 2m-1}`, so `c = m` and `q = 1`, contradiction.
-/

namespace NumericalSemigroup

namespace NS

variable {S : NS}

/-- A pseudo-Frobenius element: a gap `x` such that `x + s ∈ S` for every
nonzero `s ∈ S`. -/
def IsPseudoFrobenius (S : NS) (x : ℕ) : Prop :=
  x ∉ S ∧ ∀ s ∈ S, 0 < s → x + s ∈ S

/-- Pseudo-Frobenius elements in `[1, m-1]`. -/
noncomputable def Bpf (S : NS) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 (S.mult - 1)).filter (fun x => S.IsPseudoFrobenius x)

lemma mem_Bpf {x : ℕ} :
    x ∈ S.Bpf ↔ 1 ≤ x ∧ x < S.mult ∧ S.IsPseudoFrobenius x := by
  classical
  unfold Bpf
  rw [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · intro h
    exact ⟨h.1.1, by omega, h.2⟩
  · intro h
    exact ⟨⟨h.1, by omega⟩, h.2.2⟩

lemma Bpf_pos {x : ℕ} (hx : x ∈ S.Bpf) : 0 < x := by
  have := (S.mem_Bpf).1 hx
  omega

lemma Bpf_lt_mult {x : ℕ} (hx : x ∈ S.Bpf) : x < S.mult :=
  ((S.mem_Bpf).1 hx).2.1

lemma Bpf_not_mem {x : ℕ} (hx : x ∈ S.Bpf) : x ∉ S :=
  ((S.mem_Bpf).1 hx).2.2.1

lemma Bpf_add_mem {x : ℕ} (hx : x ∈ S.Bpf) {s : ℕ} (hs : s ∈ S) (hs0 : 0 < s) :
    x + s ∈ S :=
  ((S.mem_Bpf).1 hx).2.2.2 s hs hs0

/-- The multiplicity itself is always primitive. -/
lemma mult_mem_primitives (S : NS) : S.mult ∈ S.primitives := by
  rw [S.mem_primitives]
  refine ⟨S.mult_mem, S.mult_pos, ?_⟩
  intro y z hy hz hypos hzpos hxy
  have h1 := S.mult_le hy hypos
  have h2 := S.mult_le hz hzpos
  omega

/-- The multiplicity is at least `2` (the semigroup is proper). -/
lemma mult_ge_two (S : NS) : 2 ≤ S.mult := by
  by_contra h
  have hm1 : S.mult = 1 := by have := S.mult_pos; omega
  rcases S.exists_gap with ⟨n, hn⟩
  apply hn
  have : n = n * S.mult := by rw [hm1, Nat.mul_one]
  rw [this]
  exact S.mul_mult_mem n

/-- For `x ∈ B`, the element `x + m` is primitive. -/
lemma add_mult_mem_primitives {x : ℕ} (hx : x ∈ S.Bpf) :
    x + S.mult ∈ S.primitives := by
  have hx1 := S.Bpf_pos hx
  have hx2 := S.Bpf_lt_mult hx
  have hmem : x + S.mult ∈ S := S.Bpf_add_mem hx S.mult_mem S.mult_pos
  rw [S.mem_primitives]
  refine ⟨hmem, by omega, ?_⟩
  intro y z hy hz hypos hzpos hxy
  have h1 := S.mult_le hy hypos
  have h2 := S.mult_le hz hzpos
  omega

/-- The injection `B ↪ P \ {m}`, `x ↦ x + m`. -/
lemma card_Bpf_le (S : NS) : S.Bpf.card ≤ S.embeddingDim - 1 := by
  have hsub : S.Bpf.image (fun x => x + S.mult) ⊆ S.primitives.erase S.mult := by
    intro y hy
    rw [Finset.mem_image] at hy
    rcases hy with ⟨x, hx, rfl⟩
    rw [Finset.mem_erase]
    refine ⟨?_, S.add_mult_mem_primitives hx⟩
    intro heq
    have hx1 := S.Bpf_pos hx
    omega
  have hcard : (S.Bpf.image (fun x => x + S.mult)).card = S.Bpf.card := by
    apply Finset.card_image_of_injOn
    intro a _ b _ hab
    change a + S.mult = b + S.mult at hab
    omega
  have herase : (S.primitives.erase S.mult).card = S.embeddingDim - 1 := by
    rw [Finset.card_erase_of_mem (S.mult_mem_primitives)]
    rfl
  calc S.Bpf.card = (S.Bpf.image (fun x => x + S.mult)).card := hcard.symm
    _ ≤ (S.primitives.erase S.mult).card := Finset.card_le_card hsub
    _ = S.embeddingDim - 1 := herase

/-- If `|B| = e - 1`, every primitive different from `m` is `m + b` with
`b ∈ B`. -/
lemma primitives_eq_of_card_Bpf_eq (hcard : S.Bpf.card = S.embeddingDim - 1) :
    ∀ p ∈ S.primitives, p ≠ S.mult → ∃ b ∈ S.Bpf, p = b + S.mult := by
  have hsub : S.Bpf.image (fun x => x + S.mult) ⊆ S.primitives.erase S.mult := by
    intro y hy
    rw [Finset.mem_image] at hy
    rcases hy with ⟨x, hx, rfl⟩
    rw [Finset.mem_erase]
    refine ⟨?_, S.add_mult_mem_primitives hx⟩
    intro heq
    have hx1 := S.Bpf_pos hx
    omega
  have hcard_img : (S.Bpf.image (fun x => x + S.mult)).card = S.Bpf.card := by
    apply Finset.card_image_of_injOn
    intro a _ b _ hab
    change a + S.mult = b + S.mult at hab
    omega
  have herase : (S.primitives.erase S.mult).card = S.embeddingDim - 1 := by
    rw [Finset.card_erase_of_mem (S.mult_mem_primitives)]
    rfl
  have heq : S.Bpf.image (fun x => x + S.mult) = S.primitives.erase S.mult := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [hcard_img, herase, hcard]
  intro p hp hpm
  have hp' : p ∈ S.primitives.erase S.mult := Finset.mem_erase.mpr ⟨hpm, hp⟩
  rw [← heq, Finset.mem_image] at hp'
  rcases hp' with ⟨b, hb, rfl⟩
  exact ⟨b, hb, rfl⟩

/-! ## Finite subsemigroups of `ℤ/mℤ` -/

/-- If `0 < x < 2m` and `m ∣ x`, then `x = m`. -/
lemma eq_of_mod_eq_zero_of_lt_two_mul {m x : ℕ} (hm : 0 < m) (hxpos : 0 < x)
    (hxlt : x < 2 * m) (hmod : x % m = 0) : x = m := by
  have hmx : m ≤ x := by
    by_contra h
    have hx' : x < m := by omega
    rw [Nat.mod_eq_of_lt hx'] at hmod
    omega
  have hqpos : 0 < x / m := Nat.div_pos hmx hm
  have hqlt : x / m < 2 := (Nat.div_lt_iff_lt_mul hm).2 hxlt
  have hq : x / m = 1 := by omega
  have hdm := Nat.div_add_mod x m
  rw [hmod, Nat.add_zero, hq] at hdm
  omega

/-- `(m - 1) h mod m = m - h` for `0 < h < m`. -/
lemma mul_pred_mod_eq_sub {m h : ℕ} (hm : 0 < m) (hhpos : 0 < h) (hhlt : h < m) :
    ((m - 1) * h) % m = m - h := by
  let t := ((m - 1) * h) % m
  have htlt : t < m := Nat.mod_lt _ hm
  have hstep : (m - 1) * h + h = m * h := by
    have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel (by omega : 1 ≤ m)
    calc (m - 1) * h + h = (m - 1) * h + 1 * h := by rw [Nat.one_mul]
      _ = (m - 1 + 1) * h := by rw [Nat.add_mul]
      _ = m * h := by rw [hm1]
  have hmodsum : (t + h) % m = 0 := by
    have h1 : (t + h) % m = (t + h % m) % m := by
      rw [Nat.mod_eq_of_lt hhlt]
    rw [h1]
    change ((((m - 1) * h) % m) + h % m) % m = 0
    rw [← Nat.add_mod]
    rw [hstep]
    exact Nat.mul_mod_right m h
  have hsum_eq : t + h = m :=
    eq_of_mod_eq_zero_of_lt_two_mul hm (by omega) (by omega) hmodsum
  omega

/-- Classification of finite nonempty subsets of `[0, m-1]` closed under
addition modulo `m`: they are the subgroups `{0, d, 2d, ..., m-d}` with
`d ∣ m`. -/
lemma finset_mod_closure_classification {m : ℕ} (hm : 0 < m) (H : Finset ℕ)
    (hsub : ∀ x ∈ H, x < m) (h0 : 0 ∈ H)
    (hcl : ∀ a ∈ H, ∀ b ∈ H, (a + b) % m ∈ H) :
    ∃ d : ℕ, 0 < d ∧ d ∣ m ∧
      H = (Finset.range (m / d)).image (fun k => k * d) := by
  by_cases htriv : ∀ x ∈ H, x = 0
  · refine ⟨m, hm, dvd_refl m, ?_⟩
    ext x
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · intro hx
      refine ⟨0, ?_, ?_⟩
      · have : m / m = 1 := Nat.div_self hm
        omega
      · rw [htriv x hx, Nat.zero_mul]
    · intro hx
      rcases hx with ⟨k, hk, rfl⟩
      have : m / m = 1 := Nat.div_self hm
      have hk0 : k = 0 := by omega
      subst hk0
      simpa using h0
  · push Not at htriv
    rcases htriv with ⟨x0, hx0H, hx0ne⟩
    have hx0pos : 0 < x0 := Nat.pos_of_ne_zero hx0ne
    let P : Finset ℕ := H.filter (fun x => 0 < x)
    have hPne : P.Nonempty := ⟨x0, Finset.mem_filter.mpr ⟨hx0H, hx0pos⟩⟩
    let d := P.min' hPne
    have hdP : d ∈ P := Finset.min'_mem P hPne
    have hdH : d ∈ H := (Finset.mem_filter.mp hdP).1
    have hdpos : 0 < d := (Finset.mem_filter.mp hdP).2
    have hdlt : d < m := hsub d hdH
    have hdmin : ∀ x ∈ H, 0 < x → d ≤ x := by
      intro x hxH hxpos
      exact Finset.min'_le P x (Finset.mem_filter.mpr ⟨hxH, hxpos⟩)
    -- closure under positive multiples modulo m
    have hmul_mem : ∀ k x, x ∈ H → (k * x) % m ∈ H := by
      intro k
      induction k with
      | zero =>
          intro x hx
          simpa using h0
      | succ k ih =>
          intro x hx
          have h1 : (k * x) % m ∈ H := ih x hx
          have h2 : (((k * x) % m) + x) % m ∈ H := hcl _ h1 x hx
          have heq : ((k + 1) * x) % m = (((k * x) % m) + x) % m := by
            rw [Nat.succ_mul]
            simp [Nat.add_mod, Nat.mod_eq_of_lt (hsub x hx)]
          rwa [heq]
    -- negation modulo m
    have hneg_mem : ∀ x ∈ H, (m - x) % m ∈ H := by
      intro x hx
      by_cases hx0 : x = 0
      · subst hx0
        simpa using h0
      · have hxpos : 0 < x := Nat.pos_of_ne_zero hx0
        have hxlt : x < m := hsub x hx
        have h1 : ((m - 1) * x) % m ∈ H := hmul_mem (m - 1) x hx
        have h2 : ((m - 1) * x) % m = m - x := mul_pred_mod_eq_sub hm hxpos hxlt
        rw [h2] at h1
        have h3 : (m - x) % m = m - x := Nat.mod_eq_of_lt (by omega)
        rwa [h3]
    -- `d` divides `m`
    have hdvd : d ∣ m := by
      have hrlt : m % d < d := Nat.mod_lt _ hdpos
      by_contra hndvd
      have hrne : m % d ≠ 0 := by
        intro h
        exact hndvd (Nat.dvd_of_mod_eq_zero h)
      have hrpos : 0 < m % d := Nat.pos_of_ne_zero hrne
      let q := m / d
      have hdecomp := Nat.div_add_mod m d
      rw [Nat.mul_comm d (m / d)] at hdecomp
      have hqdeq : q * d = m - (m % d) := by
        dsimp [q]
        omega
      have hqdH : (q * d) % m ∈ H := hmul_mem q d hdH
      have hq_eqmod : (q * d) % m = m - (m % d) := by
        rw [hqdeq]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hq_eqmod] at hqdH
      have hneg := hneg_mem _ hqdH
      have hr_eq : m - (m - (m % d)) = m % d := by omega
      rw [hr_eq] at hneg
      have hrltm : m % d < m := by omega
      rw [Nat.mod_eq_of_lt hrltm] at hneg
      exact Nat.not_lt_of_ge (hdmin _ hneg hrpos) hrlt
    -- every element of `H` is a multiple of `d`
    have hdvd_mem : ∀ h ∈ H, d ∣ h := by
      intro h hhH
      have hhlt : h < m := hsub h hhH
      by_contra hndvd
      have hmodne : h % d ≠ 0 := by
        intro h0
        exact hndvd (Nat.dvd_of_mod_eq_zero h0)
      have hrpos : 0 < h % d := Nat.pos_of_ne_zero hmodne
      have hrlt : h % d < d := Nat.mod_lt _ hdpos
      have hpos : 0 < h := by
        by_contra h0
        have hz : h = 0 := by omega
        subst hz
        exact hndvd (dvd_zero d)
      have hd_le_h : d ≤ h := hdmin h hhH hpos
      let q := h / d
      have hdecomp := Nat.div_add_mod h d
      rw [Nat.mul_comm d (h / d)] at hdecomp
      have hqpos : 0 < q := by
        dsimp [q]
        exact Nat.div_pos (by omega) hdpos
      have hqdle : q * d ≤ h := by
        dsimp [q]
        omega
      have hqdpos : 0 < q * d := Nat.mul_pos hqpos hdpos
      have hqdlt : q * d < m := by omega
      have hqdm : (q * d) % m = q * d := Nat.mod_eq_of_lt hqdlt
      have hqdH : (q * d) % m ∈ H := hmul_mem q d hdH
      rw [hqdm] at hqdH
      have hneg := hneg_mem _ hqdH
      have hneg' : m - q * d ∈ H := by
        have hlt : m - q * d < m := by omega
        rwa [Nat.mod_eq_of_lt hlt] at hneg
      have hsumH : (h + (m - q * d)) % m ∈ H := hcl h hhH _ hneg'
      have hsum_eq : (h + (m - q * d)) % m = h % d := by
        have heq : h + (m - q * d) = m + h % d := by
          dsimp [q] at hdecomp hqdle ⊢
          omega
        rw [heq]
        have h2 : (m + h % d) % m = h % d := by
          have haddmod := Nat.add_mul_mod_self_left (h % d) m 1
          simp [Nat.mod_eq_of_lt (by omega : h % d < m)]
        exact h2
      rw [hsum_eq] at hsumH
      exact Nat.not_lt_of_ge (hdmin _ hsumH hrpos) hrlt
    refine ⟨d, hdpos, hdvd, ?_⟩
    ext h
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · intro hhH
      have hdvdh := hdvd_mem h hhH
      have hhlt : h < m := hsub h hhH
      have hdmul : m / d * d = m := Nat.div_mul_cancel hdvd
      have hklt : h / d < m / d := by
        rw [Nat.div_lt_iff_lt_mul hdpos, hdmul]
        exact hhlt
      refine ⟨h / d, hklt, ?_⟩
      exact Nat.div_mul_cancel hdvdh
    · intro hh
      rcases hh with ⟨k, hk, rfl⟩
      have hdmul : m / d * d = m := Nat.div_mul_cancel hdvd
      have hlt : k * d < m := by
        have : k * d < (m / d) * d :=
          Nat.mul_lt_mul_of_pos_right hk hdpos
        omega
      have hmem : (k * d) % m ∈ H := hmul_mem k d hdH
      rwa [Nat.mod_eq_of_lt hlt] at hmem

/-- Any element of `S` strictly between `m` and `2m` is primitive. -/
lemma isPrimitive_of_mem_lt_two_mul {u : ℕ} (huS : u ∈ S)
    (hmlt : S.mult < u) (hu2 : u < 2 * S.mult) : S.IsPrimitive u := by
  refine ⟨huS, by omega, ?_⟩
  intro y z hy hz hypos hzpos hsum
  have h1 := S.mult_le hy hypos
  have h2 := S.mult_le hz hzpos
  omega

/-- Under `|B| = e - 1`, the set `H = {0} ∪ B` is closed under addition
modulo `m`. -/
lemma Bpf_add_mod_mem_insert (hcard : S.Bpf.card = S.embeddingDim - 1)
    {a b : ℕ} (ha : a ∈ S.Bpf) (hb : b ∈ S.Bpf) :
    (a + b) % S.mult ∈ insert 0 S.Bpf := by
  have hchar := S.primitives_eq_of_card_Bpf_eq hcard
  have hmain : ∀ s : ℕ, ∀ a b : ℕ, a ∈ S.Bpf → b ∈ S.Bpf → a + b = s →
      (a + b) % S.mult ∈ insert 0 S.Bpf := by
    intro s
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro a b ha hb hs
      have ha1 := S.Bpf_pos ha
      have ha2 := S.Bpf_lt_mult ha
      have hb1 := S.Bpf_pos hb
      have hb2 := S.Bpf_lt_mult hb
      have hm2 := S.mult_ge_two
      have hs_le : s ≤ 2 * S.mult - 2 := by omega
      have hbS : b + S.mult ∈ S := S.Bpf_add_mem hb S.mult_mem S.mult_pos
      have hxS : s + S.mult ∈ S := by
        have h := S.Bpf_add_mem ha hbS (by omega)
        have heq : a + (b + S.mult) = s + S.mult := by omega
        rwa [heq] at h
      have hxpos : 0 < s + S.mult := by omega
      by_cases hp : S.IsPrimitive (s + S.mult)
      · by_cases hEqm : s + S.mult = S.mult
        · omega
        · rcases hchar (s + S.mult) (S.mem_primitives.mpr hp) hEqm with
            ⟨c, hcB, hceq⟩
          have hsc : s = c := by omega
          have hcs : (a + b) % S.mult = c := by
            rw [hs, hsc]
            exact Nat.mod_eq_of_lt (S.Bpf_lt_mult hcB)
          rw [hcs]
          exact Finset.mem_insert.mpr (Or.inr hcB)
      · have hdec : ∃ y z, y ∈ S ∧ z ∈ S ∧ 0 < y ∧ 0 < z ∧ s + S.mult = y + z := by
          by_contra hcon
          apply hp
          refine ⟨hxS, hxpos, ?_⟩
          intro y z hy hz hypos hzpos hxy
          exact hcon ⟨y, z, hy, hz, hypos, hzpos, hxy⟩
        rcases hdec with ⟨y, z, hyS, hzS, hypos, hzpos, hyz⟩
        have hym := S.mult_le hyS hypos
        have hzm := S.mult_le hzS hzpos
        by_cases hyeq : y = S.mult
        · have hsz : s = z := by omega
          have hzle : S.mult ≤ z := hzm
          by_cases hzm_eq : z = S.mult
          · have hsm : s = S.mult := by omega
            have hres : (a + b) % S.mult = 0 := by
              rw [hs, hsm]
              exact Nat.mod_self S.mult
            rw [hres]
            exact Finset.mem_insert.mpr (Or.inl rfl)
          · have hzprim : S.IsPrimitive z :=
              S.isPrimitive_of_mem_lt_two_mul hzS (by omega) (by omega)
            rcases hchar z (S.mem_primitives.mpr hzprim) hzm_eq with
              ⟨c, hcB, hceq⟩
            have hsc : s = c + S.mult := by omega
            have hcs : (a + b) % S.mult = c := by
              rw [hs, hsc, Nat.add_mod_right]
              exact Nat.mod_eq_of_lt (S.Bpf_lt_mult hcB)
            rw [hcs]
            exact Finset.mem_insert.mpr (Or.inr hcB)
        · by_cases hzeq : z = S.mult
          · have hsy : s = y := by omega
            have hyle : S.mult ≤ y := hym
            by_cases hym_eq : y = S.mult
            · have hsm : s = S.mult := by omega
              have hres : (a + b) % S.mult = 0 := by
                rw [hs, hsm]
                exact Nat.mod_self S.mult
              rw [hres]
              exact Finset.mem_insert.mpr (Or.inl rfl)
            · have hyprim : S.IsPrimitive y :=
                S.isPrimitive_of_mem_lt_two_mul hyS (by omega) (by omega)
              rcases hchar y (S.mem_primitives.mpr hyprim) hym_eq with
                ⟨c, hcB, hceq⟩
              have hsc : s = c + S.mult := by omega
              have hcs : (a + b) % S.mult = c := by
                rw [hs, hsc, Nat.add_mod_right]
                exact Nat.mod_eq_of_lt (S.Bpf_lt_mult hcB)
              rw [hcs]
              exact Finset.mem_insert.mpr (Or.inr hcB)
          · have hyprim : S.IsPrimitive y :=
              S.isPrimitive_of_mem_lt_two_mul hyS (by omega) (by omega)
            have hzprim : S.IsPrimitive z :=
              S.isPrimitive_of_mem_lt_two_mul hzS (by omega) (by omega)
            rcases hchar y (S.mem_primitives.mpr hyprim) hyeq with
              ⟨c1, hc1B, hc1eq⟩
            rcases hchar z (S.mem_primitives.mpr hzprim) hzeq with
              ⟨c2, hc2B, hc2eq⟩
            have hc1pos := S.Bpf_pos hc1B
            have hc2pos := S.Bpf_pos hc2B
            have hc1lt := S.Bpf_lt_mult hc1B
            have hc2lt := S.Bpf_lt_mult hc2B
            have hsc : s = c1 + c2 + S.mult := by omega
            have hcsum_lt_s : c1 + c2 < s := by omega
            have hcsum_lt_m : c1 + c2 < S.mult := by omega
            have ihres := ih (c1 + c2) hcsum_lt_s c1 c2 hc1B hc2B rfl
            have hcmod : (c1 + c2) % S.mult = c1 + c2 := Nat.mod_eq_of_lt hcsum_lt_m
            rw [hcmod] at ihres
            have hcs : (a + b) % S.mult = c1 + c2 := by
              rw [hs, hsc, Nat.add_mod_right]
              exact Nat.mod_eq_of_lt hcsum_lt_m
            rw [hcs]
            exact ihres
  exact hmain (a + b) a b ha hb rfl

/-- **Pseudo-Frobenius bound (Theorem 6.2 of the report).**  For every
numerical semigroup `S` with `q(S) ≥ 2`,
`|PF(S) ∩ [1, m-1]| ≤ e(S) - 2`. -/
theorem Bpf_card_le_sub_two (S : NS) (hq : 2 ≤ S.q) :
    S.Bpf.card ≤ S.embeddingDim - 2 := by
  by_contra hgt
  have hle := S.card_Bpf_le
  have hcard : S.Bpf.card = S.embeddingDim - 1 := by omega
  have he1 : 1 ≤ S.embeddingDim := by
    have : 0 < S.primitives.card :=
      Finset.card_pos.mpr ⟨S.mult, S.mult_mem_primitives⟩
    exact this
  let H : Finset ℕ := insert 0 S.Bpf
  have hHsub : ∀ x ∈ H, x < S.mult := by
    intro x hx
    rw [Finset.mem_insert] at hx
    rcases hx with rfl | hxB
    · exact S.mult_pos
    · exact S.Bpf_lt_mult hxB
  have hH0 : 0 ∈ H := Finset.mem_insert_self 0 S.Bpf
  have hHcl : ∀ a ∈ H, ∀ b ∈ H, (a + b) % S.mult ∈ H := by
    intro a ha b hb
    rw [Finset.mem_insert] at ha hb
    rcases ha with rfl | haB
    · rcases hb with rfl | hbB
      · simpa using hH0
      · have : (0 + b) % S.mult = b := by
          rw [Nat.zero_add, Nat.mod_eq_of_lt (S.Bpf_lt_mult hbB)]
        rw [this]
        exact Finset.mem_insert.mpr (Or.inr hbB)
    · rcases hb with rfl | hbB
      · have : (a + 0) % S.mult = a := by
          rw [Nat.add_zero, Nat.mod_eq_of_lt (S.Bpf_lt_mult haB)]
        rw [this]
        exact Finset.mem_insert.mpr (Or.inr haB)
      · exact S.Bpf_add_mod_mem_insert hcard haB hbB
  rcases finset_mod_closure_classification S.mult_pos H hHsub hH0 hHcl with
    ⟨d, hdpos, hdvd, hHclass⟩
  have h0not : 0 ∉ S.Bpf := by
    intro h0
    have := S.Bpf_pos h0
    omega
  have hHcard : H.card = S.embeddingDim := by
    dsimp [H]
    rw [Finset.card_insert_of_notMem h0not, hcard]
    omega
  have hHcard' : H.card = S.mult / d := by
    rw [hHclass]
    rw [Finset.card_image_of_injOn]
    · simp
    · intro k1 _ k2 _ hk
      exact Nat.eq_of_mul_eq_mul_right hdpos hk
  have heq_div : S.embeddingDim = S.mult / d := by omega
  have hmul : S.mult = S.embeddingDim * d := by
    rw [heq_div]
    exact (Nat.div_mul_cancel hdvd).symm
  -- every element of `B` is a multiple of `d`
  have hBdvd : ∀ b ∈ S.Bpf, d ∣ b := by
    intro b hb
    have hbH : b ∈ H := Finset.mem_insert.mpr (Or.inr hb)
    rw [hHclass, Finset.mem_image] at hbH
    rcases hbH with ⟨k, _, rfl⟩
    exact dvd_mul_left d k
  -- every primitive is a multiple of `d`
  have hPdvd : ∀ p ∈ S.primitives, d ∣ p := by
    intro p hp
    by_cases hpm : p = S.mult
    · rw [hpm]
      exact hdvd
    · rcases S.primitives_eq_of_card_Bpf_eq hcard p hp hpm with ⟨b, hbB, hpb⟩
      rw [hpb]
      exact dvd_add (hBdvd b hbB) hdvd
  -- every element of `S` is a multiple of `d`
  have hSdvd : ∀ x ∈ S, d ∣ x := by
    intro x hx
    induction x using Nat.strong_induction_on with
    | h x ih =>
      by_cases hx0 : x = 0
      · subst hx0
        exact dvd_zero d
      · have hxpos : 0 < x := Nat.pos_of_ne_zero hx0
        by_cases hp : S.IsPrimitive x
        · exact hPdvd x (S.mem_primitives.mpr hp)
        · have hdec : ∃ y z, y ∈ S ∧ z ∈ S ∧ 0 < y ∧ 0 < z ∧ x = y + z := by
            by_contra hcon
            apply hp
            refine ⟨hx, hxpos, ?_⟩
            intro y z hy hz hypos hzpos hxy
            exact hcon ⟨y, z, hy, hz, hypos, hzpos, hxy⟩
          rcases hdec with ⟨y, z, hyS, hzS, hypos, hzpos, hxy⟩
          have hyx : y < x := by omega
          have hzx : z < x := by omega
          have hdy := ih y hyx hyS
          have hdz := ih z hzx hzS
          rw [hxy]
          exact dvd_add hdy hdz
  -- `d = 1`
  have hd1 : d = 1 := by
    have hdc : d ∣ S.conductor := hSdvd _ S.conductor_mem
    have hdc1 : d ∣ S.conductor + 1 :=
      hSdvd _ (S.mem_of_conductor_le (by omega))
    have hdvd1 : d ∣ 1 := by
      have := Nat.dvd_sub hdc1 hdc
      simpa using this
    exact Nat.dvd_one.mp hdvd1
  -- hence `e = m` and `B = {1, ..., m-1}`
  have hem : S.embeddingDim = S.mult := by
    have := hmul
    rw [hd1, Nat.mul_one] at this
    exact this.symm
  have hBeq : S.Bpf = Finset.Icc 1 (S.mult - 1) := by
    have hsubB : S.Bpf ⊆ Finset.Icc 1 (S.mult - 1) := by
      intro x hx
      rw [Finset.mem_Icc]
      have hx' := (S.mem_Bpf).1 hx
      omega
    have hcardIcc : (Finset.Icc 1 (S.mult - 1)).card = S.mult - 1 := by
      rw [Nat.card_Icc]
      omega
    apply Finset.eq_of_subset_of_card_le hsubB
    rw [hcardIcc, hcard, hem]
  -- all `n ≥ m` belong to `S`
  have hge_m : ∀ n, S.mult ≤ n → n ∈ S := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases hn2 : n < 2 * S.mult
      · by_cases hnm : n = S.mult
        · rw [hnm]
          exact S.mult_mem
        · have hb1 : 1 ≤ n - S.mult := by omega
          have hb2 : n - S.mult ≤ S.mult - 1 := by omega
          have hb : n - S.mult ∈ S.Bpf := by
            rw [hBeq]
            exact Finset.mem_Icc.mpr ⟨hb1, hb2⟩
          have hp := S.add_mult_mem_primitives hb
          have hmem : n - S.mult + S.mult ∈ S := (S.mem_primitives.mp hp).1
          have heq : n - S.mult + S.mult = n := by omega
          rwa [heq] at hmem
      · have hnm_ge : S.mult ≤ n - S.mult := by omega
        have hnm_lt : n - S.mult < n := by omega
        have h1 := ih (n - S.mult) hnm_lt hnm_ge
        have h2 := S.add_mem h1 S.mult_mem
        have heq : (n - S.mult) + S.mult = n := by omega
        rwa [heq] at h2
  have hc_le_m : S.conductor ≤ S.mult := by
    by_contra h
    have hfrob_ge : S.mult ≤ S.frob := by
      have hc : S.conductor = S.frob + 1 := rfl
      omega
    exact S.frob_not_mem (hge_m S.frob hfrob_ge)
  have hc_gt_m : S.mult < S.conductor := by
    have hqm : 2 * S.mult ≤ S.q * S.mult := Nat.mul_le_mul_right S.mult hq
    have hr := S.rho_lt_mult
    rw [S.conductor_eq_q_mul_sub_rho]
    omega
  omega

end NS

end NumericalSemigroup
