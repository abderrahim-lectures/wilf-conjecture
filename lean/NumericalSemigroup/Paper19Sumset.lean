import NumericalSemigroup.Paper19Basic

/-!
# Sumset identities for `L = S ∩ [0,c)` (results/graph-type-2 §5, m8 report)

Exact Lean 4 formalization over the project `NS` library of:
* Theorem 1: `(L+L)∩[0,c)=L`, `(L+L)∩[c,c+m)=D`, `P_q = I_q \ (L+L)`,
  `|D∩I_q| = d_q = m-p_q`, and the `2A` variants for `A=L\{0}`;
* Theorem 3: `|(L+L)∩[c+m,2c)| ≥ q-2`;
* Theorem 4: `|L+L| ≤ ℓ+c-p_q` and the `κ`-sharpened bound;
* Theorem 2: Cauchy–Davenport lower bound `|L+L| ≥ 2ℓ-1` and its
  equality case `τ=0` (AP rigidity proved below).
-/

open scoped BigOperators

namespace NumericalSemigroup
namespace NS

/-- Pointwise sumset of two finsets of naturals. -/
def sumset (A B : Finset ℕ) : Finset ℕ :=
  A.biUnion (fun a => B.image (fun b => a + b))

lemma mem_sumset {A B : Finset ℕ} {x : ℕ} :
    x ∈ sumset A B ↔ ∃ a ∈ A, ∃ b ∈ B, a + b = x := by
  simp [sumset, Finset.mem_biUnion, Finset.mem_image, eq_comm]

lemma sumset_mono {A A' B B' : Finset ℕ} (hA : A ⊆ A') (hB : B ⊆ B') :
    sumset A B ⊆ sumset A' B' := by
  intro x hx
  rw [mem_sumset] at hx ⊢
  obtain ⟨a, ha, b, hb, rfl⟩ := hx
  exact ⟨a, hA ha, b, hB hb, rfl⟩

lemma sumset_comm (A B : Finset ℕ) : sumset A B = sumset B A := by
  ext x
  simp only [mem_sumset]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨b, hb, a, ha, Nat.add_comm b a⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨b, hb, a, ha, Nat.add_comm b a⟩

variable {S : NS}

/-- `A` is `L` with `0` removed, i.e. the positive elements below the conductor. -/
noncomputable def Apos (S : NS) : Finset ℕ := S.L.erase 0

lemma mem_Apos {x : ℕ} : x ∈ S.Apos ↔ x ∈ S ∧ x < S.conductor ∧ x ≠ 0 := by
  unfold Apos
  rw [Finset.mem_erase, mem_L]
  tauto

lemma zero_mem_L' : (0 : ℕ) ∈ S.L := zero_mem_L

/-- A positive decomposable element of `S` below `c+m` is a sum of two elements of `L`. -/
lemma mem_add_L_of_decomp {x : ℕ} (hxS : x ∈ S) (hx0 : 0 < x)
    (hxlt : x < S.conductor + S.mult) (hnon : ¬ S.IsPrimitive x) :
    ∃ a ∈ S.L, ∃ b ∈ S.L, a + b = x := by
  unfold IsPrimitive at hnon
  have hnot : ¬ (x ∈ S ∧ 0 < x ∧ ∀ y z : ℕ, y ∈ S → z ∈ S → 0 < y → 0 < z → x ≠ y + z) := hnon
  have hdecomp : ∃ y z : ℕ, y ∈ S ∧ z ∈ S ∧ 0 < y ∧ 0 < z ∧ x = y + z := by
    by_contra h
    apply hnot
    refine ⟨hxS, hx0, ?_⟩
    intro y z hy hz hy0 hz0 heq
    exact h ⟨y, z, hy, hz, hy0, hz0, heq⟩
  obtain ⟨y, z, hyS, hzS, hy0, hz0, hsum⟩ := hdecomp
  refine ⟨y, ?_, z, ?_, hsum.symm⟩
  · rw [mem_L]
    have hy_le : y ≤ x := by omega
    have hzge : S.mult ≤ z := S.mult_le hzS hz0
    exact ⟨hyS, by omega⟩
  · rw [mem_L]
    have hz_le : z ≤ x := by omega
    have hyge : S.mult ≤ y := S.mult_le hyS hy0
    exact ⟨hzS, by omega⟩

/-! ## Theorem 1: exact identities -/

theorem sumset_L_inter_lt_conductor :
    (sumset S.L S.L).filter (fun x => x < S.conductor) = S.L := by
  ext x
  simp only [Finset.mem_filter, mem_sumset, mem_L]
  constructor
  · rintro ⟨⟨a, ha, b, hb, rfl⟩, hlt⟩
    exact ⟨S.add_mem ha.1 hb.1, hlt⟩
  · intro hx
    refine ⟨⟨x, hx, 0, ⟨S.zero_mem, S.conductor_pos⟩, by simp⟩, hx.2⟩

/-- `(L+L) ∩ [c,c+m) = D_q` (decomposable elements in the top level). -/
theorem sumset_L_inter_level_q :
    (sumset S.L S.L).filter (fun x => S.conductor ≤ x ∧ x < S.conductor + S.mult)
      = S.Dq := by
  ext x
  simp only [Finset.mem_filter, mem_sumset, mem_Dq, mem_primitives]
  constructor
  · rintro ⟨⟨a, ha, b, hb, rfl⟩, hlo, hhi⟩
    have haS : a ∈ S := (mem_L.1 ha).1
    have hbS : b ∈ S := (mem_L.1 hb).1
    have ha_lt : a < S.conductor := (mem_L.1 ha).2
    have hb_lt : b < S.conductor := (mem_L.1 hb).2
    have hxS : a + b ∈ S := S.add_mem haS hbS
    have hlev : S.inLevel S.q (a + b) := (S.inLevel_q_iff).2 ⟨hlo, hhi⟩
    have hnon : ¬ S.IsPrimitive (a + b) := by
      rintro ⟨_, _, h⟩
      have ha0 : 0 < a := by
        by_contra h0
        have : a = 0 := by omega
        subst this
        omega
      have hb0 : 0 < b := by
        by_contra h0
        have : b = 0 := by omega
        subst this
        omega
      exact h a b haS hbS ha0 hb0 rfl
    exact ⟨hxS, hlev, hnon⟩
  · rintro ⟨hxS, hlev, hnon⟩
    have hxlt : x < S.conductor + S.mult := ((S.inLevel_q_iff).1 hlev).2
    have hlo : S.conductor ≤ x := ((S.inLevel_q_iff).1 hlev).1
    have hx0 : 0 < x := by
      have := S.conductor_pos
      omega
    obtain ⟨a, ha, b, hb, rfl⟩ := S.mem_add_L_of_decomp hxS hx0 hxlt hnon
    exact ⟨⟨a, ha, b, hb, rfl⟩, hlo, hxlt⟩

/-- Theorem 1 (1.1): `P_q = I_q \ (L+L)` in `Finset` form. -/
theorem Plevel_q_eq_levelFinset_sdiff_sumset (hq2 : 2 ≤ S.q) :
    S.Plevel S.q = S.levelFinset S.q \ sumset S.L S.L := by
  ext x
  simp only [Finset.mem_sdiff, mem_Plevel, mem_levelFinset, mem_sumset, mem_primitives]
  constructor
  · rintro ⟨hxS, hlev, hprim⟩
    refine ⟨⟨hxS, hlev⟩, ?_⟩
    rintro ⟨a, ha, b, hb, rfl⟩
    have haS := (mem_L.1 ha).1
    have hbS := (mem_L.1 hb).1
    rcases hprim with ⟨_, hpos, hdecomp⟩
    have hxlo : S.conductor ≤ a + b := ((S.inLevel_q_iff).1 hlev).1
    have ha_lt : a < S.conductor := (mem_L.1 ha).2
    have hb_lt : b < S.conductor := (mem_L.1 hb).2
    have ha0 : 0 < a := by
      by_contra h0
      have : a = 0 := by omega
      subst this
      omega
    have hb0 : 0 < b := by
      by_contra h0
      have : b = 0 := by omega
      subst this
      omega
    exact hdecomp a b haS hbS ha0 hb0 rfl
  · rintro ⟨⟨hxS, hlev⟩, hnotsum⟩
    refine ⟨hxS, hlev, ?_⟩
    by_contra hprim
    have hxlt : x < S.conductor + S.mult := ((S.inLevel_q_iff).1 hlev).2
    have hx0 : 0 < x := by
      have hlo := ((S.inLevel_q_iff).1 hlev).1
      have := S.conductor_pos
      omega
    obtain ⟨a, ha, b, hb, rfl⟩ := S.mem_add_L_of_decomp hxS hx0 hxlt hprim
    exact hnotsum ⟨a, ha, b, hb, rfl⟩

/-- Theorem 1: `|D∩I_q| = d_q = m - p_q`. -/
theorem card_Dq_eq_mult_sub_p (hq2 : 2 ≤ S.q) :
    S.Dq.card = S.mult - S.p S.q := by
  have h : S.dq = S.mult - S.p S.q := by
    have h0 := S.p_q_add_dq
    omega
  exact h

/-! ### The `2A` identities -/

/-- `2A ∩ [0,c) = L \ ({0} ∪ (P ∩ L))`. -/
theorem sumset_A_inter_lt_conductor :
    (sumset S.Apos S.Apos).filter (fun x => x < S.conductor) =
      S.L \ (insert 0 S.Pleft) := by
  ext x
  simp only [Finset.mem_filter, mem_sumset, mem_Apos, Finset.mem_sdiff,
    Finset.mem_insert, mem_Pleft, mem_primitives, mem_L]
  constructor
  · rintro ⟨⟨a, ⟨haS, hac, ha0⟩, b, ⟨hbS, hbc, hb0⟩, rfl⟩, hlt⟩
    refine ⟨⟨S.add_mem haS hbS, hlt⟩, ?_⟩
    rintro (hx0 | ⟨hxprim, _⟩)
    · omega
    · have hpos : 0 < a := by omega
      have hpos' : 0 < b := by omega
      exact hxprim.2.2 a b haS hbS hpos hpos' rfl
  · rintro ⟨⟨hxS, hxc⟩, hnot⟩
    have hx0 : x ≠ 0 := by
      intro h0
      apply hnot
      left
      exact h0
    have hnon : ¬ S.IsPrimitive x := by
      intro hp
      apply hnot
      right
      exact ⟨hp, hxc⟩
    have hpos : 0 < x := by
      by_contra h
      have : x = 0 := by omega
      exact hx0 this
    unfold IsPrimitive at hnon
    have hdecomp : ∃ y z : ℕ, y ∈ S ∧ z ∈ S ∧ 0 < y ∧ 0 < z ∧ x = y + z := by
      by_contra h
      apply hnon
      refine ⟨hxS, hpos, ?_⟩
      intro y z hy hz hy0 hz0 heq
      exact h ⟨y, z, hy, hz, hy0, hz0, heq⟩
    obtain ⟨a, b, haS, hbS, ha0, hb0, rfl⟩ := hdecomp
    have hac : a < S.conductor := by
      have hbge := S.mult_le hbS hb0
      omega
    have hbc : b < S.conductor := by
      have hage := S.mult_le haS ha0
      omega
    exact ⟨⟨a, ⟨haS, hac, by omega⟩, b, ⟨hbS, hbc, by omega⟩, rfl⟩, hxc⟩

/-- `2A ∩ [c,c+m) = D_q`. -/
theorem sumset_A_inter_level_q :
    (sumset S.Apos S.Apos).filter (fun x => S.conductor ≤ x ∧ x < S.conductor + S.mult)
      = S.Dq := by
  ext x
  simp only [Finset.mem_filter, mem_sumset, mem_Apos, mem_Dq, mem_primitives, mem_L]
  constructor
  · rintro ⟨⟨a, ⟨haS, hac, ha0⟩, b, ⟨hbS, hbc, hb0⟩, rfl⟩, hlo, hhi⟩
    have hxS : a + b ∈ S := S.add_mem haS hbS
    have hlev : S.inLevel S.q (a + b) := (S.inLevel_q_iff).2 ⟨hlo, hhi⟩
    have hnon : ¬ S.IsPrimitive (a + b) := by
      rintro ⟨_, _, h⟩
      exact h a b haS hbS (by omega) (by omega) rfl
    exact ⟨hxS, hlev, hnon⟩
  · rintro ⟨hxS, hlev, hnon⟩
    have hxlt : x < S.conductor + S.mult := ((S.inLevel_q_iff).1 hlev).2
    have hlo : S.conductor ≤ x := ((S.inLevel_q_iff).1 hlev).1
    have hx0 : 0 < x := by
      have := S.conductor_pos
      omega
    obtain ⟨a, ha, b, hb, rfl⟩ := S.mem_add_L_of_decomp hxS hx0 hxlt hnon
    rw [mem_L] at ha hb
    have ha0 : a ≠ 0 := by
      intro h0
      subst h0
      have hb_lt : b < S.conductor := hb.2
      omega
    have hb0 : b ≠ 0 := by
      intro h0
      subst h0
      have ha_lt : a < S.conductor := ha.2
      omega
    exact ⟨⟨a, ⟨ha.1, ha.2, ha0⟩, b, ⟨hb.1, hb.2, hb0⟩, rfl⟩, hlo, hxlt⟩

/-- Theorem 1: `|2A ∩ [0,c)| = ℓ - 1 - n`. -/
theorem card_sumset_A_inter_lt_conductor :
    ((sumset S.Apos S.Apos).filter (fun x => x < S.conductor)).card
      = S.L.card - 1 - S.Pleft.card := by
  rw [sumset_A_inter_lt_conductor]
  have hsub : insert (0 : ℕ) S.Pleft ⊆ S.L := by
    intro x hx
    rw [Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · exact S.zero_mem_L'
    · have hx' := (S.mem_Pleft).1 hx
      rw [mem_L]
      have hxprim : S.IsPrimitive x := (S.mem_primitives).1 hx'.1
      exact ⟨hxprim.1, hx'.2⟩
  have h0not : (0 : ℕ) ∉ S.Pleft := by
    intro h
    have h' := (S.mem_Pleft).1 h
    have hp : S.IsPrimitive 0 := (S.mem_primitives).1 h'.1
    have hpos := hp.2.1
    omega
  rw [Finset.card_sdiff_of_subset hsub]
  rw [Finset.card_insert_of_notMem h0not]
  omega

/-- For `x ∈ L`, either `x` is a primitive below `c`, or `x` is a sum of two positive elements of `L`. -/
lemma mem_Pleft_or_mem_sumset_Apos {x : ℕ} (hx : x ∈ S.L) (hx0 : x ≠ 0) :
    x ∈ S.Pleft ∨ x ∈ sumset S.Apos S.Apos := by
  by_cases hp : S.IsPrimitive x
  · left
    rw [S.mem_Pleft]
    exact ⟨(S.mem_primitives).2 hp, (mem_L.1 hx).2⟩
  · right
    have hxS : x ∈ S := (mem_L.1 hx).1
    have hxc : x < S.conductor := (mem_L.1 hx).2
    have hpos : 0 < x := by
      by_contra h
      have : x = 0 := by omega
      exact hx0 this
    unfold IsPrimitive at hp
    have hdecomp : ∃ y z : ℕ, y ∈ S ∧ z ∈ S ∧ 0 < y ∧ 0 < z ∧ x = y + z := by
      by_contra h
      apply hp
      refine ⟨hxS, hpos, ?_⟩
      intro y z hy hz hy0 hz0 heq
      exact h ⟨y, z, hy, hz, hy0, hz0, heq⟩
    obtain ⟨y, z, hyS, hzS, hy0, hz0, rfl⟩ := hdecomp
    have hyc : y < S.conductor := by
      have hzge := S.mult_le hzS hz0
      omega
    have hzc : z < S.conductor := by
      have hyge := S.mult_le hyS hy0
      omega
    exact mem_sumset.2 ⟨y, mem_Apos.2 ⟨hyS, hyc, by omega⟩,
      z, mem_Apos.2 ⟨hzS, hzc, by omega⟩, rfl⟩

/-- `L+L = (A+A) ∪ ({0} ∪ (P∩L))`, with disjoint union. -/
theorem sumset_L_eq_sumset_A_union :
    sumset S.L S.L = sumset S.Apos S.Apos ∪ insert 0 S.Pleft := by
  ext x
  constructor
  · intro hx
    rw [mem_sumset] at hx
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    rw [mem_L] at ha hb
    rw [Finset.mem_union]
    by_cases ha0 : a = 0
    · subst ha0
      simp only [zero_add]
      by_cases hb0 : b = 0
      · subst hb0
        right
        simp
      · have hbL : b ∈ S.L := (mem_L).2 hb
        rcases S.mem_Pleft_or_mem_sumset_Apos hbL hb0 with h | h
        · right
          rw [Finset.mem_insert]
          right
          exact h
        · left
          exact h
    · by_cases hb0 : b = 0
      · subst hb0
        simp only [add_zero]
        have haL : a ∈ S.L := (mem_L).2 ha
        rcases S.mem_Pleft_or_mem_sumset_Apos haL ha0 with h | h
        · right
          rw [Finset.mem_insert]
          right
          exact h
        · left
          exact h
      · left
        exact mem_sumset.2 ⟨a, mem_Apos.2 ⟨ha.1, ha.2, ha0⟩,
          b, mem_Apos.2 ⟨hb.1, hb.2, hb0⟩, rfl⟩
  · intro hx
    rw [Finset.mem_union] at hx
    rcases hx with hx | hx
    · rw [mem_sumset] at hx
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      rw [mem_Apos] at ha hb
      exact mem_sumset.2 ⟨a, by rw [mem_L]; exact ⟨ha.1, ha.2.1⟩,
        b, by rw [mem_L]; exact ⟨hb.1, hb.2.1⟩, rfl⟩
    · rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · exact mem_sumset.2 ⟨0, S.zero_mem_L', 0, S.zero_mem_L', by simp⟩
      · have hx' := (S.mem_Pleft).1 hx
        have hxprim : S.IsPrimitive x := (S.mem_primitives).1 hx'.1
        exact mem_sumset.2 ⟨0, S.zero_mem_L', x,
          by rw [mem_L]; exact ⟨hxprim.1, hx'.2⟩, by simp⟩

/-- `|L+L| = |2A| + |P∩L| + 1`. -/
theorem card_sumset_L_eq_card_sumset_A_add :
    (sumset S.L S.L).card = (sumset S.Apos S.Apos).card + S.Pleft.card + 1 := by
  rw [sumset_L_eq_sumset_A_union]
  have hdisj : Disjoint (sumset S.Apos S.Apos) (insert (0 : ℕ) S.Pleft) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [mem_sumset] at hx1
    obtain ⟨a, ha, b, hb, rfl⟩ := hx1
    rw [mem_Apos] at ha hb
    rw [Finset.mem_insert] at hx2
    rcases hx2 with h0 | hp
    · have hpos : 0 < a + b := by omega
      omega
    · have hp' := (S.mem_Pleft).1 hp
      have hp'' : S.IsPrimitive (a + b) := (S.mem_primitives).1 hp'.1
      exact hp''.2.2 a b ha.1 hb.1 (by omega) (by omega) rfl
  rw [Finset.card_union_of_disjoint hdisj]
  have h0not : (0 : ℕ) ∉ S.Pleft := by
    intro h
    have h' := (S.mem_Pleft).1 h
    have hp : S.IsPrimitive 0 := (S.mem_primitives).1 h'.1
    have hpos := hp.2.1
    omega
  rw [Finset.card_insert_of_notMem h0not]
  ring

/-- Theorem 1 (1.2): `|2A| = |L+L| - n - 1`. -/
theorem card_sumset_A_eq :
    (sumset S.Apos S.Apos).card = (sumset S.L S.L).card - S.Pleft.card - 1 := by
  have h := card_sumset_L_eq_card_sumset_A_add (S := S)
  omega

/-! ## The number of multiples in `L`: `q ≤ ℓ` and `τ = ℓ - q` -/

lemma mul_mult_mem_L {i : ℕ} (hi : i < S.q) : i * S.mult ∈ S.L := by
  rw [mem_L]
  refine ⟨S.mul_mult_mem i, ?_⟩
  have hq : 0 < S.q := S.q_pos
  have hρ : S.rho < S.mult := S.rho_lt_mult
  have hc : S.conductor = S.q * S.mult - S.rho := S.conductor_eq_q_mul_sub_rho
  have hile : i ≤ S.q - 1 := by omega
  have hmul_le : i * S.mult ≤ (S.q - 1) * S.mult := Nat.mul_le_mul_right _ hile
  have hqeq : S.q = (S.q - 1) + 1 := by omega
  have hqm : S.q * S.mult = (S.q - 1) * S.mult + S.mult := by
    nth_rewrite 1 [hqeq]
    rw [Nat.add_mul, one_mul]
  have hc' : S.conductor = (S.q - 1) * S.mult + (S.mult - S.rho) := by
    rw [hc]
    omega
  rw [hc']
  have hpos : 0 < S.mult - S.rho := Nat.sub_pos_of_lt hρ
  exact lt_of_le_of_lt hmul_le (Nat.lt_add_of_pos_right hpos)

lemma q_le_card_L : S.q ≤ S.L.card := by
  classical
  have hinj : Function.Injective (fun i : ℕ => i * S.mult) := by
    intro i j hij
    exact Nat.mul_right_cancel S.mult_pos hij
  have hsub : (Finset.range S.q).image (fun i => i * S.mult) ⊆ S.L := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    exact S.mul_mult_mem_L (Finset.mem_range.mp hi)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at hcard
  exact hcard

/-- `τ(S) = |L| - q`. -/
noncomputable def tau (S : NS) : ℕ := S.L.card - S.q

lemma tau_eq_zero_iff : S.tau = 0 ↔ S.L.card = S.q := by
  unfold tau
  have h := S.q_le_card_L
  omega

lemma L_eq_multiples_of_tau_zero (h : S.tau = 0) :
    S.L = (Finset.range S.q).image (fun i => i * S.mult) := by
  classical
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    exact S.mul_mult_mem_L (Finset.mem_range.mp hi)
  · have hinj : Function.Injective (fun i : ℕ => i * S.mult) := by
      intro i j hij
      exact Nat.mul_right_cancel S.mult_pos hij
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    have h0 := tau_eq_zero_iff.mp h
    omega

/-- The `(ℓ-1)m` bound: `(q-1)m ∈ L`. -/
lemma max_multiple_mem_L : (S.q - 1) * S.mult ∈ S.L := by
  apply S.mul_mult_mem_L
  have hq := S.q_pos
  omega

/-! ## Theorem 2: Cauchy–Davenport lower bound and the `τ=0` equality case -/

/-- Cauchy–Davenport for finite subsets of `ℕ`: `|L+L| ≥ 2|L|-1`. -/
theorem card_sumset_L_ge_two_mul_card_sub_one :
    2 * S.L.card - 1 ≤ (sumset S.L S.L).card := by
  have hne : S.L.Nonempty := ⟨0, S.zero_mem_L'⟩
  letI : Add (Finset ℕ) := Finset.add
  have hcd := cauchy_davenport_add_of_linearOrder_isCancelAdd (s := S.L) (t := S.L) hne hne
  have heq : sumset S.L S.L = S.L + S.L := by
    ext x
    simp [mem_sumset, Finset.mem_add]
  rw [heq]
  omega

/-- If `τ = 0`, then `L = {0,m,...,(ℓ-1)m}` and `|L+L| = 2ℓ-1`. -/
theorem card_sumset_L_eq_of_tau_zero (h : S.tau = 0) :
    (sumset S.L S.L).card = 2 * S.L.card - 1 := by
  classical
  have hLeq := S.L_eq_multiples_of_tau_zero h
  have hcardq : S.L.card = S.q := tau_eq_zero_iff.mp h
  have hsum : sumset S.L S.L =
      (Finset.range (2 * S.q - 1)).image (fun i => i * S.mult) := by
    rw [hLeq]
    ext x
    simp only [mem_sumset, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨a, ⟨i, hi, rfl⟩, b, ⟨j, hj, rfl⟩, rfl⟩
      refine ⟨i + j, ?_, ?_⟩
      · omega
      · rw [Nat.add_mul]
    · rintro ⟨k, hk, rfl⟩
      have hk' : k ≤ 2 * S.q - 2 := by omega
      have hq := S.q_pos
      by_cases hle : k ≤ S.q - 1
      · refine ⟨k * S.mult, ⟨k, ?_, rfl⟩, 0, ⟨0, ?_, by simp⟩, by simp⟩
        · omega
        · omega
      · have hk1 : S.q - 1 ≤ k := by omega
        refine ⟨(S.q - 1) * S.mult, ⟨S.q - 1, ?_, rfl⟩,
          (k - (S.q - 1)) * S.mult, ⟨k - (S.q - 1), ?_, rfl⟩, ?_⟩
        · omega
        · omega
        · have hk'' : k = (S.q - 1) + (k - (S.q - 1)) := by omega
          calc (S.q - 1) * S.mult + (k - (S.q - 1)) * S.mult
              = ((S.q - 1) + (k - (S.q - 1))) * S.mult := by rw [Nat.add_mul]
            _ = k * S.mult := by rw [← hk'']
  have hinj : Function.Injective (fun i : ℕ => i * S.mult) := by
    intro i j hij
    exact Nat.mul_right_cancel S.mult_pos hij
  rw [hsum, Finset.card_image_of_injective _ hinj, Finset.card_range]
  omega

/-! ## Theorem 3: multiples in the second window `[c+m,2c)` -/

/-- `{km : q+1 ≤ k ≤ 2q-2} ⊆ (L+L) ∩ [c+m,2c)`. -/
theorem multiples_mem_sumset_L_second_window {k : ℕ} (hk1 : S.q + 1 ≤ k) (hk2 : k ≤ 2 * S.q - 2) :
    k * S.mult ∈ (sumset S.L S.L).filter
      (fun x => S.conductor + S.mult ≤ x ∧ x < 2 * S.conductor) := by
  have hq : 0 < S.q := S.q_pos
  rw [Finset.mem_filter]
  constructor
  · have hj : 2 ≤ k - (S.q - 1) := by omega
    have hjle : k - (S.q - 1) ≤ S.q - 1 := by omega
    have hjltq : k - (S.q - 1) < S.q := by omega
    refine mem_sumset.2 ⟨(S.q - 1) * S.mult, S.max_multiple_mem_L,
      (k - (S.q - 1)) * S.mult, S.mul_mult_mem_L hjltq, ?_⟩
    have hk : k = (S.q - 1) + (k - (S.q - 1)) := by omega
    calc (S.q - 1) * S.mult + (k - (S.q - 1)) * S.mult
        = ((S.q - 1) + (k - (S.q - 1))) * S.mult := by rw [Nat.add_mul]
      _ = k * S.mult := by rw [← hk]
  · constructor
    · have hc : S.conductor + S.mult ≤ (S.q + 1) * S.mult := by
        have h := S.conductor_eq_q_mul_sub_rho
        have hρ := S.rho_lt_mult
        rw [h]
        have hA : S.q * S.mult + S.mult = (S.q + 1) * S.mult := by ring
        omega
      have hk' : (S.q + 1) * S.mult ≤ k * S.mult := Nat.mul_le_mul_right _ hk1
      omega
    · have hc : S.conductor = S.q * S.mult - S.rho := S.conductor_eq_q_mul_sub_rho
      have hρ := S.rho_lt_mult
      have hk' : k * S.mult ≤ (2 * S.q - 2) * S.mult := Nat.mul_le_mul_right _ hk2
      have h2q : 2 * S.q = (2 * S.q - 2) + 2 := by omega
      have h2m : (2 * S.q) * S.mult = (2 * S.q - 2) * S.mult + 2 * S.mult := by
        nth_rewrite 1 [h2q]
        rw [Nat.add_mul]
      have hstep : (2 * S.q - 2) * S.mult = 2 * (S.q * S.mult) - 2 * S.mult := by
        calc (2 * S.q - 2) * S.mult
            = ((2 * S.q - 2) * S.mult + 2 * S.mult) - 2 * S.mult := by omega
          _ = (2 * S.q) * S.mult - 2 * S.mult := by rw [← h2m]
          _ = 2 * (S.q * S.mult) - 2 * S.mult := by ring_nf
      have hA : 2 * S.rho ≤ 2 * (S.q * S.mult) := by
        have hle : S.rho ≤ S.q * S.mult := by
          have h := S.conductor_add_rho
          have hc0 := S.conductor_pos
          omega
        omega
      have h2 : 2 * (S.q * S.mult - S.rho) = 2 * (S.q * S.mult) - 2 * S.rho := by
        rw [Nat.mul_sub_left_distrib]
      rw [hc, h2]
      have hlt : (2 * S.q - 2) * S.mult < 2 * (S.q * S.mult) - 2 * S.rho := by
        rw [hstep]
        have h2m_le : 2 * S.mult ≤ 2 * (S.q * S.mult) := by
          have h1 : S.mult ≤ S.q * S.mult := by
            have hq1 : 1 ≤ S.q := S.q_pos
            calc S.mult = 1 * S.mult := by ring
              _ ≤ S.q * S.mult := Nat.mul_le_mul_right _ hq1
          omega
        have h2ρ : 2 * S.rho < 2 * S.mult := by omega
        omega
      omega

/-- Theorem 3: `|(L+L) ∩ [c+m,2c)| ≥ q-2`. -/
theorem card_sumset_L_second_window_ge (hq2 : 2 ≤ S.q) :
    S.q - 2 ≤ ((sumset S.L S.L).filter
      (fun x => S.conductor + S.mult ≤ x ∧ x < 2 * S.conductor)).card := by
  classical
  let T := (sumset S.L S.L).filter
      (fun x => S.conductor + S.mult ≤ x ∧ x < 2 * S.conductor)
  let f : ℕ → ℕ := fun k => k * S.mult
  have hinj : Function.Injective f := by
    intro i j hij
    exact Nat.mul_right_cancel S.mult_pos hij
  have hsub : (Finset.Icc (S.q + 1) (2 * S.q - 2)).image f ⊆ T := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
    rw [Finset.mem_Icc] at hk
    exact S.multiples_mem_sumset_L_second_window hk.1 hk.2
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Nat.card_Icc] at hcard
  have hnum : 2 * S.q - 2 + 1 - (S.q + 1) = S.q - 2 := by omega
  rw [hnum] at hcard
  exact hcard

/-! ## Theorem 4: upper bounds for `|L+L|` -/

lemma mult_lt_conductor_of_q_ge_two (hq2 : 2 ≤ S.q) : S.mult < S.conductor := by
  have hc : S.conductor = S.q * S.mult - S.rho := S.conductor_eq_q_mul_sub_rho
  have hρ := S.rho_lt_mult
  have hq : S.q = (S.q - 2) + 2 := by omega
  -- q m ≥ 2m > m + ρ
  have hmul : 2 * S.mult ≤ S.q * S.mult := Nat.mul_le_mul_right _ hq2
  rw [hc]
  omega

/-- `|L+L| = |L| + |T|`, where `T = (L+L)∩[c,2c)`. -/
theorem card_sumset_L_eq_card_L_add_T :
    (sumset S.L S.L).card = S.L.card +
      ((sumset S.L S.L).filter
        (fun x => S.conductor ≤ x ∧ x < 2 * S.conductor)).card := by
  classical
  let T := (sumset S.L S.L).filter
      (fun x => S.conductor ≤ x ∧ x < 2 * S.conductor)
  have hlt2c : ∀ x ∈ sumset S.L S.L, x < 2 * S.conductor := by
    intro x hx
    rw [mem_sumset] at hx
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    have ha' := (mem_L.1 ha).2
    have hb' := (mem_L.1 hb).2
    omega
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := sumset S.L S.L) (p := fun x => x < S.conductor)
  have hfirst : (sumset S.L S.L).filter (fun x => x < S.conductor) = S.L :=
    sumset_L_inter_lt_conductor
  have hsecond : (sumset S.L S.L).filter (fun x => ¬ x < S.conductor) = T := by
    ext x
    simp only [Finset.mem_filter, T]
    constructor
    · rintro ⟨hx, hnot⟩
      exact ⟨hx, by omega, hlt2c x hx⟩
    · rintro ⟨hx, hge, hlt⟩
      exact ⟨hx, by omega⟩
  rw [hfirst, hsecond] at hsplit
  exact hsplit.symm

/-- Theorem 4 (first bound): `|L+L| ≤ ℓ + c - p_q`. -/
theorem card_sumset_L_le_conductor_sub_p (hq2 : 2 ≤ S.q) :
    (sumset S.L S.L).card ≤ S.L.card + S.conductor - S.p S.q := by
  rw [card_sumset_L_eq_card_L_add_T]
  have hT : ((sumset S.L S.L).filter
      (fun x => S.conductor ≤ x ∧ x < 2 * S.conductor)).card ≤ S.conductor - S.p S.q := by
    let T := (sumset S.L S.L).filter
      (fun x => S.conductor ≤ x ∧ x < 2 * S.conductor)
    let U := S.Plevel S.q
    have hsub : T ⊆ (Finset.Ico S.conductor (2 * S.conductor)) \ U := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rw [Finset.mem_sdiff, Finset.mem_Ico]
      refine ⟨⟨hx.2.1, hx.2.2⟩, ?_⟩
      intro hxP
      have hxS : x ∈ S := ((S.mem_Plevel).1 hxP).1
      have hlev : S.inLevel S.q x := ((S.mem_Plevel).1 hxP).2.1
      have hprim : S.IsPrimitive x := (S.mem_primitives).1 ((S.mem_Plevel).1 hxP).2.2
      rw [mem_sumset] at hx
      obtain ⟨a, ha, b, hb, rfl⟩ := hx.1
      have ha' := mem_L.1 ha
      have hb' := mem_L.1 hb
      rcases hprim with ⟨_, _, hdecomp⟩
      have ha0 : 0 < a := by
        by_contra h0
        have : a = 0 := by omega
        subst this
        omega
      have hb0 : 0 < b := by
        by_contra h0
        have : b = 0 := by omega
        subst this
        omega
      exact hdecomp a b ha'.1 hb'.1 ha0 hb0 rfl
    have hUsub : U ⊆ Finset.Ico S.conductor (2 * S.conductor) := by
      intro x hx
      rw [Finset.mem_Ico]
      have hx' := (S.mem_Plevel).1 hx
      have hlev := hx'.2.1
      have hlo := ((S.inLevel_q_iff).1 hlev).1
      have hhi := ((S.inLevel_q_iff).1 hlev).2
      refine ⟨hlo, ?_⟩
      have hmc := S.mult_lt_conductor_of_q_ge_two hq2
      omega
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset hUsub] at hcard
    rw [Nat.card_Ico] at hcard
    have hUcard : U.card = S.p S.q := rfl
    rw [hUcard] at hcard
    have hp_le_m : S.p S.q ≤ S.mult := by
      have h := S.p_q_add_dq
      omega
    have hmc := S.mult_lt_conductor_of_q_ge_two hq2
    have hc2 : 2 * S.conductor - S.conductor = S.conductor := by omega
    rw [hc2] at hcard
    omega
  have hp_le_m : S.p S.q ≤ S.mult := by
    have h := S.p_q_add_dq
    omega
  have hmc := S.mult_lt_conductor_of_q_ge_two hq2
  omega

/-- The tail count identity: `2c - max(c, 2 maxL + 1) = min(c, 2 K + 1)`. -/
lemma tail_count_identity :
    2 * S.conductor - max S.conductor (2 * S.maxL + 1)
      = min S.conductor (2 * S.Ktop + 1) := by
  have hle : S.maxL ≤ S.frob := S.maxL_le_frob
  unfold Ktop
  by_cases h : S.conductor ≤ 2 * S.maxL + 1
  · have hF : S.frob ≤ 2 * S.maxL := by
      have : S.conductor = S.frob + 1 := rfl
      omega
    have hmax : max S.conductor (2 * S.maxL + 1) = 2 * S.maxL + 1 := max_eq_right h
    have hmin : min S.conductor (2 * (S.frob - S.maxL) + 1) = 2 * (S.frob - S.maxL) + 1 := by
      rw [min_eq_right]
      have : S.conductor = S.frob + 1 := rfl
      omega
    rw [hmax, hmin]
    have hc' : S.conductor = S.frob + 1 := rfl
    rw [hc']
    omega
  · have hlt : 2 * S.maxL + 1 < S.conductor := by omega
    have hF : 2 * S.maxL < S.frob := by
      have : S.conductor = S.frob + 1 := rfl
      omega
    have hmax : max S.conductor (2 * S.maxL + 1) = S.conductor := max_eq_left (le_of_lt hlt)
    have hmin : min S.conductor (2 * (S.frob - S.maxL) + 1) = S.conductor := by
      rw [min_eq_left]
      have : S.conductor = S.frob + 1 := rfl
      omega
    rw [hmax, hmin]
    omega

/-- Theorem 4 (sharpened bound): `|L+L| ≤ ℓ + c - max(p_q, min(c, 2K+1))`. -/
theorem card_sumset_L_le_conductor_sub_max (hq2 : 2 ≤ S.q) :
    (sumset S.L S.L).card ≤
      S.L.card + S.conductor - max (S.p S.q) (min S.conductor (2 * S.Ktop + 1)) := by
  rw [card_sumset_L_eq_card_L_add_T]
  have hT1 : ((sumset S.L S.L).filter
      (fun x => S.conductor ≤ x ∧ x < 2 * S.conductor)).card ≤ S.conductor - S.p S.q := by
    have h := S.card_sumset_L_le_conductor_sub_p hq2
    rw [card_sumset_L_eq_card_L_add_T] at h
    omega
  have hT2 : ((sumset S.L S.L).filter
      (fun x => S.conductor ≤ x ∧ x < 2 * S.conductor)).card
        ≤ S.conductor - min S.conductor (2 * S.Ktop + 1) := by
    let T := (sumset S.L S.L).filter
      (fun x => S.conductor ≤ x ∧ x < 2 * S.conductor)
    let a := max S.conductor (2 * S.maxL + 1)
    let U := Finset.Ico a (2 * S.conductor)
    have hsub : T ⊆ (Finset.Ico S.conductor (2 * S.conductor)) \ U := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rw [Finset.mem_sdiff, Finset.mem_Ico]
      refine ⟨⟨hx.2.1, hx.2.2⟩, ?_⟩
      intro hxU
      rw [Finset.mem_Ico] at hxU
      -- x ∈ sumset L L, but all sums ≤ 2 maxL < a
      have hsum := hx.1
      rw [mem_sumset] at hsum
      obtain ⟨u, hu, v, hv, rfl⟩ := hsum
      have hu' := (mem_L.1 hu).2
      have hv' := (mem_L.1 hv).2
      have hmax : u ≤ S.maxL := S.le_maxL hu
      have hmax' : v ≤ S.maxL := S.le_maxL hv
      have hle : u + v ≤ 2 * S.maxL := by omega
      have ha : a = max S.conductor (2 * S.maxL + 1) := rfl
      have : a ≤ u + v := hxU.1
      -- contradict a > 2 maxL
      have : max S.conductor (2 * S.maxL + 1) ≤ 2 * S.maxL := by rw [← ha]; omega
      omega
    have hUsub : U ⊆ Finset.Ico S.conductor (2 * S.conductor) := by
      intro x hx
      rw [Finset.mem_Ico] at hx ⊢
      refine ⟨?_, hx.2⟩
      have : S.conductor ≤ a := le_max_left _ _
      omega
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset hUsub] at hcard
    rw [Nat.card_Ico] at hcard
    have hUcard : U.card = 2 * S.conductor - a := by
      rw [Nat.card_Ico]
    rw [hUcard] at hcard
    have hc2 : 2 * S.conductor - S.conductor = S.conductor := by omega
    rw [hc2] at hcard
    have hident : 2 * S.conductor - a = min S.conductor (2 * S.Ktop + 1) := by
      rw [tail_count_identity]
    rw [hident] at hcard
    exact hcard
  have hmaxle : max (S.p S.q) (min S.conductor (2 * S.Ktop + 1)) ≤ S.conductor := by
    -- both entries ≤ c
    have hp : S.p S.q ≤ S.conductor := by
      have h := S.p_q_add_dq
      have hmc := S.mult_lt_conductor_of_q_ge_two hq2
      omega
    have hm : min S.conductor (2 * S.Ktop + 1) ≤ S.conductor := min_le_left _ _
    exact max_le hp hm
  -- from hT1, hT2 get bound with max
  have hTmax : ((sumset S.L S.L).filter
      (fun x => S.conductor ≤ x ∧ x < 2 * S.conductor)).card
        ≤ S.conductor - max (S.p S.q) (min S.conductor (2 * S.Ktop + 1)) := by
    by_cases hcase : S.p S.q ≤ min S.conductor (2 * S.Ktop + 1)
    · rw [max_eq_right hcase]; exact hT2
    · rw [max_eq_left (le_of_not_ge hcase)]; exact hT1
  omega


end NS
end NumericalSemigroup
