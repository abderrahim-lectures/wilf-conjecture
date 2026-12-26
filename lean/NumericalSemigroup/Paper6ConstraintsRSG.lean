import NumericalSemigroup.Paper6ConstraintsRS

/-!
# Paper 6, Section 6: residue-sum packing (`lem:rs` and `lem:rsg`)

This file proves:

* `residue_packing_core`: the cleared integer form of residue-sum packing,
  for a stratum with `β_{j,r} = B_r`;
* `concentrated_Bset_eq_Xlevel_one` and `concentrated_SB_eq`: the structure
  of `B = P ∩ L \ {m}` for a concentrated profile;
* `lem_rs`: Paper 6, Lemma `lem:rs` (concentrated residue-sum packing);
* `lem_rsg`: Paper 6, Lemma `lem:rsg` (general residue-sum packing).
-/

open scoped BigOperators
open NumericalSemigroup Section5 Depth5Gen Depth5Bands
open NumericalSemigroup.GeneralProfileBands
open NumericalSemigroup.Paper6Constraints

namespace NumericalSemigroup.Paper6Constraints

noncomputable section

/-- Core residue-sum packing inequality in cleared integer form for a stratum
`A_{j,r}` with `β_{j,r} = B_r`. -/
theorem residue_packing_core (S : NS) (hq : 2 ≤ S.q) {j r : ℕ} (hr : 1 ≤ r)
    (hβ : betaA S j r = BandCount S r) :
    ((Bset S).card : ℤ) * ((BandCount S r : ℤ) - 1) ≤
      2 * ((r : ℤ) * (∑ x ∈ Bset S, (x : ℤ)) +
        ((Bset S).card : ℤ) * (S.rho : ℤ) -
        ((Bset S).card : ℤ) * (j : ℤ) * (S.mult : ℤ)) ∧
    2 * ((r : ℤ) * (∑ x ∈ Bset S, (x : ℤ)) +
        ((Bset S).card : ℤ) * (S.rho : ℤ) -
        ((Bset S).card : ℤ) * (j : ℤ) * (S.mult : ℤ)) ≤
      2 * ((Bset S).card : ℤ) * (S.mult : ℤ) -
        ((Bset S).card : ℤ) * ((BandCount S r : ℤ) + 1) := by
  classical
  let B : Finset ℕ := Bset S
  let s : Finset (Sym ℕ r) := B.sym r
  let Br : ℕ := BandCount S r
  let b : ℤ := (B.card : ℤ)
  let SB : ℤ := ∑ x ∈ B, (x : ℤ)
  let X : ℤ := (r : ℤ) * SB + b * (S.rho : ℤ) - b * (j : ℤ) * (S.mult : ℤ)
  change b * ((Br : ℤ) - 1) ≤ 2 * X ∧
    2 * X ≤ 2 * b * (S.mult : ℤ) - b * ((Br : ℤ) + 1)
  have hcardB : B.card = S.Pleft.card - 1 := card_Bset (S := S) hq
  have hcards : s.card = Br := by
    dsimp [s, B, Br]
    exact card_sym_Bset (S := S) hq r
  by_cases hBr : Br = 0
  · -- degenerate case `B_r = 0` forces `B` empty
    have hb0 : B.card = 0 := by
      by_contra hbne
      have hbpos : 0 < B.card := Nat.pos_of_ne_zero hbne
      have hn2 : 2 ≤ S.Pleft.card := by omega
      have hpos : 0 < Br := by
        dsimp [Br, BandCount, gB]
        apply Nat.choose_pos
        omega
      omega
    have hBempty : B = ∅ := Finset.card_eq_zero.mp hb0
    have hSB0 : SB = 0 := by
      dsimp [SB]
      simp [hBempty]
    have hb0z : b = 0 := by
      dsimp [b]
      simp [hb0]
    have hBr0z : (Br : ℤ) = 0 := by exact_mod_cast hBr
    simp [X, SB, Br, b, hSB0, hb0z, hBr0z]
  · -- main case `B_r > 0`
    have hBrpos : 0 < Br := Nat.pos_of_ne_zero hBr
    have hsne : s.Nonempty := by
      rw [← Finset.card_pos, hcards]
      exact hBrpos
    have hbij := symSum_bijection_of_card_eq (S := S) hq hr hβ
    have hj1 : 1 ≤ j := by
      rcases hsne with ⟨μ0, hμ0⟩
      have hmemA := hbij.1 μ0 hμ0
      exact (stratumA_level_bounds hr hmemA).1
    let f : Sym ℕ r → ℤ := fun μ =>
      (symSum μ : ℤ) + (S.rho : ℤ) - (j : ℤ) * (S.mult : ℤ)
    have hf0 : ∀ μ ∈ s, 0 ≤ f μ := by
      intro μ hμ
      have hmemA := hbij.1 μ hμ
      have hlev := stratumA_inLevel hmemA
      have hadd := (inLevel_iff_add (S := S) hj1).1 hlev
      have hcast : (j : ℤ) * (S.mult : ℤ) ≤ (symSum μ : ℤ) + (S.rho : ℤ) := by
        exact_mod_cast hadd.1
      dsimp [f]
      linarith
    have hfm : ∀ μ ∈ s, f μ < (S.mult : ℤ) := by
      intro μ hμ
      have hmemA := hbij.1 μ hμ
      have hlev := stratumA_inLevel hmemA
      have hadd := (inLevel_iff_add (S := S) hj1).1 hlev
      have hcast : (symSum μ : ℤ) + (S.rho : ℤ) <
          ((j + 1 : ℕ) : ℤ) * (S.mult : ℤ) := by
        exact_mod_cast hadd.2
      have hcast2 : ((j + 1 : ℕ) : ℤ) * (S.mult : ℤ) =
          (j : ℤ) * (S.mult : ℤ) + (S.mult : ℤ) := by
        push_cast; ring
      dsimp [f]
      linarith
    have hfinj : ∀ μ ∈ s, ∀ ν ∈ s, f μ = f ν → μ = ν := by
      intro μ hμ ν hν hfeq
      apply hbij.2 μ hμ ν hν
      dsimp [f] at hfeq
      linarith
    have hbounds := sum_distinct_in_range s f hf0 hfm hfinj
    have hsumf : ∑ μ ∈ s, f μ =
        (∑ μ ∈ s, (symSum μ : ℤ)) + (s.card : ℤ) * (S.rho : ℤ) -
          (s.card : ℤ) * (j : ℤ) * (S.mult : ℤ) := by
      dsimp [f]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      simp [Finset.sum_const, nsmul_eq_mul]
      ring
    have hdc := sym_sum_double_count B r
    have hbsum : b * (∑ μ ∈ s, (symSum μ : ℤ)) =
        (r : ℤ) * (s.card : ℤ) * SB := by
      simpa [b, SB, s, B] using hdc
    have hcardsz : (s.card : ℤ) = (BandCount S r : ℤ) := by
      exact_mod_cast hcards
    rw [hcardsz] at hbsum
    have hb_sumf : b * (∑ μ ∈ s, f μ) = (BandCount S r : ℤ) * X := by
      rw [hsumf, ← hcardsz]
      have h1 : b * ((∑ μ ∈ s, (symSum μ : ℤ)) + (s.card : ℤ) * (S.rho : ℤ) -
          (s.card : ℤ) * (j : ℤ) * (S.mult : ℤ)) =
          b * (∑ μ ∈ s, (symSum μ : ℤ)) +
            (s.card : ℤ) * (b * (S.rho : ℤ)) -
            (s.card : ℤ) * (b * ((j : ℤ) * (S.mult : ℤ))) := by ring
      rw [h1]
      rw [show (s.card : ℤ) = (BandCount S r : ℤ) from hcardsz] at *
      -- hbsum now with BandCount
      rw [hbsum]
      dsimp [X]
      ring
    -- lower bound
    have hL0 : ((BandCount S r : ℤ)) * (((BandCount S r : ℤ)) - 1) ≤
        2 * ∑ μ ∈ s, f μ := by
      have h := hbounds.1
      rwa [hcardsz] at h
    have hbnonneg : 0 ≤ b := by
      dsimp [b]
      exact_mod_cast Nat.zero_le B.card
    have hLb := mul_le_mul_of_nonneg_left hL0 hbnonneg
    have hL2 : (BandCount S r : ℤ) * (b * ((BandCount S r : ℤ) - 1)) ≤
        2 * ((BandCount S r : ℤ) * X) := by
      calc (BandCount S r : ℤ) * (b * ((BandCount S r : ℤ) - 1))
          = b * (((BandCount S r : ℤ)) * (((BandCount S r : ℤ)) - 1)) := by ring
        _ ≤ b * (2 * ∑ μ ∈ s, f μ) := hLb
        _ = 2 * ((BandCount S r : ℤ) * X) := by
              rw [← hb_sumf]
              ring
    have hBrposz : (0 : ℤ) < (BandCount S r : ℤ) := by exact_mod_cast hBrpos
    have hLcancel : b * ((BandCount S r : ℤ) - 1) ≤ 2 * X := by
      have hL2' : (BandCount S r : ℤ) * (b * ((BandCount S r : ℤ) - 1)) ≤
          (BandCount S r : ℤ) * (2 * X) := by
        calc (BandCount S r : ℤ) * (b * ((BandCount S r : ℤ) - 1))
            ≤ 2 * ((BandCount S r : ℤ) * X) := hL2
          _ = (BandCount S r : ℤ) * (2 * X) := by ring
      exact (Int.mul_le_mul_left hBrposz).mp hL2'
    -- upper bound
    have hU0 : 2 * ∑ μ ∈ s, f μ ≤
        (BandCount S r : ℤ) * (2 * (S.mult : ℤ) - (BandCount S r : ℤ) - 1) := by
      have h := hbounds.2
      rwa [hcardsz] at h
    have hUb := mul_le_mul_of_nonneg_left hU0 hbnonneg
    have hU2 : 2 * ((BandCount S r : ℤ) * X) ≤
        (BandCount S r : ℤ) * (b * (2 * (S.mult : ℤ) - (BandCount S r : ℤ) - 1)) := by
      calc 2 * ((BandCount S r : ℤ) * X)
          = b * (2 * ∑ μ ∈ s, f μ) := by
              rw [← hb_sumf]
              ring
        _ ≤ b * ((BandCount S r : ℤ) *
              (2 * (S.mult : ℤ) - (BandCount S r : ℤ) - 1)) := hUb
        _ = (BandCount S r : ℤ) *
              (b * (2 * (S.mult : ℤ) - (BandCount S r : ℤ) - 1)) := by ring
    have hUcancel : 2 * X ≤
        b * (2 * (S.mult : ℤ) - (BandCount S r : ℤ) - 1) := by
      have hU2' : (BandCount S r : ℤ) * (2 * X) ≤
          (BandCount S r : ℤ) *
            (b * (2 * (S.mult : ℤ) - (BandCount S r : ℤ) - 1)) := by
        calc (BandCount S r : ℤ) * (2 * X)
            = 2 * ((BandCount S r : ℤ) * X) := by ring
          _ ≤ _ := hU2
      exact (Int.mul_le_mul_left hBrposz).mp hU2'
    have hUfinal : 2 * X ≤
        2 * ((Bset S).card : ℤ) * (S.mult : ℤ) -
          ((Bset S).card : ℤ) * ((BandCount S r : ℤ) + 1) := by
      have h1 : b * (2 * (S.mult : ℤ) - (BandCount S r : ℤ) - 1) =
          2 * b * (S.mult : ℤ) - b * ((BandCount S r : ℤ) + 1) := by ring
      rw [← h1]
      exact hUcancel
    exact ⟨hLcancel, hUfinal⟩

/-! ## Concentrated profiles: structure of `B` -/

/-- For a concentrated profile, `B = Pleft \ {m} = Xlevel 1`. -/
lemma concentrated_Bset_eq_Xlevel_one (S : NS) (hq : 2 ≤ S.q)
    (hconc : NumericalSemigroup.Paper5StrongFail.IsConcentrated S) :
    Bset S = S.Xlevel 1 := by
  classical
  ext x
  constructor
  · intro hx
    simp only [Bset, Finset.mem_erase] at hx
    rcases hx with ⟨hxnem, hxP⟩
    have hxP' := hxP
    rw [Pleft_eq_biUnion_Plevel_gen S hq] at hxP'
    rcases Finset.mem_biUnion.mp hxP' with ⟨k, hk, hxk⟩
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkq⟩
    have hklt : k < S.q := by omega
    by_cases hkone : k = 1
    · subst hkone
      have hP1 := Depth5Gen.Plevel_one_eq (S := S) hq
      rw [hP1] at hxk
      rcases Finset.mem_insert.mp hxk with hxm | hxX
      · exact absurd hxm hxnem
      · exact hxX
    · have hk2 : 2 ≤ k := by omega
      have hp0 : S.p k = 0 := hconc k hk2 hklt
      have hempty : S.Plevel k = ∅ := Finset.card_eq_zero.mp hp0
      rw [hempty] at hxk
      exact absurd hxk (Finset.notMem_empty x)
  · intro hx
    change x ∈ S.Pleft.erase S.mult
    rw [Finset.mem_erase]
    refine ⟨?_, Xlevel_one_subset_Pleft (S := S) hq hx⟩
    intro hxm
    subst hxm
    exact mult_not_mem_Xlevel_one S hx

/-- For a concentrated profile, `S_B = b m + T` where `T = ∑ (x - m)`. -/
lemma concentrated_SB_eq (S : NS) (hq : 2 ≤ S.q)
    (hconc : NumericalSemigroup.Paper5StrongFail.IsConcentrated S) :
    ∑ x ∈ Bset S, (x : ℤ) =
      ((Bset S).card : ℤ) * (S.mult : ℤ) +
        ∑ x ∈ Bset S, ((x - S.mult : ℕ) : ℤ) := by
  classical
  have hterm : ∀ x ∈ Bset S, (x : ℤ) =
      (S.mult : ℤ) + ((x - S.mult : ℕ) : ℤ) := by
    intro x hx
    have hxX : x ∈ S.Xlevel 1 := by
      rw [← concentrated_Bset_eq_Xlevel_one S hq hconc]
      exact hx
    have hge : S.mult ≤ x := Xlevel_ge_mult (by omega) hxX
    have hsub : x - S.mult + S.mult = x := Nat.sub_add_cancel hge
    have hcast := congrArg (fun n : ℕ => (n : ℤ)) hsub
    push_cast at hcast
    linarith
  rw [Finset.sum_congr rfl hterm]
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]

/-! ## Lemma `lem:rs` -/

/-- Paper 6, Lemma `lem:rs` (residue-sum packing, concentrated profile). -/
theorem lem_rs (S : NS) (hq : 2 ≤ S.q)
    (hconc : NumericalSemigroup.Paper5StrongFail.IsConcentrated S)
    {j r k : ℕ} (hr : 1 ≤ r) (hjk : j = r + k)
    (hβ : betaA S j r = BandCount S r) :
    let b : ℤ := ((Bset S).card : ℤ)
    let Br : ℤ := (BandCount S r : ℤ)
    let T : ℤ := ∑ x ∈ Bset S, ((x - S.mult : ℕ) : ℤ)
    b * (Br - 1) ≤ 2 * (b * (S.rho : ℤ) + (r : ℤ) * T - b * (k : ℤ) * (S.mult : ℤ)) ∧
    2 * (b * (S.rho : ℤ) + (r : ℤ) * T - b * (k : ℤ) * (S.mult : ℤ)) ≤
      2 * b * (S.mult : ℤ) - b * (Br + 1) := by
  intro b Br T
  have hcore := residue_packing_core S hq hr hβ
  have hSB := concentrated_SB_eq S hq hconc
  have hSB' : ∑ x ∈ Bset S, (x : ℤ) = b * (S.mult : ℤ) + T := by
    dsimp [b, T]
    exact hSB
  have hjkz : (j : ℤ) = (r : ℤ) + (k : ℤ) := by exact_mod_cast hjk
  have hXeq : (r : ℤ) * (∑ x ∈ Bset S, (x : ℤ)) +
      ((Bset S).card : ℤ) * (S.rho : ℤ) -
      ((Bset S).card : ℤ) * (j : ℤ) * (S.mult : ℤ) =
      b * (S.rho : ℤ) + (r : ℤ) * T - b * (k : ℤ) * (S.mult : ℤ) := by
    rw [hSB', hjkz]
    dsimp [b]
    ring
  constructor
  · have h := hcore.1
    have h' : ((Bset S).card : ℤ) * ((BandCount S r : ℤ) - 1) ≤
        2 * (b * (S.rho : ℤ) + (r : ℤ) * T - b * (k : ℤ) * (S.mult : ℤ)) := by
      rw [← hXeq]
      exact h
    simpa [b, Br] using h'
  · have h := hcore.2
    have h' : 2 * (b * (S.rho : ℤ) + (r : ℤ) * T - b * (k : ℤ) * (S.mult : ℤ)) ≤
        2 * ((Bset S).card : ℤ) * (S.mult : ℤ) -
          ((Bset S).card : ℤ) * ((BandCount S r : ℤ) + 1) := by
      rw [← hXeq]
      exact h
    simpa [b, Br] using h'

/-! ## Lemma `lem:rsg` -/

/-- Paper 6, Lemma `lem:rsg` (general residue-sum packing). -/
theorem lem_rsg (S : NS) (hq : 2 ≤ S.q) {j r : ℕ} (hr : 1 ≤ r)
    (hβ : betaA S j r = BandCount S r)
    (hb : 0 < (Bset S).card)
    (smin smax : ℚ)
    (hsmin : smin ≤ ∑ x ∈ Bset S, (x : ℚ))
    (hsmax : ∑ x ∈ Bset S, (x : ℚ) ≤ smax) :
    (r : ℚ) / ((Bset S).card : ℚ) * smax + (S.rho : ℚ) - (j : ℚ) * (S.mult : ℚ) ≥
      ((BandCount S r : ℚ) - 1) / 2 ∧
    (r : ℚ) / ((Bset S).card : ℚ) * smin + (S.rho : ℚ) - (j : ℚ) * (S.mult : ℚ) ≤
      (S.mult : ℚ) - ((BandCount S r : ℚ) + 1) / 2 := by
  classical
  have hcore := residue_packing_core S hq hr hβ
  let bq : ℚ := ((Bset S).card : ℚ)
  let SBq : ℚ := ∑ x ∈ Bset S, (x : ℚ)
  have hbpos : (0 : ℚ) < bq := by
    dsimp [bq]
    exact_mod_cast hb
  have hbne : bq ≠ 0 := ne_of_gt hbpos
  have hSBcast : (∑ x ∈ Bset S, (x : ℚ)) =
      ((∑ x ∈ Bset S, (x : ℤ) : ℤ) : ℚ) := by
    push_cast
    rfl
  have hcoreq : bq * ((BandCount S r : ℚ) - 1) ≤
      2 * ((r : ℚ) * SBq + bq * (S.rho : ℚ) - bq * (j : ℚ) * (S.mult : ℚ)) ∧
    2 * ((r : ℚ) * SBq + bq * (S.rho : ℚ) - bq * (j : ℚ) * (S.mult : ℚ)) ≤
      2 * bq * (S.mult : ℚ) - bq * ((BandCount S r : ℚ) + 1) := by
    have h1 : bq * ((BandCount S r : ℚ) - 1) =
        ((((Bset S).card : ℤ) * ((BandCount S r : ℤ) - 1) : ℤ) : ℚ) := by
      dsimp [bq]; push_cast; ring
    have h2 : (r : ℚ) * SBq + bq * (S.rho : ℚ) - bq * (j : ℚ) * (S.mult : ℚ) =
        (((r : ℤ) * (∑ x ∈ Bset S, (x : ℤ)) +
          ((Bset S).card : ℤ) * (S.rho : ℤ) -
          ((Bset S).card : ℤ) * (j : ℤ) * (S.mult : ℤ) : ℤ) : ℚ) := by
      dsimp [bq, SBq]
      push_cast
      ring
    have h3 : 2 * bq * (S.mult : ℚ) - bq * ((BandCount S r : ℚ) + 1) =
        ((2 * ((Bset S).card : ℤ) * (S.mult : ℤ) -
          ((Bset S).card : ℤ) * ((BandCount S r : ℤ) + 1) : ℤ) : ℚ) := by
      dsimp [bq]; push_cast; ring
    rw [h1, h2, h3]
    constructor
    · exact_mod_cast hcore.1
    · exact_mod_cast hcore.2
  constructor
  · -- use `smax`
    have hle : 2 * ((r : ℚ) * SBq + bq * (S.rho : ℚ) - bq * (j : ℚ) * (S.mult : ℚ)) ≤
        2 * ((r : ℚ) * smax + bq * (S.rho : ℚ) - bq * (j : ℚ) * (S.mult : ℚ)) := by
      have hrq : (0 : ℚ) ≤ (r : ℚ) := by exact_mod_cast Nat.zero_le r
      nlinarith only [hsmax, hrq]
    have hchain : bq * ((BandCount S r : ℚ) - 1) ≤
        2 * bq * ((r : ℚ) / bq * smax + (S.rho : ℚ) - (j : ℚ) * (S.mult : ℚ)) := by
      have h1 := hcoreq.1
      have h2' : 2 * ((r : ℚ) * smax + bq * (S.rho : ℚ) -
          bq * (j : ℚ) * (S.mult : ℚ)) =
          2 * bq * ((r : ℚ) / bq * smax + (S.rho : ℚ) - (j : ℚ) * (S.mult : ℚ)) := by
        field_simp [hbne]
      linarith
    have hchain' : bq * ((BandCount S r : ℚ) - 1) ≤
        bq * (2 * ((r : ℚ) / bq * smax + (S.rho : ℚ) - (j : ℚ) * (S.mult : ℚ))) := by
      linarith [hchain]
    have hcancel := (mul_le_mul_iff_of_pos_left hbpos).mp hchain'
    linarith
  · -- use `smin`
    have hle : 2 * ((r : ℚ) * smin + bq * (S.rho : ℚ) - bq * (j : ℚ) * (S.mult : ℚ)) ≤
        2 * ((r : ℚ) * SBq + bq * (S.rho : ℚ) - bq * (j : ℚ) * (S.mult : ℚ)) := by
      have hrq : (0 : ℚ) ≤ (r : ℚ) := by exact_mod_cast Nat.zero_le r
      nlinarith only [hsmin, hrq]
    have hchain : 2 * bq * ((r : ℚ) / bq * smin + (S.rho : ℚ) -
        (j : ℚ) * (S.mult : ℚ)) ≤
        bq * (2 * (S.mult : ℚ) - ((BandCount S r : ℚ) + 1)) := by
      have h1 := hcoreq.2
      have h2' : 2 * ((r : ℚ) * smin + bq * (S.rho : ℚ) -
          bq * (j : ℚ) * (S.mult : ℚ)) =
          2 * bq * ((r : ℚ) / bq * smin + (S.rho : ℚ) - (j : ℚ) * (S.mult : ℚ)) := by
        field_simp [hbne]
      have h3 : 2 * bq * (S.mult : ℚ) - bq * ((BandCount S r : ℚ) + 1) =
          bq * (2 * (S.mult : ℚ) - ((BandCount S r : ℚ) + 1)) := by ring
      linarith
    have hchain' : 2 * bq * ((r : ℚ) / bq * smin + (S.rho : ℚ) -
        (j : ℚ) * (S.mult : ℚ)) ≤
        bq * (2 * ((S.mult : ℚ) - ((BandCount S r : ℚ) + 1) / 2)) := by
      have h3 : bq * (2 * ((S.mult : ℚ) - ((BandCount S r : ℚ) + 1) / 2)) =
          bq * (2 * (S.mult : ℚ) - ((BandCount S r : ℚ) + 1)) := by ring
      linarith
    have hchain'' : bq * (2 * ((r : ℚ) / bq * smin + (S.rho : ℚ) -
        (j : ℚ) * (S.mult : ℚ))) ≤
        bq * (2 * ((S.mult : ℚ) - ((BandCount S r : ℚ) + 1) / 2)) := by
      linarith
    have hcancel := (mul_le_mul_iff_of_pos_left hbpos).mp hchain''
    linarith

end

end NumericalSemigroup.Paper6Constraints
