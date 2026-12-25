import NumericalSemigroup.Basic

/-!
# Paper 28, Theorem `thm:frobeniusgap`

This file formalizes the Frobenius-gap semimodule theorem of
`papers/wilf-cross-domain-obstructions.tex`.

For a numerical semigroup `S` of genus `g ≥ 2`, with Frobenius number `F`
and second largest gap `G`, put `Δ_F = S ∪ {F}`.  Then

* `c(Δ_F) = G + 1`,
* `δ(Δ_F) = G + 2 - g`,
* `W(F) = 2 δ(Δ_F) - c(Δ_F) = G + 3 - 2g`.

Moreover `W(F) ≤ 0`, with equality exactly for `S = ⟨2, 2k+1⟩` (`k ≥ 1`,
subject to `g ≥ 2`) and `S = ⟨3,4,5⟩`.
-/

namespace FrobGapPaper
open NumericalSemigroup

/-! ## The second largest gap -/

/-- The second largest gap of `S`, assuming `S` has at least two gaps. -/
noncomputable def secondGap (S : NS) (hg : 2 ≤ S.genus) : ℕ :=
  (S.gapsFinset.erase S.frob).max' (by
    have hf : S.frob ∈ S.gapsFinset := (S.mem_gapsFinset).2 S.frob_not_mem
    have hcard : (S.gapsFinset.erase S.frob).card = S.genus - 1 := by
      unfold NS.genus
      rw [Finset.card_erase_of_mem hf]
    have hpos : 0 < (S.gapsFinset.erase S.frob).card := by omega
    exact Finset.card_pos.mp hpos)

lemma secondGap_mem_erase (S : NS) (hg : 2 ≤ S.genus) :
    secondGap S hg ∈ S.gapsFinset.erase S.frob := by
  unfold secondGap
  exact Finset.max'_mem _ _

lemma secondGap_mem_gaps (S : NS) (hg : 2 ≤ S.genus) :
    secondGap S hg ∈ S.gapsFinset :=
  (Finset.mem_erase.mp (secondGap_mem_erase S hg)).2

lemma secondGap_ne_frob (S : NS) (hg : 2 ≤ S.genus) :
    secondGap S hg ≠ S.frob :=
  (Finset.mem_erase.mp (secondGap_mem_erase S hg)).1

lemma secondGap_not_mem (S : NS) (hg : 2 ≤ S.genus) :
    secondGap S hg ∉ S :=
  (S.mem_gapsFinset).1 (secondGap_mem_gaps S hg)

lemma secondGap_le_frob (S : NS) (hg : 2 ≤ S.genus) :
    secondGap S hg ≤ S.frob :=
  S.le_frob (secondGap_not_mem S hg)

lemma secondGap_lt_frob (S : NS) (hg : 2 ≤ S.genus) :
    secondGap S hg < S.frob :=
  Nat.lt_of_le_of_ne (secondGap_le_frob S hg) (secondGap_ne_frob S hg)

lemma le_secondGap_of_gap {S : NS} {hg : 2 ≤ S.genus} {q : ℕ}
    (hq : q ∈ S.gapsFinset) (hne : q ≠ S.frob) :
    q ≤ secondGap S hg := by
  unfold secondGap
  exact Finset.le_max' _ q (Finset.mem_erase.mpr ⟨hne, hq⟩)

lemma gap_eq_frob_of_gt_secondGap {S : NS} {hg : 2 ≤ S.genus} {q : ℕ}
    (hgap : q ∉ S) (hgt : secondGap S hg < q) : q = S.frob := by
  by_contra hne
  have hq : q ∈ S.gapsFinset := (S.mem_gapsFinset).2 hgap
  have hle := le_secondGap_of_gap (S := S) (hg := hg) hq hne
  omega

/-! ## Semimodules over a numerical semigroup -/

/-- A nonnegative `Γ`-semimodule: a nonempty set of naturals closed under
adding elements of `Γ`.  The paper studies semimodules in `ℤ` bounded below;
we restrict here to the `Δ ⊆ ℕ` case used by `thm:frobeniusgap`. -/
structure Semimodule (Γ : NS) where
  carrier : Set ℕ
  nonempty : carrier.Nonempty
  add_mem : ∀ {a b : ℕ}, a ∈ carrier → b ∈ Γ → a + b ∈ carrier

/-- The Frobenius-gap semimodule `Δ_F = S ∪ {F}`. -/
def frobGapCarrier (S : NS) : Set ℕ :=
  {n : ℕ | n ∈ S ∨ n = S.frob}

lemma mem_frobGapCarrier {S : NS} {n : ℕ} :
    n ∈ frobGapCarrier S ↔ n ∈ S ∨ n = S.frob := Iff.rfl

/-- `Δ_F = S ∪ {F}` as a nonnegative `S`-semimodule. -/
noncomputable def frobGapSemimodule (S : NS) : Semimodule S where
  carrier := frobGapCarrier S
  nonempty := ⟨0, Or.inl S.zero_mem⟩
  add_mem := by
    intro a b ha hb
    rcases (mem_frobGapCarrier).1 ha with haS | rfl
    · exact Or.inl (S.add_mem haS hb)
    · by_cases hb0 : b = 0
      · subst hb0
        exact Or.inr (by simp)
      · left
        by_contra hnot
        have hle := S.le_frob hnot
        have hpos : 0 < b := Nat.pos_of_ne_zero hb0
        have hlt : S.frob < S.frob + b := Nat.lt_add_of_pos_right hpos
        omega

lemma zero_mem_frobGapSemimodule (S : NS) :
    (0 : ℕ) ∈ (frobGapSemimodule S).carrier :=
  Or.inl S.zero_mem

/-! ## Conductor and length of a nonnegative semimodule containing `0` -/

theorem semimodConductor_exists (Γ : NS) (M : Semimodule Γ)
    (h0 : (0 : ℕ) ∈ M.carrier) :
    ∃ c : ℕ, ∀ n : ℕ, c ≤ n → n ∈ M.carrier := by
  obtain ⟨N, hN⟩ := Γ.mem_of_ge
  refine ⟨N, ?_⟩
  intro n hn
  have hnΓ : n ∈ Γ := hN n hn
  have hadd := M.add_mem h0 hnΓ
  simpa using hadd

/-- Conductor of a nonnegative semimodule containing `0`: the least `c`
such that all naturals `n ≥ c` belong to the semimodule. -/
noncomputable def semimodConductor (Γ : NS) (M : Semimodule Γ)
    (h0 : (0 : ℕ) ∈ M.carrier) : ℕ := by
  classical
  exact Nat.find (semimodConductor_exists Γ M h0)

lemma semimodConductor_spec (Γ : NS) (M : Semimodule Γ)
    (h0 : (0 : ℕ) ∈ M.carrier) :
    ∀ n : ℕ, semimodConductor Γ M h0 ≤ n → n ∈ M.carrier := by
  classical
  unfold semimodConductor
  exact Nat.find_spec (semimodConductor_exists Γ M h0)

lemma semimodConductor_le_of_spec (Γ : NS) (M : Semimodule Γ)
    (h0 : (0 : ℕ) ∈ M.carrier) {c : ℕ}
    (hc : ∀ n : ℕ, c ≤ n → n ∈ M.carrier) :
    semimodConductor Γ M h0 ≤ c := by
  classical
  unfold semimodConductor
  exact Nat.find_min' (semimodConductor_exists Γ M h0) hc

lemma semimodConductor_eq_of_spec (Γ : NS) (M : Semimodule Γ)
    (h0 : (0 : ℕ) ∈ M.carrier) {c : ℕ}
    (hc : ∀ n : ℕ, c ≤ n → n ∈ M.carrier)
    (hmin : ∀ d : ℕ, d < c → ¬ ∀ n : ℕ, d ≤ n → n ∈ M.carrier) :
    semimodConductor Γ M h0 = c := by
  classical
  unfold semimodConductor
  rw [Nat.find_eq_iff (semimodConductor_exists Γ M h0)]
  exact ⟨hc, hmin⟩

/-- Length `δ(M) = |M ∩ [0, c(M))|`. -/
noncomputable def semimodLength (Γ : NS) (M : Semimodule Γ)
    (h0 : (0 : ℕ) ∈ M.carrier) : ℕ := by
  classical
  exact ((Finset.range (semimodConductor Γ M h0)).filter
    (fun n : ℕ => n ∈ M.carrier)).card

/-- The gap-semimodule Wilf number `W(g) = 2 δ(Δ_g) - c(Δ_g)`, in `ℤ`. -/
noncomputable def semimodGapWilf (Γ : NS) (M : Semimodule Γ)
    (h0 : (0 : ℕ) ∈ M.carrier) : ℤ :=
  2 * (semimodLength Γ M h0 : ℤ) - (semimodConductor Γ M h0 : ℤ)

end FrobGapPaper

namespace FrobGapPaper
open NumericalSemigroup

lemma mem_frobGapSemimodule_iff (S : NS) (n : ℕ) :
    n ∈ (frobGapSemimodule S).carrier ↔ n ∈ S ∨ n = S.frob :=
  Iff.rfl

lemma genus_le_secondGap_add_two (S : NS) (hg : 2 ≤ S.genus) :
    S.genus ≤ secondGap S hg + 2 := by
  classical
  set G := secondGap S hg
  have hf : S.frob ∈ S.gapsFinset := (S.mem_gapsFinset).2 S.frob_not_mem
  have hcard : (S.gapsFinset.erase S.frob).card = S.genus - 1 := by
    unfold NS.genus
    rw [Finset.card_erase_of_mem hf]
  have hsub : S.gapsFinset.erase S.frob ⊆ Finset.range (G + 1) := by
    intro q hq
    rw [Finset.mem_erase] at hq
    obtain ⟨hne, hgap⟩ := hq
    have hle : q ≤ G := le_secondGap_of_gap (S := S) (hg := hg) hgap hne
    exact Finset.mem_range.mpr (by omega)
  have hle : (S.gapsFinset.erase S.frob).card ≤ G + 1 := by
    have := Finset.card_le_card hsub
    simpa [Finset.card_range] using this
  omega

/-- The conductor of `Δ_F = S ∪ {F}` is `G+1`: all `n ≥ G+1` are in `S`
or equal `F`, while `G` itself is a gap different from `F`. -/
lemma frobGap_conductor (S : NS) (hg : 2 ≤ S.genus) :
    semimodConductor S (frobGapSemimodule S)
      (zero_mem_frobGapSemimodule S) = secondGap S hg + 1 := by
  classical
  set G := secondGap S hg
  apply semimodConductor_eq_of_spec
  · intro n hn
    rw [mem_frobGapSemimodule_iff]
    by_cases hnS : n ∈ S
    · exact Or.inl hnS
    · right
      exact gap_eq_frob_of_gt_secondGap (S := S) (hg := hg) hnS (by omega)
  · intro d hd hspec
    have hGle : d ≤ G := by omega
    have hGmem : G ∈ (frobGapSemimodule S).carrier := hspec G hGle
    rw [mem_frobGapSemimodule_iff] at hGmem
    rcases hGmem with hGS | hGF
    · exact secondGap_not_mem S hg hGS
    · exact secondGap_ne_frob S hg hGF

/-- Counting `Δ_F ∩ [0,G+1)`: since `F > G`, no term at `F` occurs below
`G+1`, and the complement in `[1,G]` consists of the `g−1` gaps other than `F`. -/
lemma frobGap_length (S : NS) (hg : 2 ≤ S.genus) :
    semimodLength S (frobGapSemimodule S)
      (zero_mem_frobGapSemimodule S) = secondGap S hg + 2 - S.genus := by
  classical
  set G := secondGap S hg
  unfold semimodLength
  rw [frobGap_conductor S hg]
  have hFge : G + 1 ≤ S.frob := by
    have := secondGap_lt_frob S hg
    omega
  let A := (Finset.range (G + 1)).filter (fun n : ℕ => n ∈ S)
  let B := (Finset.range (G + 1)).filter (fun n : ℕ => n ∉ S)
  have hfilter :
      (Finset.range (G + 1)).filter
          (fun n : ℕ => n ∈ (frobGapSemimodule S).carrier) = A := by
    apply Finset.filter_congr
    intro n hn
    have hnlt : n < G + 1 := Finset.mem_range.mp hn
    rw [mem_frobGapSemimodule_iff]
    constructor
    · rintro (hS | hF)
      · exact hS
      · exfalso
        have hEq : n = S.frob := hF
        omega
    · intro hS
      exact Or.inl hS
  have hsum : A.card + B.card = G + 1 := by
    have h := Finset.card_filter_add_card_filter_not
      (s := Finset.range (G + 1)) (p := fun n : ℕ => n ∈ S)
    simpa [A, B, Finset.card_range] using h
  have hB : B = S.gapsFinset.erase S.frob := by
    ext q
    constructor
    · intro hq
      rw [Finset.mem_filter] at hq
      obtain ⟨hqrange, hqnotS⟩ := hq
      have hqle : q ≤ G := by
        have := Finset.mem_range.mp hqrange
        omega
      have hqne : q ≠ S.frob := by
        have := secondGap_lt_frob S hg
        omega
      exact Finset.mem_erase.mpr
        ⟨hqne, (S.mem_gapsFinset).2 hqnotS⟩
    · intro hq
      rw [Finset.mem_erase] at hq
      obtain ⟨hqne, hqgap⟩ := hq
      have hqnotS : q ∉ S := (S.mem_gapsFinset).1 hqgap
      have hqle : q ≤ G := le_secondGap_of_gap (S := S) (hg := hg) hqgap hqne
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_range.mpr (by omega), hqnotS⟩
  have hf : S.frob ∈ S.gapsFinset := (S.mem_gapsFinset).2 S.frob_not_mem
  have hBcard : B.card = S.genus - 1 := by
    rw [hB]
    unfold NS.genus
    rw [Finset.card_erase_of_mem hf]
  have hAcard : A.card + (S.genus - 1) = G + 1 := by
    rw [← hBcard]
    exact hsum
  have hgoal : G + 2 - S.genus = A.card := by
    omega
  rw [hfilter]
  exact hgoal.symm

lemma frobGap_wilf_formula (S : NS) (hg : 2 ≤ S.genus) :
    semimodGapWilf S (frobGapSemimodule S)
      (zero_mem_frobGapSemimodule S) =
      (secondGap S hg : ℤ) + 3 - 2 * (S.genus : ℤ) := by
  unfold semimodGapWilf
  rw [frobGap_length S hg, frobGap_conductor S hg]
  have hle : S.genus ≤ secondGap S hg + 2 := genus_le_secondGap_add_two S hg
  have hcast :
      ((secondGap S hg + 2 - S.genus : ℕ) : ℤ) =
        (secondGap S hg : ℤ) + 2 - (S.genus : ℤ) := by
    rw [Nat.cast_sub hle]
    push_cast
    ring
  rw [hcast]
  push_cast
  ring

end FrobGapPaper

namespace FrobGapPaper
open NumericalSemigroup

/-! ## The standard gap injection `s ↦ F - s` -/

/-- The positive elements of `S` up to the Frobenius number. -/
noncomputable def gapDomain (S : NS) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 S.frob).filter (fun x : ℕ => x ∈ S)

/-- All gaps except the Frobenius gap. -/
noncomputable def gapTarget (S : NS) : Finset ℕ :=
  S.gapsFinset.erase S.frob

/-- The gap map `s ↦ F - s`. -/
noncomputable def gapMap (S : NS) (x : ℕ) : ℕ := S.frob - x

lemma gapDomain_add_genus (S : NS) :
    (gapDomain S).card + S.genus = S.frob := by
  classical
  have hsum := Finset.card_filter_add_card_filter_not
    (s := Finset.Icc 1 S.frob) (p := fun x : ℕ => x ∈ S)
  have hnot : (Finset.Icc 1 S.frob).filter (fun x : ℕ => x ∉ S) =
      S.gapsFinset := by
    ext q
    constructor
    · intro hq
      rw [Finset.mem_filter] at hq
      exact (S.mem_gapsFinset).2 hq.2
    · intro hq
      have hnotS : q ∉ S := (S.mem_gapsFinset).1 hq
      have hle : q ≤ S.frob := S.le_frob hnotS
      have hpos : 1 ≤ q := by
        by_contra h
        have hq0 : q = 0 := by omega
        subst hq0
        exact hnotS S.zero_mem
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_Icc.mpr ⟨hpos, hle⟩, hnotS⟩
  have hcardIcc : (Finset.Icc 1 S.frob).card = S.frob := by
    rw [Nat.card_Icc]
    omega
  have hgen : S.gapsFinset.card = S.genus := rfl
  simpa [gapDomain, hnot, hcardIcc, hgen] using hsum

lemma gapDomain_card (S : NS) :
    (gapDomain S).card = S.frob - S.genus := by
  have h := gapDomain_add_genus S
  omega

lemma gapTarget_card (S : NS) :
    (gapTarget S).card = S.genus - 1 := by
  unfold gapTarget
  have hf : S.frob ∈ S.gapsFinset := (S.mem_gapsFinset).2 S.frob_not_mem
  have h := Finset.card_erase_of_mem hf
  unfold NS.genus
  exact h

lemma gapMap_mapsTo (S : NS) :
    Set.MapsTo (gapMap S) ↑(gapDomain S) ↑(gapTarget S) := by
  intro x hx
  classical
  rw [Finset.mem_coe, gapDomain, Finset.mem_filter, Finset.mem_Icc] at hx
  obtain ⟨⟨hx1, hxF⟩, hxS⟩ := hx
  have hxFne : x ≠ S.frob := by
    intro h
    subst h
    exact S.frob_not_mem hxS
  have hxlt : x < S.frob := by omega
  have hnotS : S.frob - x ∉ S := by
    intro hmem
    have hsum : x + (S.frob - x) = S.frob := Nat.add_sub_cancel' hxF
    have hFmem : S.frob ∈ S := by
      rw [← hsum]
      exact S.add_mem hxS hmem
    exact S.frob_not_mem hFmem
  have hgap : S.frob - x ∈ S.gapsFinset := (S.mem_gapsFinset).2 hnotS
  have hne : S.frob - x ≠ S.frob := by omega
  rw [Finset.mem_coe, gapTarget, Finset.mem_erase]
  exact ⟨hne, hgap⟩

lemma gapMap_injOn (S : NS) :
    Set.InjOn (gapMap S) ↑(gapDomain S) := by
  intro x hx y hy hxy
  classical
  rw [Finset.mem_coe, gapDomain, Finset.mem_filter, Finset.mem_Icc] at hx hy
  have hxF : x ≤ S.frob := hx.1.2
  have hyF : y ≤ S.frob := hy.1.2
  unfold gapMap at hxy
  omega

lemma gapMap_image_card (S : NS) :
    ((gapDomain S).image (gapMap S)).card = (gapDomain S).card := by
  classical
  exact Finset.card_image_of_injOn (gapMap_injOn S)

lemma gapMap_image_subset (S : NS) :
    (gapDomain S).image (gapMap S) ⊆ gapTarget S := by
  classical
  rw [Finset.image_subset_iff]
  exact fun x hx => gapMap_mapsTo S hx

/-- The standard injection gives `F ≤ 2g - 1`. -/
lemma frob_le_two_genus_sub_one (S : NS) :
    S.frob ≤ 2 * S.genus - 1 := by
  have hle : (gapDomain S).card ≤ (gapTarget S).card :=
    Finset.card_le_card_of_injOn (gapMap S) (gapMap_mapsTo S) (gapMap_injOn S)
  rw [gapDomain_card S, gapTarget_card S] at hle
  have hdom : S.genus ≤ S.frob := by
    have h := gapDomain_add_genus S
    omega
  omega

end FrobGapPaper

namespace FrobGapPaper
open NumericalSemigroup

lemma mult_le_frob_of_symmetric (S : NS) (hg : 2 ≤ S.genus)
    (hF : S.frob + 1 = 2 * S.genus) :
    S.mult ≤ S.frob := by
  classical
  have hmleF1 : S.mult ≤ S.frob + 1 := by
    have hmem : S.frob + 1 ∈ S := by
      simpa [NS.conductor] using S.conductor_mem
    exact S.mult_le hmem (Nat.succ_pos S.frob)
  by_contra hnot
  have hmgtF : S.frob < S.mult := by omega
  have hsubset : Finset.Icc 1 S.frob ⊆ S.gapsFinset := by
    intro x hx
    rw [Finset.mem_Icc] at hx
    obtain ⟨hx1, hxF⟩ := hx
    have hxnotS : x ∉ S := by
      intro hxS
      have hmx : S.mult ≤ x := S.mult_le hxS (by omega)
      omega
    exact (S.mem_gapsFinset).2 hxnotS
  have hcardle : (Finset.Icc 1 S.frob).card ≤ S.gapsFinset.card :=
    Finset.card_le_card hsubset
  have hcardIcc : (Finset.Icc 1 S.frob).card = S.frob := by
    rw [Nat.card_Icc]
    omega
  have hgen : S.gapsFinset.card = S.genus := rfl
  omega

lemma secondGap_eq_frob_sub_mult_of_symmetric (S : NS) (hg : 2 ≤ S.genus)
    (hF : S.frob + 1 = 2 * S.genus) :
    secondGap S hg = S.frob - S.mult := by
  classical
  have hFform : S.frob = 2 * S.genus - 1 := by omega
  have hgF : S.genus ≤ S.frob := by omega
  have himg_eq : (gapDomain S).image (gapMap S) = gapTarget S := by
    apply Finset.eq_of_subset_of_card_le (gapMap_image_subset S)
    have himgcard := gapMap_image_card S
    rw [himgcard, gapDomain_card S, gapTarget_card S]
    omega
  have hmF : S.mult ≤ S.frob := mult_le_frob_of_symmetric S hg hF
  have hmpos : 0 < S.mult := S.mult_pos
  have hFm_notS : S.frob - S.mult ∉ S := by
    intro hmem
    have hsum : S.mult + (S.frob - S.mult) = S.frob :=
      Nat.add_sub_cancel' hmF
    have hFmem : S.frob ∈ S := by
      rw [← hsum]
      exact S.add_mem S.mult_mem hmem
    exact S.frob_not_mem hFmem
  have hFm_neF : S.frob - S.mult ≠ S.frob := by omega
  have hFm_gap : S.frob - S.mult ∈ S.gapsFinset :=
    (S.mem_gapsFinset).2 hFm_notS
  have hFm_mem_target : S.frob - S.mult ∈ gapTarget S :=
    Finset.mem_erase.mpr ⟨hFm_neF, hFm_gap⟩
  have hupper : ∀ q ∈ gapTarget S, q ≤ S.frob - S.mult := by
    intro q hq
    rw [gapTarget, Finset.mem_erase] at hq
    obtain ⟨hqne, hqgap⟩ := hq
    have hqnotS : q ∉ S := (S.mem_gapsFinset).1 hqgap
    have hqleF : q ≤ S.frob := S.le_frob hqnotS
    have hq_lt_F : q < S.frob := by omega
    have hqimg : q ∈ (gapDomain S).image (gapMap S) := by
      rw [himg_eq]
      exact Finset.mem_erase.mpr ⟨hqne, hqgap⟩
    rw [Finset.mem_image] at hqimg
    obtain ⟨s, hsdom, hseq⟩ := hqimg
    rw [gapDomain, Finset.mem_filter, Finset.mem_Icc] at hsdom
    obtain ⟨⟨hs1, hsF⟩, hsS⟩ := hsdom
    have hFq : S.frob - q = s := by
      unfold gapMap at hseq
      omega
    by_contra hnotle
    have hqgt : S.frob - S.mult < q := by omega
    have hFqlt : S.frob - q < S.mult := by omega
    rw [hFq] at hFqlt
    have hm_le_s : S.mult ≤ s := S.mult_le hsS (by omega)
    omega
  have hle1 : secondGap S hg ≤ S.frob - S.mult := by
    apply hupper
    simpa [gapTarget] using secondGap_mem_erase S hg
  have hle2 : S.frob - S.mult ≤ secondGap S hg :=
    le_secondGap_of_gap (S := S) (hg := hg) hFm_gap hFm_neF
  exact le_antisymm hle1 hle2

end FrobGapPaper

namespace FrobGapPaper
open NumericalSemigroup

/-- There is a positive odd element of any numerical semigroup. -/
lemma exists_odd_mem (S : NS) : ∃ n : ℕ, n ∈ S ∧ n % 2 = 1 := by
  obtain ⟨N, hN⟩ := S.mem_of_ge
  refine ⟨2 * N + 1, hN _ (by omega), ?_⟩
  have h : 2 * N + 1 = 1 + 2 * N := by omega
  rw [h, Nat.add_mul_mod_self_left]

/-- The least odd element of `S`. -/
noncomputable def leastOdd (S : NS) : ℕ := by
  classical
  exact Nat.find (exists_odd_mem S)

lemma leastOdd_spec (S : NS) :
    leastOdd S ∈ S ∧ leastOdd S % 2 = 1 := by
  classical
  unfold leastOdd
  exact Nat.find_spec (exists_odd_mem S)

lemma leastOdd_le (S : NS) {n : ℕ} (hnS : n ∈ S) (hnmod : n % 2 = 1) :
    leastOdd S ≤ n := by
  classical
  unfold leastOdd
  exact Nat.find_min' (exists_odd_mem S) ⟨hnS, hnmod⟩

/-- The carrier `⟨2, 2k+1⟩` described by parity: all even numbers together
with odd numbers at least `2k+1`. -/
def genTwo (k : ℕ) : Set ℕ :=
  {n : ℕ | n % 2 = 0 ∨ (2 * k + 1 ≤ n ∧ n % 2 = 1)}

/-- `S` is generated by `2` and `2k+1` for some `k ≥ 1`. -/
def IsTwoFamily (S : NS) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ ∀ n : ℕ, n ∈ S ↔ n ∈ genTwo k

/-- `S = ⟨3,4,5⟩ = {0} ∪ [3,∞)`. -/
def Is345 (S : NS) : Prop :=
  ∀ n : ℕ, n ∈ S ↔ n = 0 ∨ 3 ≤ n

/-- If `mult = 2`, the least odd element `f` of `S` is at least `3`; every
even number lies in `S`, and every odd number in `S` is `≥ f`.  Thus the
carrier is `⟨2,f⟩ = genTwo (f/2)`. -/
lemma mult_two_isTwoFamily (S : NS) (hm : S.mult = 2) :
    IsTwoFamily S := by
  classical
  set f := leastOdd S
  have hfS : f ∈ S := (leastOdd_spec S).1
  have hfmod : f % 2 = 1 := (leastOdd_spec S).2
  have hf_rep : f = 2 * (f / 2) + 1 := by
    have h := Nat.div_add_mod f 2
    rw [hfmod] at h
    omega
  have hf_ne_one : f ≠ 1 := by
    intro hf1
    have h1mem : (1 : ℕ) ∈ S := by simpa [hf1] using hfS
    have hmle : S.mult ≤ 1 := S.mult_le h1mem (by norm_num)
    omega
  have hf_ge3 : 3 ≤ f := by
    have hqpos : 0 < f / 2 := by
      by_contra hq
      have hq0 : f / 2 = 0 := by omega
      rw [hq0] at hf_rep
      omega
    omega
  refine ⟨f / 2, by omega, ?_⟩
  intro n
  have hf_eq : 2 * (f / 2) + 1 = f := hf_rep.symm
  constructor
  · intro hnS
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · exact Or.inl h0
    · right
      refine ⟨?_, h1⟩
      have hle : f ≤ n := leastOdd_le S hnS h1
      simpa [hf_eq] using hle
  · intro hnG
    change n % 2 = 0 ∨ (2 * (f / 2) + 1 ≤ n ∧ n % 2 = 1) at hnG
    rw [hf_eq] at hnG
    rcases hnG with h0 | ⟨hge, h1⟩
    · have hnrep : n = 2 * (n / 2) := by
        have h := Nat.div_add_mod n 2
        rw [h0] at h
        omega
      rw [hnrep]
      have hmul : (n / 2) * 2 ∈ S := by
        have h := S.mul_mult_mem (n / 2)
        rwa [hm] at h
      simpa [Nat.mul_comm] using hmul
    · have hnrep : n = 2 * (n / 2) + 1 := by
        have h := Nat.div_add_mod n 2
        rw [h1] at h
        omega
      have hdiv : f / 2 ≤ n / 2 := Nat.div_le_div_right hge
      have hdiff_eq : n - f = 2 * (n / 2 - f / 2) := by omega
      have hdiff_mem : n - f ∈ S := by
        rw [hdiff_eq]
        have h := S.mul_mult_mem (n / 2 - f / 2)
        rw [hm] at h
        simpa [Nat.mul_comm] using h
      have hadd_eq : (n - f) + f = n := Nat.sub_add_cancel hge
      rw [← hadd_eq]
      exact S.add_mem hdiff_mem hfS

end FrobGapPaper

namespace FrobGapPaper
open NumericalSemigroup

lemma one_mem_all_mem (S : NS) (h1 : (1 : ℕ) ∈ S) : ∀ n : ℕ, n ∈ S := by
  intro n
  induction n with
  | zero => exact S.zero_mem
  | succ n ih =>
      change n + 1 ∈ S.carrier
      exact S.add_mem ih h1

lemma not_one_mem_of_genus_ge_two (S : NS) (hg : 2 ≤ S.genus) :
    (1 : ℕ) ∉ S := by
  intro h1
  have hall := one_mem_all_mem S h1
  have hempty : S.gapsFinset = ∅ := by
    apply Finset.Subset.antisymm
    · intro x hx
      exfalso
      exact (S.mem_gapsFinset).1 hx (hall x)
    · exact Finset.empty_subset _
  have hgen : S.genus = 0 := by
    unfold NS.genus
    simp [hempty]
  omega

/-- In the non-symmetric equality case `F = 2g-2`, `G = F-1`, the omitted
gap of the injection must be the midpoint, which rules out `F > 2` and leaves
`S = ⟨3,4,5⟩`. -/
lemma is345_of_frob_eq_two_genus_sub_two (S : NS) (hg : 2 ≤ S.genus)
    (hF : S.frob + 2 = 2 * S.genus)
    (hG : secondGap S hg + 1 = S.frob) :
    Is345 S := by
  classical
  let Img := (gapDomain S).image (gapMap S)
  have hdomain_card : (gapDomain S).card = S.genus - 2 := by
    have h := gapDomain_card S
    have hgF : S.genus ≤ S.frob := by omega
    omega
  have himg_card : Img.card = S.genus - 2 := by
    dsimp [Img]
    rw [gapMap_image_card S, hdomain_card]
  have htarget_card : (gapTarget S).card = S.genus - 1 := gapTarget_card S
  have hlt : Img.card < (gapTarget S).card := by omega
  have hsubset : Img ⊆ gapTarget S := by
    dsimp [Img]
    exact gapMap_image_subset S
  have hproper : Img ⊂ gapTarget S := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨hsubset, ?_⟩
    intro heq
    have h := hlt
    rw [heq] at h
    exact Nat.lt_irrefl _ h
  obtain ⟨q, hqT, hqnot⟩ := Finset.exists_of_ssubset hproper
  rw [gapTarget, Finset.mem_erase] at hqT
  obtain ⟨hqneF, hqgap⟩ := hqT
  have hqnotS : q ∉ S := (S.mem_gapsFinset).1 hqgap
  have hqF : q ≤ S.frob := S.le_frob hqnotS
  have hqpos : 1 ≤ q := by
    by_contra h
    have hq0 : q = 0 := by omega
    subst hq0
    exact hqnotS S.zero_mem
  have hqltF : q < S.frob := by omega
  have hFq_notS : S.frob - q ∉ S := by
    intro hmem
    have hdommem : S.frob - q ∈ gapDomain S := by
      rw [gapDomain, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨?_, ?_⟩, hmem⟩ <;> omega
    have himgmem : q ∈ Img := by
      dsimp [Img]
      rw [Finset.mem_image]
      refine ⟨S.frob - q, hdommem, ?_⟩
      unfold gapMap
      omega
    exact hqnot himgmem
  have hFq_neF : S.frob - q ≠ S.frob := by omega
  have hFq_target : S.frob - q ∈ gapTarget S := by
    rw [gapTarget, Finset.mem_erase]
    exact ⟨hFq_neF, (S.mem_gapsFinset).2 hFq_notS⟩
  have hFq_notimg : S.frob - q ∉ Img := by
    intro himg
    dsimp [Img] at himg
    rw [Finset.mem_image] at himg
    obtain ⟨s, hsdom, hseq⟩ := himg
    rw [gapDomain, Finset.mem_filter, Finset.mem_Icc] at hsdom
    obtain ⟨⟨hs1, hsF⟩, hsS⟩ := hsdom
    unfold gapMap at hseq
    have hsq : s = q := by omega
    exact hqnotS (by simpa [hsq] using hsS)
  have hdiffcard : (gapTarget S \ Img).card = 1 := by
    rw [Finset.card_sdiff]
    have hinter : Img ∩ gapTarget S = Img := by
      ext x
      constructor
      · intro hx
        exact (Finset.mem_inter.mp hx).1
      · intro hx
        exact Finset.mem_inter.mpr ⟨hx, hsubset hx⟩
    rw [hinter, himg_card, htarget_card]
    omega
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hdiffcard
  have hqT' : q ∈ gapTarget S := by
    rw [gapTarget, Finset.mem_erase]
    exact ⟨hqneF, hqgap⟩
  have hqdiff : q ∈ gapTarget S \ Img :=
    Finset.mem_sdiff.mpr ⟨hqT', hqnot⟩
  have hFqdiff : S.frob - q ∈ gapTarget S \ Img :=
    Finset.mem_sdiff.mpr ⟨hFq_target, hFq_notimg⟩
  have hzq : q = z := by
    have := hqdiff
    rw [hz] at this
    simpa using this
  have hzFq : S.frob - q = z := by
    have := hFqdiff
    rw [hz] at this
    simpa using this
  -- The unique omitted gap `q` is fixed by the involution `x ↦ F−x`, because
  -- both `q` and `F−q` belong to the singleton `gapTarget \ Img`.
  have hsym : S.frob - q = q := by rw [hzFq, hzq]
  -- Hence `F = 2q` is even; if `F > 2`, then `F−1` is a gap different from
  -- `q`, so it lies in the image and the map forces `1 ∈ S`, impossible.
  have htwoq : 2 * q = S.frob := by omega
  have hFle2 : S.frob ≤ 2 := by
    by_contra hnotle
    have hFgt : 2 < S.frob := by omega
    have hGmem : secondGap S hg ∈ gapTarget S := by
      simpa [gapTarget] using secondGap_mem_erase S hg
    have hG_eq : secondGap S hg = S.frob - 1 := by omega
    have hF1_target : S.frob - 1 ∈ gapTarget S := by
      rw [← hG_eq]
      exact hGmem
    have hF1_ne_q : S.frob - 1 ≠ q := by omega
    have hF1_img : S.frob - 1 ∈ Img := by
      by_contra hnotimg
      have hmemdiff : S.frob - 1 ∈ gapTarget S \ Img :=
        Finset.mem_sdiff.mpr ⟨hF1_target, hnotimg⟩
      have hEqz : S.frob - 1 = z := by
        have := hmemdiff
        rw [hz] at this
        simpa using this
      exact hF1_ne_q (by rw [hEqz, ← hzq])
    dsimp [Img] at hF1_img
    rw [Finset.mem_image] at hF1_img
    obtain ⟨s, hsdom, hseq⟩ := hF1_img
    rw [gapDomain, Finset.mem_filter, Finset.mem_Icc] at hsdom
    obtain ⟨⟨hs1, hsF⟩, hsS⟩ := hsdom
    unfold gapMap at hseq
    have hs_eq_one : s = 1 := by omega
    have h1mem : (1 : ℕ) ∈ S := by
      rw [← hs_eq_one]
      exact hsS
    exact not_one_mem_of_genus_ge_two S hg h1mem
  have hFge2 : 2 ≤ S.frob := by omega
  have hF_eq_two : S.frob = 2 := by omega
  have hgen_eq_two : S.genus = 2 := by omega
  have hG_eq_one : secondGap S hg = 1 := by omega
  intro n
  constructor
  · intro hnS
    by_contra hnot
    have hnle2 : n ≤ 2 := by omega
    have hnpos : 1 ≤ n := by
      by_contra hz0
      have hn0 : n = 0 := by omega
      apply hnot
      left
      exact hn0
    have hn1or2 : n = 1 ∨ n = 2 := by omega
    rcases hn1or2 with hn1 | hn2
    · subst hn1
      exact secondGap_not_mem S hg (by simpa [hG_eq_one] using hnS)
    · subst hn2
      exact S.frob_not_mem (by simpa [hF_eq_two] using hnS)
  · rintro (rfl | h3)
    · exact S.zero_mem
    · by_contra hnotS
      have hle : n ≤ S.frob := S.le_frob hnotS
      omega

end FrobGapPaper

namespace FrobGapPaper
open NumericalSemigroup

lemma mod_two_two_mul_add_one (i : ℕ) : (2 * i + 1) % 2 = 1 := by
  have h : 2 * i + 1 = 1 + 2 * i := by omega
  rw [h, Nat.add_mul_mod_self_left]

lemma genTwo_not_mem_iff (k n : ℕ) :
    n ∉ genTwo k ↔ n % 2 = 1 ∧ n < 2 * k + 1 := by
  constructor
  · intro hnot
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · exact False.elim (hnot (Or.inl h0))
    · refine ⟨h1, ?_⟩
      by_contra hge
      exact hnot (Or.inr ⟨by omega, h1⟩)
  · intro h
    rcases h with ⟨hmod, hlt⟩
    intro hmem
    rcases hmem with h0 | ⟨hge, _⟩
    · omega
    · omega

/-- The parity description `genTwo k` is exactly the additive monoid generated
by `2` and `2*k+1`. -/
lemma mem_add_generated_two_iff (k n : ℕ) :
    (∃ a b : ℕ, n = 2 * a + (2 * k + 1) * b) ↔ n ∈ genTwo k := by
  classical
  set f := 2 * k + 1
  have hfmod : f % 2 = 1 := mod_two_two_mul_add_one k
  constructor
  · rintro ⟨a, b, hn⟩
    rw [genTwo]
    change n % 2 = 0 ∨ (f ≤ n ∧ n % 2 = 1)
    have hbdiv := Nat.div_add_mod b 2
    rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1
    · set q : ℕ := b / 2
      have hb_eq : b = 2 * q := by omega
      have hn2 : n = 2 * (a + f * q) := by
        rw [hn, hb_eq]
        ring
      left
      rw [hn2]
      exact Nat.mod_eq_zero_of_dvd ⟨a + f * q, rfl⟩
    · set q : ℕ := b / 2
      have hb_eq : b = 2 * q + 1 := by omega
      have hn2 : n = f + 2 * (a + f * q) := by
        rw [hn, hb_eq]
        ring
      right
      constructor
      · omega
      · rw [hn2, Nat.add_mul_mod_self_left]
        exact hfmod
  · intro hnG
    rcases hnG with h0 | ⟨hge, h1⟩
    · have hnrep : n = 2 * (n / 2) := by
        have h := Nat.div_add_mod n 2
        rw [h0] at h
        omega
      refine ⟨n / 2, 0, ?_⟩
      omega
    · have hnrep : n = 2 * (n / 2) + 1 := by
        have h := Nat.div_add_mod n 2
        rw [h1] at h
        omega
      have hk_le : k ≤ n / 2 := by omega
      refine ⟨n / 2 - k, 1, ?_⟩
      dsimp [f] at *
      omega

lemma isTwoFamily_genus (S : NS) {k : ℕ} (_hk : 1 ≤ k)
    (hS : ∀ n : ℕ, n ∈ S ↔ n ∈ genTwo k) :
    S.genus = k := by
  classical
  have hgaps : S.gapsFinset =
      (Finset.range k).image (fun i : ℕ => 2 * i + 1) := by
    ext n
    rw [S.mem_gapsFinset]
    constructor
    · intro hnnotS
      have hnnotG : n ∉ genTwo k := by
        intro hg
        exact hnnotS ((hS n).2 hg)
      rw [genTwo_not_mem_iff] at hnnotG
      obtain ⟨hmod, hlt⟩ := hnnotG
      have hrep : n = 2 * (n / 2) + 1 := by
        have h := Nat.div_add_mod n 2
        rw [hmod] at h
        omega
      refine Finset.mem_image.mpr ⟨n / 2, Finset.mem_range.mpr ?_, ?_⟩
      · omega
      · omega
    · intro hnimg
      rw [Finset.mem_image] at hnimg
      obtain ⟨i, hi, rfl⟩ := hnimg
      have hi_lt : i < k := Finset.mem_range.mp hi
      have hmod : (2 * i + 1) % 2 = 1 := mod_two_two_mul_add_one i
      have hnotG : 2 * i + 1 ∉ genTwo k := by
        rw [genTwo_not_mem_iff]
        exact ⟨hmod, by omega⟩
      intro hmemS
      exact hnotG ((hS (2 * i + 1)).1 hmemS)
  have hinj : Set.InjOn (fun i : ℕ => 2 * i + 1) (↑(Finset.range k)) := by
    intro a ha b hb h
    dsimp at h
    omega
  unfold NS.genus
  rw [hgaps, Finset.card_image_of_injOn hinj, Finset.card_range]

lemma isTwoFamily_frob (S : NS) {k : ℕ} (hk : 1 ≤ k)
    (hS : ∀ n : ℕ, n ∈ S ↔ n ∈ genTwo k) :
    S.frob = 2 * k - 1 := by
  classical
  have hnotS_iff : ∀ n : ℕ, n ∉ S ↔ n % 2 = 1 ∧ n < 2 * k + 1 := by
    intro n
    rw [hS n]
    exact genTwo_not_mem_iff k n
  have hval_notS : 2 * k - 1 ∉ S := by
    rw [hnotS_iff]
    have hval : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
    rw [hval, mod_two_two_mul_add_one]
    omega
  have hle_frob : 2 * k - 1 ≤ S.frob := S.le_frob hval_notS
  have hfrob_notS := S.frob_not_mem
  rw [hnotS_iff] at hfrob_notS
  obtain ⟨hmod, hlt⟩ := hfrob_notS
  have hrep : S.frob = 2 * (S.frob / 2) + 1 := by
    have h := Nat.div_add_mod S.frob 2
    rw [hmod] at h
    omega
  omega

lemma isTwoFamily_secondGap (S : NS) (hg : 2 ≤ S.genus) {k : ℕ}
    (hk : 2 ≤ k) (hS : ∀ n : ℕ, n ∈ S ↔ n ∈ genTwo k) :
    secondGap S hg = 2 * k - 3 := by
  classical
  have hnotS_iff : ∀ n : ℕ, n ∉ S ↔ n % 2 = 1 ∧ n < 2 * k + 1 := by
    intro n
    rw [hS n]
    exact genTwo_not_mem_iff k n
  have hF := isTwoFamily_frob S (by omega) hS
  have hval_notS : 2 * k - 3 ∉ S := by
    rw [hnotS_iff]
    have hval : 2 * k - 3 = 2 * (k - 2) + 1 := by omega
    rw [hval, mod_two_two_mul_add_one]
    omega
  have hval_neF : 2 * k - 3 ≠ S.frob := by omega
  have hval_gap : 2 * k - 3 ∈ S.gapsFinset := (S.mem_gapsFinset).2 hval_notS
  have hupper : ∀ q ∈ gapTarget S, q ≤ 2 * k - 3 := by
    intro q hq
    rw [gapTarget, Finset.mem_erase] at hq
    obtain ⟨hqneF, hqgap⟩ := hq
    have hqnotS : q ∉ S := (S.mem_gapsFinset).1 hqgap
    rw [hnotS_iff] at hqnotS
    obtain ⟨hmod, hlt⟩ := hqnotS
    have hrep : q = 2 * (q / 2) + 1 := by
      have h := Nat.div_add_mod q 2
      rw [hmod] at h
      omega
    have hqleF : q ≤ S.frob := S.le_frob ((S.mem_gapsFinset).1 hqgap)
    have hq_lt_F : q < S.frob := by omega
    rw [hF] at hq_lt_F
    omega
  have hle1 : secondGap S hg ≤ 2 * k - 3 := by
    apply hupper
    simpa [gapTarget] using secondGap_mem_erase S hg
  have hle2 : 2 * k - 3 ≤ secondGap S hg :=
    le_secondGap_of_gap (S := S) (hg := hg) hval_gap hval_neF
  exact le_antisymm hle1 hle2

end FrobGapPaper

namespace FrobGapPaper
open NumericalSemigroup

lemma is345_gaps (S : NS) (h345 : Is345 S) :
    S.gapsFinset = ({1, 2} : Finset ℕ) := by
  classical
  ext q
  rw [S.mem_gapsFinset]
  constructor
  · intro hqnotS
    have hnot : ¬ (q = 0 ∨ 3 ≤ q) := by
      intro hq
      exact hqnotS ((h345 q).2 hq)
    rw [Finset.mem_insert, Finset.mem_singleton]
    omega
  · intro hqmem
    rw [Finset.mem_insert, Finset.mem_singleton] at hqmem
    rcases hqmem with rfl | rfl
    · intro h1mem
      have h := (h345 1).1 h1mem
      omega
    · intro h2mem
      have h := (h345 2).1 h2mem
      omega

lemma is345_genus (S : NS) (h345 : Is345 S) : S.genus = 2 := by
  unfold NS.genus
  rw [is345_gaps S h345]
  norm_num

lemma is345_frob (S : NS) (h345 : Is345 S) : S.frob = 2 := by
  have h2notS : 2 ∉ S := by
    intro hmem
    have := (h345 2).1 hmem
    omega
  have hle : 2 ≤ S.frob := S.le_frob h2notS
  have hFnotS := S.frob_not_mem
  have hFnot : ¬ (S.frob = 0 ∨ 3 ≤ S.frob) := by
    intro h
    exact hFnotS ((h345 S.frob).2 h)
  omega

lemma is345_secondGap (S : NS) (hg : 2 ≤ S.genus) (h345 : Is345 S) :
    secondGap S hg = 1 := by
  classical
  have hgaps := is345_gaps S h345
  have hF := is345_frob S h345
  have h1gap : 1 ∈ S.gapsFinset := by
    rw [hgaps]
    simp
  have h1neF : 1 ≠ S.frob := by omega
  have hmem1 : 1 ∈ gapTarget S := by
    rw [gapTarget, Finset.mem_erase]
    exact ⟨h1neF, h1gap⟩
  have hupper : ∀ q ∈ gapTarget S, q ≤ 1 := by
    intro q hq
    rw [gapTarget, Finset.mem_erase] at hq
    obtain ⟨hqne, hqgap⟩ := hq
    have hqmem : q ∈ ({1, 2} : Finset ℕ) := by
      rw [← hgaps]
      exact hqgap
    rw [Finset.mem_insert, Finset.mem_singleton] at hqmem
    omega
  have hle1 : secondGap S hg ≤ 1 := by
    apply hupper
    simpa [gapTarget] using secondGap_mem_erase S hg
  have hle2 : 1 ≤ secondGap S hg :=
    le_secondGap_of_gap (S := S) (hg := hg) h1gap h1neF
  omega

lemma wilf_zero_of_Is345 (S : NS) (hg : 2 ≤ S.genus) (h345 : Is345 S) :
    semimodGapWilf S (frobGapSemimodule S)
      (zero_mem_frobGapSemimodule S) = 0 := by
  have hformula := frobGap_wilf_formula S hg
  have hG := is345_secondGap S hg h345
  have hgen := is345_genus S h345
  rw [hformula, hG, hgen]
  norm_num

lemma wilf_zero_of_IsTwoFamily (S : NS) (hg : 2 ≤ S.genus)
    (hfam : IsTwoFamily S) :
    semimodGapWilf S (frobGapSemimodule S)
      (zero_mem_frobGapSemimodule S) = 0 := by
  obtain ⟨k, hk1, hS⟩ := hfam
  have hgen := isTwoFamily_genus S hk1 hS
  have hk2 : 2 ≤ k := by omega
  have hG := isTwoFamily_secondGap S hg hk2 hS
  have hformula := frobGap_wilf_formula S hg
  rw [hformula, hG, hgen]
  have hk3 : 3 ≤ 2 * k := by omega
  have hcast : ((2 * k - 3 : ℕ) : ℤ) = 2 * (k : ℤ) - 3 := by
    rw [Nat.cast_sub hk3]
    push_cast
    ring
  rw [hcast]
  ring

end FrobGapPaper

namespace FrobGapPaper
open NumericalSemigroup

lemma mult_ge_two (S : NS) : 2 ≤ S.mult := by
  have hpos : 0 < S.mult := S.mult_pos
  have hne1 : S.mult ≠ 1 := by
    intro hm
    have h1S : (1 : ℕ) ∈ S := by simpa [hm] using S.mult_mem
    have hall := one_mem_all_mem S h1S
    obtain ⟨x, hx⟩ := S.gapsFinset_nonempty
    exact (S.mem_gapsFinset).1 hx (hall x)
  omega

lemma frobGap_wilf_nonpos (S : NS) (hg : 2 ≤ S.genus) :
    semimodGapWilf S (frobGapSemimodule S)
      (zero_mem_frobGapSemimodule S) ≤ 0 := by
  have hformula := frobGap_wilf_formula S hg
  have hbound : secondGap S hg + 3 ≤ 2 * S.genus := by
    have hFle := frob_le_two_genus_sub_one S
    have hGlt := secondGap_lt_frob S hg
    by_cases hsym : S.frob + 1 = 2 * S.genus
    · have hG_eq := secondGap_eq_frob_sub_mult_of_symmetric S hg hsym
      have hm2 := mult_ge_two S
      have hmF := mult_le_frob_of_symmetric S hg hsym
      omega
    · omega
  rw [hformula]
  have hcast : ((secondGap S hg : ℤ) + 3 - 2 * (S.genus : ℤ)) =
      ((secondGap S hg + 3 : ℕ) : ℤ) - 2 * (S.genus : ℤ) := by
    push_cast
    ring
  rw [hcast]
  have hleInt : ((secondGap S hg + 3 : ℕ) : ℤ) ≤ 2 * (S.genus : ℤ) := by
    have h : ((secondGap S hg + 3 : ℕ) : ℤ) ≤ ((2 * S.genus : ℕ) : ℤ) := by
      exact_mod_cast hbound
    simpa using h
  omega

theorem frobenius_gap_wilf_eq_zero_iff (S : NS) (hg : 2 ≤ S.genus) :
    semimodGapWilf S (frobGapSemimodule S)
      (zero_mem_frobGapSemimodule S) = 0 ↔
      IsTwoFamily S ∨ Is345 S := by
  constructor
  · intro hW0
    have hformula := frobGap_wilf_formula S hg
    have hGnat : secondGap S hg + 3 = 2 * S.genus := by
      have hlin : (secondGap S hg : ℤ) + 3 - 2 * (S.genus : ℤ) = 0 := by
        rw [← hformula]
        exact hW0
      have hcast : ((secondGap S hg + 3 : ℕ) : ℤ) - 2 * (S.genus : ℤ) = 0 := by
        have hc : ((secondGap S hg : ℤ) + 3 - 2 * (S.genus : ℤ)) =
            ((secondGap S hg + 3 : ℕ) : ℤ) - 2 * (S.genus : ℤ) := by
          push_cast
          ring
        rw [hc] at hlin
        exact hlin
      have hEq : ((secondGap S hg + 3 : ℕ) : ℤ) = ((2 * S.genus : ℕ) : ℤ) := by
        push_cast at hcast ⊢
        omega
      exact_mod_cast hEq
    have hFle := frob_le_two_genus_sub_one S
    have hGlt := secondGap_lt_frob S hg
    by_cases hsym : S.frob + 1 = 2 * S.genus
    · left
      have hG_eq := secondGap_eq_frob_sub_mult_of_symmetric S hg hsym
      have hmF := mult_le_frob_of_symmetric S hg hsym
      have hm_two : S.mult = 2 := by omega
      exact mult_two_isTwoFamily S hm_two
    · right
      have hF_eq : S.frob + 2 = 2 * S.genus := by omega
      have hG_eq : secondGap S hg + 1 = S.frob := by omega
      exact is345_of_frob_eq_two_genus_sub_two S hg hF_eq hG_eq
  · intro h
    rcases h with hfam | h345
    · exact wilf_zero_of_IsTwoFamily S hg hfam
    · exact wilf_zero_of_Is345 S hg h345

/-- Paper 28, Theorem `thm:frobeniusgap` (with `W(F) = 2 δ(Δ_F) - c(Δ_F)`). -/
theorem frobenius_gap_theorem (S : NS) (hg : 2 ≤ S.genus) :
    semimodConductor S (frobGapSemimodule S)
        (zero_mem_frobGapSemimodule S) = secondGap S hg + 1 ∧
    semimodLength S (frobGapSemimodule S)
        (zero_mem_frobGapSemimodule S) =
        secondGap S hg + 2 - S.genus ∧
    semimodGapWilf S (frobGapSemimodule S)
        (zero_mem_frobGapSemimodule S) =
        (secondGap S hg : ℤ) + 3 - 2 * (S.genus : ℤ) ∧
    semimodGapWilf S (frobGapSemimodule S)
        (zero_mem_frobGapSemimodule S) ≤ 0 ∧
    (semimodGapWilf S (frobGapSemimodule S)
        (zero_mem_frobGapSemimodule S) = 0 ↔
        IsTwoFamily S ∨ Is345 S) :=
  ⟨frobGap_conductor S hg, frobGap_length S hg,
    frobGap_wilf_formula S hg, frobGap_wilf_nonpos S hg,
    frobenius_gap_wilf_eq_zero_iff S hg⟩

end FrobGapPaper
