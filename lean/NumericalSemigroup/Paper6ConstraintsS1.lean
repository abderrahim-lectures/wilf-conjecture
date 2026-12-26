import NumericalSemigroup.Paper6Constraints

/-!
# Paper 6, Section 6: `lem:s1` (level-1 shift capacity)

Builds on `Paper6Constraints` (sumsets, multiset counts, `lem:ckpm`).
Formalizes Lemma `lem:s1` at arbitrary depth `q`.
-/

open scoped BigOperators
open NumericalSemigroup Section5 Depth5Gen Depth5Bands
open NumericalSemigroup.GeneralProfileBands
open NumericalSemigroup.Paper6Constraints

namespace NumericalSemigroup.Paper6Constraints

noncomputable section

/-- `h`-fold sumset of `B` added to `A`. -/
def addCopies (A B : Finset ℕ) : ℕ → Finset ℕ
  | 0 => A
  | h + 1 => sumset (addCopies A B h) B

/-- Membership in `addCopies A B h`. -/
lemma mem_addCopies {A B : Finset ℕ} :
    ∀ {h x : ℕ}, x ∈ addCopies A B h ↔
      ∃ a ∈ A, ∃ f : Fin h → ℕ, (∀ i, f i ∈ B) ∧ a + ∑ i, f i = x := by
  intro h
  induction h with
  | zero =>
      intro x
      simp only [addCopies]
      constructor
      · intro hx
        refine ⟨x, hx, fun i => i.elim0, ?_, ?_⟩
        · intro i; exact i.elim0
        · simp
      · rintro ⟨a, ha, f, -, hsum⟩
        have hzero : ∑ i : Fin 0, f i = 0 := by simp
        rw [hzero, Nat.add_zero] at hsum
        rwa [← hsum]
  | succ h ih =>
      intro x
      simp only [addCopies]
      rw [mem_sumset]
      constructor
      · rintro ⟨y, hy, b, hb, rfl⟩
        rw [ih] at hy
        rcases hy with ⟨a, ha, f, hf, hsum⟩
        refine ⟨a, ha, Fin.cons b f, ?_, ?_⟩
        · intro i
          refine Fin.cases ?_ ?_ i
          · exact hb
          · intro j; exact hf j
        · rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          omega
      · rintro ⟨a, ha, f, hf, hsum⟩
        refine ⟨a + ∑ i : Fin h, f i.succ, ?_, f 0, hf 0, ?_⟩
        · rw [ih]
          exact ⟨a, ha, fun i => f i.succ, fun i => hf i.succ, rfl⟩
        · rw [Fin.sum_univ_succ] at hsum
          omega

/-- `addCopies A B h` is nonempty when `A` and `B` are. -/
lemma addCopies_nonempty (A B : Finset ℕ) (hA : A.Nonempty) (hB : B.Nonempty) :
    ∀ h : ℕ, (addCopies A B h).Nonempty := by
  classical
  intro h
  rcases hA with ⟨a, ha⟩
  rcases hB with ⟨b, hb⟩
  exact ⟨a + ∑ _ : Fin h, b,
    (mem_addCopies (A := A) (B := B) (h := h) (x := a + ∑ _ : Fin h, b)).2
      ⟨a, ha, fun _ => b, fun _ => hb, rfl⟩⟩

/-- Cardinality lower bound for repeated `B`-shifts:
`|A + hB| ≥ |A| + h|B| - h`. -/
lemma card_addCopies_ge (A B : Finset ℕ) (hA : A.Nonempty) (hB : B.Nonempty) :
    ∀ h : ℕ, A.card + h * B.card ≤ (addCopies A B h).card + h := by
  intro h
  induction h with
  | zero => simp [addCopies]
  | succ h ih =>
      have hM : (addCopies A B h).Nonempty := addCopies_nonempty A B hA hB h
      have hbin := card_add_ge (addCopies A B h) B hM hB
      simp only [addCopies]
      rw [show (h + 1) * B.card = h * B.card + B.card by ring]
      omega

/-- `addCopies A B h` stays inside the exact sumset if `A ⊆ sumExact (Bset S) r`
and `B ⊆ Bset S`. -/
lemma addCopies_subset_sumExact {S : NS} {A B : Finset ℕ} {r h : ℕ}
    (hA : A ⊆ sumExact (Bset S) r) (hB : B ⊆ Bset S) :
    addCopies A B h ⊆ sumExact (Bset S) (r + h) := by
  intro x hx
  rw [mem_addCopies] at hx
  rcases hx with ⟨a, ha, f, hf, rfl⟩
  have hsum : ∑ i : Fin h, f i ∈ sumExact (Bset S) h := by
    have hh := sumExact_finset_sum_mem (B := Bset S) (k := h)
      (r := fun _ : Fin h => 1) (y := f)
      (fun i => mem_sumExact_one.mpr (hB (hf i)))
    simpa using hh
  exact sumExact_add_mem (hA ha) hsum

/-- A level-1 stratum of type `A_{1,1}` is exactly `Xlevel 1` (given `q ≥ 2`). -/
lemma stratumA_one_one_eq_Xlevel_one (S : NS) (hq : 2 ≤ S.q) :
    stratumA S 1 1 = S.Xlevel 1 := by
  ext x
  rw [mem_gStratum]
  constructor
  · rintro ⟨hx, hex, -⟩
    have hxn : x ∈ sumExact S.Pleft 1 := hex
    rw [mem_sumExact_one] at hxn
    have hxlevel : x ∈ Depth5Bands.aperyLevel S 1 := hx
    unfold Depth5Bands.aperyLevel at hxlevel
    rw [if_neg (by omega : (1 : ℕ) ≠ S.q)] at hxlevel
    exact hxlevel
  · intro hx
    refine ⟨?_, ?_, Or.inr ?_⟩
    · unfold Depth5Bands.aperyLevel
      rw [if_neg (by omega : (1 : ℕ) ≠ S.q)]
      exact hx
    · exact mem_sumExact_one.mpr (Xlevel_one_subset_Pleft (S := S) hq hx)
    · intro h0
      have hz : x = 0 := mem_sumLe_zero.mp h0
      subst hz
      exact absurd (Xlevel_pos (by omega) hx) (by omega)

/-- Every element of `A_{1,1}` is at least `m+1` and lies below `2m - ρ`. -/
lemma stratumA_one_one_bounds (S : NS) (hq : 2 ≤ S.q) {y : ℕ}
    (hy : y ∈ stratumA S 1 1) :
    S.mult + 1 ≤ y ∧ y < 2 * S.mult - S.rho := by
  have hX : y ∈ S.Xlevel 1 := by
    rw [← stratumA_one_one_eq_Xlevel_one S hq]
    exact hy
  have hyne : y ≠ S.mult := by
    intro h
    subst h
    exact mult_not_mem_Xlevel_one S hX
  have hge : S.mult ≤ y := Xlevel_ge_mult (by omega) hX
  have hlev := ((S.mem_Xlevel).1 hX).2
  refine ⟨by omega, ?_⟩
  have hupper := hlev.2
  simpa using hupper

/-- Paper 6, Lemma `lem:s1` (level-1 shift capacity). -/
theorem lem_s1 (S : NS) {u r h : ℕ}
    (hu1 : 1 ≤ u) (hr : 1 ≤ r) (hh : 1 ≤ h) (hhr : h ≤ S.q - r)
    (hγ : 0 < S.p 1 - 1)
    (hne : (stratumA S u r).Nonempty) :
    let t := r + h
    (stratumA S u r).card + h * (S.p 1 - 1) - h +
        ∑ j ∈ (Finset.Icc t S.q).filter
          (fun j => ¬ (u + h ≤ j ∧ j ≤ u + 2 * h)), betaA S j t ≤
      BandCount S t := by
  classical
  intro t
  have htq : r + h ≤ S.q := by omega
  have hq : 2 ≤ S.q := by omega
  have ht : 1 ≤ t := by omega
  let B1 : Finset ℕ := stratumA S 1 1
  have hB1card : B1.card = S.p 1 - 1 := gbeta_one_one (S := S) hq
  have hB1ne : B1.Nonempty := by
    rw [← Finset.card_pos, hB1card]
    exact hγ
  have hB1subsetB : B1 ⊆ Bset S := by
    intro y hy
    have hyX : y ∈ S.Xlevel 1 := by
      rw [← stratumA_one_one_eq_Xlevel_one S hq]
      exact hy
    have hyP : y ∈ S.Pleft := Xlevel_one_subset_Pleft (S := S) hq hyX
    have hynem : y ≠ S.mult := by
      intro heq
      rw [heq] at hyX
      exact mult_not_mem_Xlevel_one S hyX
    exact Finset.mem_erase.mpr ⟨hynem, hyP⟩
  let A : Finset ℕ := stratumA S u r
  let Aadd : Finset ℕ := addCopies A B1 h
  -- level bounds on `u`
  have huq : u ≤ S.q := by
    rcases hne with ⟨x, hx⟩
    exact (stratumA_level_bounds hr hx).2
  -- `Aadd` lies in the exact `t`-sumset of `Bset`
  have hAsubExact : A ⊆ sumExact (Bset S) r :=
    fun x hx => stratumA_mem_sumExact_Bset hr hx
  have hAaddExact : Aadd ⊆ sumExact (Bset S) t := by
    have h := addCopies_subset_sumExact (S := S) (A := A) (B := B1) (r := r) (h := h)
      hAsubExact hB1subsetB
    exact h
  -- every element of `Aadd` has level in `[u+h, u+2h]`
  have hWindow : ∀ x ∈ Aadd, ∀ j, S.inLevel j x → u + h ≤ j ∧ j ≤ u + 2 * h := by
    intro x hx j hlev
    rw [mem_addCopies] at hx
    rcases hx with ⟨a, ha, f, hf, rfl⟩
    have halev := stratumA_inLevel ha
    have haInt := (inLevel_iff_add (S := S) hu1).1 halev
    have hfInt : ∀ i : Fin h, S.mult + 1 ≤ f i ∧ f i + S.rho < 2 * S.mult := by
      intro i
      have hbi := stratumA_one_one_bounds S hq (hf i)
      have hflev := (inLevel_iff_add (S := S) (by norm_num : (1 : ℕ) ≤ 1)).1
        (stratumA_inLevel (hf i))
      refine ⟨hbi.1, ?_⟩
      have := hflev.2
      simpa using this
    -- positivity / level ≥ 1
    have hxge : S.mult ≤ a + ∑ i : Fin h, f i := by
      have hfge : ∀ i : Fin h, S.mult ≤ f i := fun i => by
        have := (hfInt i).1; omega
      have hsumge : ∑ i : Fin h, S.mult ≤ ∑ i : Fin h, f i :=
        Finset.sum_le_sum (fun i _ => hfge i)
      have h1 : S.mult ≤ ∑ i : Fin h, S.mult := by
        have hsumc : ∑ i : Fin h, S.mult = h * S.mult := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        rw [hsumc]
        simpa using Nat.mul_le_mul_right S.mult hh
      have hage : S.mult ≤ a := by
        have h := stratumA_ge hr ha
        have : S.mult ≤ r * S.mult := by simpa using Nat.mul_le_mul_right S.mult hr
        omega
      omega
    have hj1 : 1 ≤ j := inLevel_pos_of_ge_mult hxge hlev
    have hj := (inLevel_iff_add (S := S) hj1).1 hlev
    -- integer inequalities on `x + ρ = a + ∑ f + ρ`
    have hm0 : (0 : ℤ) ≤ S.mult := by exact_mod_cast Nat.zero_le _
    have hh1z : (1 : ℤ) ≤ (h : ℤ) := by exact_mod_cast hh
    have hlow : ((u + h : ℕ) : ℤ) * S.mult ≤
        (a : ℤ) + (∑ i : Fin h, (f i : ℤ)) + S.rho := by
      have haLow : (u : ℤ) * S.mult ≤ (a : ℤ) + S.rho := by exact_mod_cast haInt.1
      have hfLow : ∀ i : Fin h, ((S.mult + 1 : ℕ) : ℤ) ≤ f i := by
        intro i; exact_mod_cast (hfInt i).1
      have hsumLow : (h : ℤ) * ((S.mult + 1 : ℕ) : ℤ) ≤
          ∑ i : Fin h, (f i : ℤ) := by
        have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin h)))
          (fun i _ => hfLow i)
        simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using h1
      push_cast at hsumLow
      have : (a : ℤ) + (∑ i : Fin h, (f i : ℤ)) + S.rho =
          ((a : ℤ) + S.rho) + ∑ i : Fin h, (f i : ℤ) := by ring
      rw [this]
      have h2 : ((u + h : ℕ) : ℤ) * S.mult =
          (u : ℤ) * S.mult + (h : ℤ) * S.mult := by push_cast; ring
      have hh1 : (1 : ℤ) ≤ (h : ℤ) := by exact_mod_cast hh
      nlinarith only [haLow, hsumLow, h2, hm0, hh1z]
    have hup : (a : ℤ) + (∑ i : Fin h, (f i : ℤ)) + S.rho <
        ((u + 2 * h + 1 : ℕ) : ℤ) * S.mult := by
      have haUp : (a : ℤ) + S.rho < ((u + 1 : ℕ) : ℤ) * S.mult := by
        exact_mod_cast haInt.2
      have hfUp : ∀ i : Fin h, (f i : ℤ) + S.rho < (2 : ℤ) * S.mult := by
        intro i
        have := (hfInt i).2
        exact_mod_cast this
      have hsumUp : ∑ i : Fin h, ((f i : ℤ) + S.rho) <
          ∑ _i : Fin h, (2 : ℤ) * S.mult := by
        apply Finset.sum_lt_sum_of_nonempty
        · exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        · intro i _; exact hfUp i
      have hsumUp' : ∑ i : Fin h, (f i : ℤ) + (h : ℤ) * S.rho <
          (h : ℤ) * ((2 : ℤ) * S.mult) := by
        have h1 : ∑ i : Fin h, ((f i : ℤ) + S.rho) =
            (∑ i : Fin h, (f i : ℤ)) + (h : ℤ) * S.rho := by
          rw [Finset.sum_add_distrib]
          congr 1
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        have h2 : ∑ _i : Fin h, ((2 : ℤ) * S.mult) =
            (h : ℤ) * ((2 : ℤ) * S.mult) := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        rw [h1, h2] at hsumUp
        exact hsumUp
      have hmulpos : (0 : ℤ) ≤ (h : ℤ) * S.rho :=
        mul_nonneg (by exact_mod_cast Nat.zero_le h) (by exact_mod_cast Nat.zero_le S.rho)
      have heq : (a : ℤ) + (∑ i : Fin h, (f i : ℤ)) + S.rho =
          ((a : ℤ) + S.rho) + ((∑ i : Fin h, (f i : ℤ)) + (h : ℤ) * S.rho) -
            (h : ℤ) * S.rho := by ring
      rw [heq]
      have hcast : ((u + 2 * h + 1 : ℕ) : ℤ) * S.mult =
          ((u : ℤ) + 1) * S.mult + (h : ℤ) * ((2 : ℤ) * S.mult) := by
        push_cast; ring
      push_cast at haUp hsumUp' hcast ⊢
      nlinarith only [haUp, hsumUp', hmulpos, hcast, hm0]
    have hxcast : (a : ℤ) + (∑ i : Fin h, (f i : ℤ)) + S.rho =
        ((a + ∑ i : Fin h, f i : ℕ) : ℤ) + S.rho := by push_cast; ring
    rw [hxcast] at hlow hup
    have hjm : (j : ℤ) * S.mult ≤
        ((a + ∑ i : Fin h, f i : ℕ) : ℤ) + S.rho := by exact_mod_cast hj.1
    have hjup : ((a + ∑ i : Fin h, f i : ℕ) : ℤ) + S.rho <
        ((j + 1 : ℕ) : ℤ) * S.mult := by exact_mod_cast hj.2
    have hmpos : (0 : ℤ) < S.mult := by exact_mod_cast S.mult_pos
    have hlow' := hlow
    have hjup' := hjup
    have hup' := hup
    have hjm' := hjm
    push_cast at hlow' hjup' hup' hjm'
    constructor
    · by_contra hlt
      have hstep : (j : ℤ) + 1 ≤ (u : ℤ) + (h : ℤ) := by
        have : j + 1 ≤ u + h := by omega
        exact_mod_cast this
      have hmul := mul_le_mul_of_nonneg_right hstep (le_of_lt hmpos)
      nlinarith only [hlow', hjup', hmul]
    · by_contra hgt
      have hstep0 : ((u + 2 * h + 1 : ℕ) : ℤ) ≤ (j : ℤ) := by
        have : u + 2 * h + 1 ≤ j := by omega
        exact_mod_cast this
      have hstep : (u : ℤ) + 2 * (h : ℤ) + 1 ≤ (j : ℤ) := by
        push_cast at hstep0
        exact hstep0
      have hmul : ((u : ℤ) + 2 * (h : ℤ) + 1) * S.mult ≤ (j : ℤ) * S.mult :=
        mul_le_mul_of_nonneg_right hstep (le_of_lt hmpos)
      nlinarith only [hup', hjm', hmul]
  -- cardinality lower bound
  have hcardAadd : A.card + h * B1.card ≤ Aadd.card + h :=
    card_addCopies_ge A B1 hne hB1ne h
  rw [hB1card] at hcardAadd
  -- second part: union with excluded strata
  let J : Finset ℕ := (Finset.Icc t S.q).filter
    (fun j => ¬ (u + h ≤ j ∧ j ≤ u + 2 * h))
  let Tset : Finset ℕ := J.biUnion (fun j => stratumA S j t)
  have hdisj : Disjoint Aadd Tset := by
    rw [Finset.disjoint_left]
    intro x hxA hxT
    rw [Finset.mem_biUnion] at hxT
    rcases hxT with ⟨j, hjJ, hxj⟩
    have hlevj := stratumA_inLevel hxj
    have hjwin := hWindow x hxA j hlevj
    exact (Finset.mem_filter.mp hjJ).2 hjwin
  have hcardT : Tset.card = ∑ j ∈ J, betaA S j t := by
    change (J.biUnion (fun j => stratumA S j t)).card = ∑ j ∈ J, betaA S j t
    rw [Finset.card_biUnion (by
      intro i hi j hj hij
      exact gStratum_disjoint_level hij)]
    rfl
  have hTsumExact : ∀ x ∈ Tset, x ∈ sumExact (Bset S) t := by
    intro x hx
    rw [Finset.mem_biUnion] at hx
    rcases hx with ⟨j, -, hxj⟩
    exact stratumA_mem_sumExact_Bset ht hxj
  -- default multiset and injection into `(Bset S).sym t`
  have hBne : (Bset S).Nonempty := hB1ne.mono hB1subsetB
  have hsymne : ((Bset S).sym t).Nonempty := hBne.sym t
  have hsymne' : Nonempty (Sym ℕ t) := by
    rcases hsymne with ⟨μ, hμ⟩
    exact ⟨μ⟩
  let default : Sym ℕ t := Classical.choice hsymne'
  have hUnionExact : ∀ x ∈ Aadd ∪ Tset, x ∈ sumExact (Bset S) t := by
    intro x hx
    rw [Finset.mem_union] at hx
    rcases hx with hx | hx
    · exact hAaddExact hx
    · exact hTsumExact x hx
  let F : ℕ → Sym ℕ t := fun x =>
    if hx : x ∈ Aadd ∪ Tset then
      Classical.choose (exists_sym_rep (hUnionExact x hx))
    else default
  have hFmem : ∀ x ∈ Aadd ∪ Tset, F x ∈ (Bset S).sym t := by
    intro x hx
    simp only [F, dif_pos hx]
    exact (Classical.choose_spec (exists_sym_rep (hUnionExact x hx))).1
  have hFsum : ∀ x ∈ Aadd ∪ Tset, symSum (F x) = x := by
    intro x hx
    simp only [F, dif_pos hx]
    exact (Classical.choose_spec (exists_sym_rep (hUnionExact x hx))).2
  have hFinj : Set.InjOn F ↑(Aadd ∪ Tset) := by
    intro x hx y hy hxy
    have hxsum := hFsum x hx
    have hysum := hFsum y hy
    rw [← hxsum, ← hysum, hxy]
  have hmap : Set.MapsTo F ↑(Aadd ∪ Tset) ↑((Bset S).sym t) := hFmem
  have hcard_le : (Aadd ∪ Tset).card ≤ ((Bset S).sym t).card :=
    Finset.card_le_card_of_injOn F hmap hFinj
  have hcard_union : (Aadd ∪ Tset).card = Aadd.card + Tset.card :=
    Finset.card_union_of_disjoint hdisj
  have hcard_sym : ((Bset S).sym t).card = BandCount S t := card_sym_Bset (S := S) hq t
  -- final arithmetic
  have hγ1 : 1 ≤ S.p 1 - 1 := hγ
  have hsub : (stratumA S u r).card + h * (S.p 1 - 1) - h ≤ Aadd.card := by
    change A.card + h * (S.p 1 - 1) - h ≤ Aadd.card
    have hhmul : h ≤ h * (S.p 1 - 1) := by
      simpa using Nat.mul_le_mul_left h hγ1
    omega
  have hsum_le : (stratumA S u r).card + h * (S.p 1 - 1) - h +
      ∑ j ∈ J, betaA S j t ≤ Aadd.card + Tset.card := by
    rw [hcardT]
    change A.card + h * (S.p 1 - 1) - h + ∑ j ∈ J, betaA S j t ≤
      Aadd.card + ∑ j ∈ J, betaA S j t
    omega
  have hfin : Aadd.card + Tset.card ≤ BandCount S t := by
    rw [← hcard_union, ← hcard_sym]
    exact hcard_le
  exact le_trans hsum_le hfin

end

end NumericalSemigroup.Paper6Constraints

