import NumericalSemigroup.Q5Bands
import NumericalSemigroup.Depth5General
import NumericalSemigroup.Depth5GeneralP1Ge2

/-!
# Depth-five general profiles: band survivors for an arbitrary generator set

The depth-five concentrated development uses the generator set
`firstLevelPrims S = {m} ∪ X_1`.  For general profiles the relevant
generator set is `A = Pleft = P ∩ L`.  This file develops the band
survivor sets for a general `A ⊆ S` with all elements `≥ m`, proves the
band-Macaulay inequality for the degree-one survivors, and relates the
survivors to the exact-length strata `β_{j,r}` over `A`.
-/

namespace NumericalSemigroup
namespace Depth5Gen

open scoped BigOperators
open Section5
open ValueBand
open HilbertBand

noncomputable section

/-- Band survivor values for a general generator set `A`. -/
noncomputable def bandSurv (S : NS) (A : Finset ℕ) (w r : ℕ) : Finset ℕ := by
  classical
  exact (sumLe A r).filter (fun ν => ¬ Depth5Bands.bandBad S A w r ν)

lemma mem_bandSurv {S : NS} {A : Finset ℕ} {w r ν : ℕ} :
    ν ∈ bandSurv S A w r ↔
      ν ∈ sumLe A r ∧ ¬ Depth5Bands.bandBad S A w r ν := by
  classical
  unfold bandSurv
  simp

lemma bandSurv_zero (S : NS) (A : Finset ℕ) (w : ℕ) : bandSurv S A w 0 = {0} := by
  ext x
  rw [mem_bandSurv]
  constructor
  · rintro ⟨hx, -⟩
    exact Finset.mem_singleton.mpr (mem_sumLe_zero.mp hx)
  · intro hx
    have hx0 : x = 0 := Finset.mem_singleton.mp hx
    subst hx0
    refine ⟨mem_sumLe_zero.mpr rfl, ?_⟩
    intro hbad
    rcases hbad with ⟨h1, -⟩ | ⟨hm, -⟩ | ⟨h1, -, -⟩
    · omega
    · have := S.mult_pos; omega
    · omega

/-- Every positive-degree survivor is an exact sum of `r` elements of `A`. -/
lemma bandSurv_exact {S : NS} {A : Finset ℕ} {w r ν : ℕ} (hr : 1 ≤ r)
    (hν : ν ∈ bandSurv S A w r) : ν ∈ sumExact A r := by
  rw [mem_bandSurv] at hν
  rcases hν with ⟨hLe, hbad⟩
  rw [mem_sumLe] at hLe
  rcases hLe with ⟨s, hs, hνs⟩
  have hsr : s = r := by
    by_contra hne
    have hslt : s ≤ r - 1 := by omega
    exact hbad (Or.inl ⟨hr, mem_sumLe.mpr ⟨s, hslt, hνs⟩⟩)
  subst hsr
  exact hνs

lemma band_cut_eq (m rho w r : ℕ) (hrho : rho < m) (hw : 1 ≤ w) :
    r * m + (w - 1) * m + (m - rho) = (r + w) * m - rho := by
  have hwm : (w - 1) * m + m = w * m := by
    have h := Nat.add_mul (w - 1) 1 m
    rw [Nat.sub_add_cancel hw, one_mul] at h
    exact h.symm
  have hle : rho ≤ w * m := by
    have hm : m ≤ w * m := by
      calc m = 1 * m := (one_mul m).symm
        _ ≤ w * m := Nat.mul_le_mul_right m hw
    omega
  calc
    r * m + (w - 1) * m + (m - rho)
        = r * m + ((w - 1) * m + (m - rho)) := by rw [Nat.add_assoc]
    _ = r * m + ((w - 1) * m + m - rho) := by
          rw [Nat.add_sub_assoc (le_of_lt hrho)]
    _ = r * m + (w * m - rho) := by rw [hwm]
    _ = (r * m + w * m) - rho := by rw [Nat.add_sub_assoc hle]
    _ = (r + w) * m - rho := by rw [Nat.add_mul]

/-- Every positive-degree survivor is Apéry and lies strictly below the
band cut `(r+w)m - ρ`. -/
lemma bandSurv_apery {S : NS} {A : Finset ℕ} {w r ν : ℕ}
    (hA : ∀ a ∈ A, a ∈ S) (hAge : ∀ a ∈ A, S.mult ≤ a)
    (hw : 1 ≤ w) (hr : 1 ≤ r) (hν : ν ∈ bandSurv S A w r) :
    ν ∈ S.apery ∧ ν < (r + w) * S.mult - S.rho := by
  have hexact := bandSurv_exact (S := S) hr hν
  have hS : ν ∈ S := sumExact_subset_of_subset hA hexact
  have hbad := (mem_bandSurv.mp hν).2
  have hnotcut : ¬ (r * S.mult + (w - 1) * S.mult + (S.mult - S.rho) ≤ ν) := by
    intro hle
    exact hbad (Or.inr (Or.inr ⟨hr, hexact, hle⟩))
  have hlt : ν < (r + w) * S.mult - S.rho := by
    rw [← band_cut_eq S.mult S.rho w r S.rho_lt_mult hw]
    exact Nat.lt_of_not_le hnotcut
  have hnotap : ¬ (S.mult ≤ ν ∧ ν - S.mult ∈ S) := by
    intro hsub
    exact hbad (Or.inr (Or.inl hsub))
  have hap : S.IsApery ν := by
    refine ⟨hS, ?_⟩
    by_cases hltm : ν < S.mult
    · exact Or.inl hltm
    · right
      intro hsub
      exact hnotap ⟨by omega, hsub⟩
  exact ⟨(S.mem_apery).2 hap, hlt⟩


/-! ## Monomial enumeration of an arbitrary finite generator set -/

/-- Enumeration of a finset `A` by `Fin A.card`. -/
noncomputable def genF (A : Finset ℕ) : Fin A.card → ℕ :=
  fun i => (A.equivFin.symm i).1

lemma genF_mem (A : Finset ℕ) (i : Fin A.card) : genF A i ∈ A := by
  simp [genF]

lemma genF_surj (A : Finset ℕ) {x : ℕ} (hx : x ∈ A) : ∃ i, genF A i = x := by
  classical
  refine ⟨A.equivFin ⟨x, hx⟩, ?_⟩
  simp [genF]

/-- Every degree-`d` monomial in `A` evaluates into the exact sumset. -/
lemma monValue_genF_mem_sumExact (A : Finset ℕ) (d : ℕ) (a : MonD A.card d) :
    monValue (genF A) a ∈ sumExact A d := by
  classical
  induction d with
  | zero =>
      have hsum : ∑ i, a.1 i = 0 := by
        have h := a.2
        unfold LocalLYM.deg at h
        exact h
      have hall : ∀ i, a.1 i = 0 := by
        intro i
        exact (Finset.sum_eq_zero_iff.mp hsum) i (Finset.mem_univ i)
      have hval : monValue (genF A) a = 0 := by
        simp [monValue, hall]
      rw [hval, mem_sumExact_zero]
  | succ d ih =>
      have hsum : ∑ i, a.1 i = d + 1 := by
        have h := a.2
        unfold LocalLYM.deg at h
        exact h
      have hpos : ∃ i, 0 < a.1 i := by
        by_contra h
        push_neg at h
        have hzero : ∀ i, a.1 i = 0 := fun i => Nat.le_zero.mp (h i)
        have : (∑ i, a.1 i) = 0 := by simp [hzero]
        omega
      rcases hpos with ⟨i, hi⟩
      let b : MonD A.card d :=
        ⟨LocalLYM.decAt a.1 i, by
          have h := LocalLYM.deg_decAt (a := a.1) (i := i) hi
          have ha := a.2
          unfold LocalLYM.deg at ha h ⊢
          omega⟩
      have ha_eq : a = addUnit i b := by
        apply MonD.ext
        funext j
        by_cases hji : j = i
        · subst hji
          simp [b, addUnit, LocalLYM.decAt, Function.update]
          omega
        · simp [b, addUnit, LocalLYM.decAt, Function.update, hji]
      rw [ha_eq, monValue_addUnit]
      exact sumExact_add_mem (ih b) (mem_sumExact_one.mpr (genF_mem A i))

/-- Every exact sum of `d` elements of `A` is the value of a degree-`d`
monomial in the generators. -/
lemma exists_monValue_genF (A : Finset ℕ) {d ν : ℕ}
    (hν : ν ∈ sumExact A d) :
    ∃ a : MonD A.card d, monValue (genF A) a = ν := by
  classical
  induction d generalizing ν with
  | zero =>
      rw [mem_sumExact_zero] at hν
      subst hν
      refine ⟨⟨fun _ => 0, by simp [LocalLYM.deg]⟩, ?_⟩
      simp [monValue]
  | succ d ih =>
      rw [mem_sumExact_succ] at hν
      rcases hν with ⟨x, hx, a, ha, rfl⟩
      obtain ⟨b, hb⟩ := ih hx
      obtain ⟨i, hi⟩ := genF_surj A ha
      refine ⟨addUnit i b, ?_⟩
      rw [monValue_addUnit, hb, hi]

/-! ## Good-value closure for the degree-one survivors -/

lemma multiset_sum_mem_S {S : NS} {t : Multiset ℕ}
    (h : ∀ x ∈ t, x ∈ S) : t.sum ∈ S := by
  induction t using Multiset.induction_on with
  | empty => exact S.zero_mem
  | cons a t ih =>
      rw [Multiset.sum_cons]
      exact S.add_mem (h a (Multiset.mem_cons_self a t))
        (ih (fun x hx => h x (Multiset.mem_cons_of_mem hx)))

lemma msum_eq_add_sum_erase {m : Multiset ℕ} {a : ℕ} (ha : a ∈ m) :
    m.sum = a + (m.erase a).sum := by
  induction m using Multiset.induction_on with
  | empty => simp at ha
  | cons b t ih =>
      by_cases hba : b = a
      · subst hba
        simp [Multiset.erase_cons_head]
      · have hat : a ∈ t := by
          rw [Multiset.mem_cons] at ha
          exact ha.resolve_left (Ne.symm hba)
        rw [Multiset.sum_cons, Multiset.erase_cons_tail t hba, Multiset.sum_cons,
          ih hat]
        omega

lemma multiset_sum_ge_mul {m : Multiset ℕ} {M : ℕ} (h : ∀ x ∈ m, M ≤ x) :
    m.card * M ≤ m.sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
      rw [Multiset.card_cons, Multiset.sum_cons]
      have ha : M ≤ a := h a (Multiset.mem_cons_self a t)
      have ht : ∀ x ∈ t, M ≤ x := fun x hx => h x (Multiset.mem_cons_of_mem hx)
      have iht := ih ht
      rw [Nat.add_mul, one_mul]
      omega

lemma symSum_mem_sumExact {A : Finset ℕ} {r : ℕ} (m : Sym ℕ r)
    (hm : ∀ a ∈ (m : Multiset ℕ), a ∈ A) :
    Depth5Bands.symSum m ∈ sumExact A r := by
  rw [Depth5Bands.sumExact_eq_image_symSum]
  exact Finset.mem_image.mpr ⟨m, Finset.mem_sym_iff.mpr hm, rfl⟩

/-- Any summand in a representation of a band survivor in degree `r` is a
degree-one survivor. -/
lemma summand_mem_goodOne {S : NS} {A : Finset ℕ} {w r ν : ℕ}
    (hA : ∀ a ∈ A, a ∈ S) (hAge : ∀ a ∈ A, S.mult ≤ a)
    (hw : 1 ≤ w) (hr : 1 ≤ r) (hν : ν ∈ bandSurv S A w r)
    (m : Sym ℕ r) (hm : ∀ a ∈ (m : Multiset ℕ), a ∈ A)
    (hsum : Depth5Bands.symSum m = ν) :
    ∀ a ∈ (m : Multiset ℕ), a ∈ bandSurv S A w 1 := by
  intro a ha
  have hbad := (mem_bandSurv.mp hν).2
  have hexact : ν ∈ sumExact A r := by
    rw [← hsum]
    exact symSum_mem_sumExact m hm
  have haA : a ∈ A := hm a ha
  have hsum_eq : (m : Multiset ℕ).sum = a + ((m : Multiset ℕ).erase a).sum :=
    msum_eq_add_sum_erase ha
  have hrest : ((m : Multiset ℕ).erase a).sum ∈ S := by
    apply multiset_sum_mem_S
    intro x hx
    exact hA x (hm x (Multiset.mem_of_mem_erase hx))
  have hrestcard : Multiset.card ((m : Multiset ℕ).erase a) = r - 1 := by
    rw [Multiset.card_erase_of_mem ha]
    simp [m.2, Nat.pred_eq_sub_one]
  have hrest_ge : (r - 1) * S.mult ≤ ((m : Multiset ℕ).erase a).sum := by
    have := multiset_sum_ge_mul (m := (m : Multiset ℕ).erase a) (M := S.mult)
      (fun x hx => hAge x (hm x (Multiset.mem_of_mem_erase hx)))
    rwa [hrestcard] at this
  refine mem_bandSurv.mpr ⟨?_, ?_⟩
  · exact sumExact_subset_sumLe (mem_sumExact_one.mpr haA)
  · intro hb
    rcases hb with ⟨h1, h0⟩ | ⟨hmle, hsub⟩ | ⟨h1, hex1, hcut⟩
    · have haz : a = 0 := mem_sumLe_zero.mp h0
      have := S.mult_pos
      have := hAge a haA
      omega
    · have hν_ge : S.mult ≤ ν := by
        rw [← hsum]
        simp only [Depth5Bands.symSum]
        rw [hsum_eq]
        have := hAge a haA
        omega
      have hνsub : ν - S.mult ∈ S := by
        rw [← hsum]
        simp only [Depth5Bands.symSum]
        rw [hsum_eq]
        have heq : a + ((m : Multiset ℕ).erase a).sum - S.mult =
            (a - S.mult) + ((m : Multiset ℕ).erase a).sum := by omega
        rw [heq]
        exact S.add_mem hsub hrest
      exact hbad (Or.inr (Or.inl ⟨hν_ge, hνsub⟩))
    · have ha_cut : 1 * S.mult + (w - 1) * S.mult + (S.mult - S.rho) ≤ a := by
        simpa using hcut
      have hkey : r * S.mult + (w - 1) * S.mult + (S.mult - S.rho) ≤ ν := by
        have hone : (r - 1) * S.mult + 1 * S.mult = r * S.mult := by
          have h := Nat.add_mul (r - 1) 1 S.mult
          rw [Nat.sub_add_cancel hr] at h
          exact h.symm
        have hνeq : ν = a + ((m : Multiset ℕ).erase a).sum := by
          rw [← hsum]
          simp only [Depth5Bands.symSum]
          rw [hsum_eq]
        rw [hνeq]
        omega
      exact hbad (Or.inr (Or.inr ⟨hr, hexact, hkey⟩))

/-- Every positive-degree survivor is a sum of `r` degree-one survivors. -/
lemma bandSurv_subset_sumExact_goodOne {S : NS} {A : Finset ℕ} {w r ν : ℕ}
    (hA : ∀ a ∈ A, a ∈ S) (hAge : ∀ a ∈ A, S.mult ≤ a)
    (hw : 1 ≤ w) (hr : 1 ≤ r) (hν : ν ∈ bandSurv S A w r) :
    ν ∈ sumExact (bandSurv S A w 1) r := by
  classical
  have hexact := bandSurv_exact (S := S) hr hν
  rw [Depth5Bands.sumExact_eq_image_symSum] at hexact ⊢
  obtain ⟨m, hm, hmsum⟩ := Finset.mem_image.mp hexact
  have hmA : ∀ a ∈ (m : Multiset ℕ), a ∈ A := Finset.mem_sym_iff.mp hm
  have hgood := summand_mem_goodOne hA hAge hw hr hν m hmA hmsum
  exact Finset.mem_image.mpr ⟨m, Finset.mem_sym_iff.mpr hgood, hmsum⟩

lemma bandSurv_hsurj {S : NS} {A : Finset ℕ} {w : ℕ}
    (hA : ∀ a ∈ A, a ∈ S) (hAge : ∀ a ∈ A, S.mult ≤ a) (hw : 1 ≤ w)
    (d ν : ℕ) (hν : ν ∈ bandSurv S A w d) :
    ∃ a : MonD (bandSurv S A w 1).card d,
      monValue (genF (bandSurv S A w 1)) a = ν := by
  by_cases hd : d = 0
  · subst hd
    rw [bandSurv_zero] at hν
    have hν0 : ν = 0 := Finset.mem_singleton.mp hν
    subst hν0
    refine ⟨⟨fun _ => 0, by simp [LocalLYM.deg]⟩, ?_⟩
    simp [monValue]
  · have hd1 : 1 ≤ d := by omega
    exact exists_monValue_genF (bandSurv S A w 1)
      (bandSurv_subset_sumExact_goodOne hA hAge hw hd1 hν)

lemma bandSurv_one_subset {S : NS} {A : Finset ℕ} {w : ℕ}
    (hAge : ∀ a ∈ A, S.mult ≤ a) : bandSurv S A w 1 ⊆ A := by
  intro x hx
  have h := (mem_bandSurv.mp hx).1
  rw [mem_sumLe] at h
  rcases h with ⟨s, hs, hxs⟩
  have hs01 : s = 0 ∨ s = 1 := by omega
  rcases hs01 with rfl | rfl
  · rw [mem_sumExact_zero] at hxs
    subst hxs
    exfalso
    exact (mem_bandSurv.mp hx).2 (Or.inl ⟨le_rfl, mem_sumLe_zero.mpr rfl⟩)
  · exact mem_sumExact_one.mp hxs

lemma bandSurv_hclosed {S : NS} {A : Finset ℕ} {w : ℕ}
    (hA : ∀ a ∈ A, a ∈ S) (hAge : ∀ a ∈ A, S.mult ≤ a) (hw : 1 ≤ w) :
    ∀ d (a : MonD (bandSurv S A w 1).card d)
      (i : Fin (bandSurv S A w 1).card),
      monValue (genF (bandSurv S A w 1)) a + genF (bandSurv S A w 1) i ∈
        bandSurv S A w (d + 1) →
      monValue (genF (bandSurv S A w 1)) a ∈ bandSurv S A w d := by
  intro d a i h
  have hbadS := (mem_bandSurv.mp h).2
  have hgenGood : genF (bandSurv S A w 1) i ∈ bandSurv S A w 1 := genF_mem _ i
  have hgenA : genF (bandSurv S A w 1) i ∈ A :=
    bandSurv_one_subset hAge hgenGood
  have hgenS : genF (bandSurv S A w 1) i ∈ S := hA _ hgenA
  have hgen_ge : S.mult ≤ genF (bandSurv S A w 1) i := hAge _ hgenA
  have hsub : bandSurv S A w 1 ⊆ A := bandSurv_one_subset hAge
  have ha_exact : monValue (genF (bandSurv S A w 1)) a ∈ sumExact A d :=
    sumExact_mono_subset hsub (monValue_genF_mem_sumExact (bandSurv S A w 1) d a)
  by_cases hd : d = 0
  · subst hd
    have hzero : monValue (genF (bandSurv S A w 1)) a = 0 := by
      have hsum : ∑ i, a.1 i = 0 := by
        have h := a.2
        unfold LocalLYM.deg at h
        exact h
      have hall : ∀ i, a.1 i = 0 := fun i =>
        (Finset.sum_eq_zero_iff.mp hsum) i (Finset.mem_univ i)
      simp [monValue, hall]
    rw [hzero, bandSurv_zero]
    simp
  · have hd1 : 1 ≤ d := by omega
    refine mem_bandSurv.mpr ⟨sumExact_subset_sumLe ha_exact, ?_⟩
    intro hb
    rcases hb with ⟨h1, hle⟩ | ⟨hmle, hsubm⟩ | ⟨h1, hexd, hcut⟩
    · -- sumLe A (d-1) gives sumLe A d after adding gen i
      rw [mem_sumLe] at hle
      rcases hle with ⟨s, hs, hxs⟩
      have hmem : monValue (genF (bandSurv S A w 1)) a +
          genF (bandSurv S A w 1) i ∈ sumLe A d := by
        rw [mem_sumLe]
        refine ⟨s + 1, by omega, ?_⟩
        exact sumExact_add_mem hxs (mem_sumExact_one.mpr hgenA)
      exact hbadS (Or.inl ⟨by omega, hmem⟩)
    · have hν_ge : S.mult ≤ monValue (genF (bandSurv S A w 1)) a +
          genF (bandSurv S A w 1) i := by omega
      have hνsub : monValue (genF (bandSurv S A w 1)) a +
          genF (bandSurv S A w 1) i - S.mult ∈ S := by
        have heq : monValue (genF (bandSurv S A w 1)) a +
            genF (bandSurv S A w 1) i - S.mult =
            (monValue (genF (bandSurv S A w 1)) a - S.mult) +
              genF (bandSurv S A w 1) i := by omega
        rw [heq]
        exact S.add_mem hsubm hgenS
      exact hbadS (Or.inr (Or.inl ⟨hν_ge, hνsub⟩))
    · have hmem : monValue (genF (bandSurv S A w 1)) a +
          genF (bandSurv S A w 1) i ∈ sumExact A (d + 1) :=
        sumExact_add_mem hexd (mem_sumExact_one.mpr hgenA)
      have hcut' : (d + 1) * S.mult + (w - 1) * S.mult + (S.mult - S.rho) ≤
          monValue (genF (bandSurv S A w 1)) a + genF (bandSurv S A w 1) i := by
        rw [Nat.succ_mul]
        omega
      exact hbadS (Or.inr (Or.inr ⟨by omega, hmem, hcut'⟩))

/-- **General band-Macaulay inequality**: for any generator set `A ⊆ S` with
elements `≥ m` and any `w ≥ 1`, `d * h_d ≤ (h_1 + d - 1) * h_{d-1}`. -/
theorem bandMacaulay_gen {S : NS} {A : Finset ℕ} {w : ℕ}
    (hA : ∀ a ∈ A, a ∈ S) (hAge : ∀ a ∈ A, S.mult ≤ a) (hw : 1 ≤ w)
    {d : ℕ} (hd : 1 ≤ d) :
    d * (bandSurv S A w d).card ≤
      ((bandSurv S A w 1).card + d - 1) * (bandSurv S A w (d - 1)).card := by
  have h := ValueBand.band_of_good_values (K := ℚ) (genF (bandSurv S A w 1))
    (fun r => bandSurv S A w r)
    (fun r ν hν => bandSurv_hsurj hA hAge hw r ν hν)
    (fun r a i h => bandSurv_hclosed hA hAge hw r a i h)
    (d := d) hd
  exact h

end

end Depth5Gen
end NumericalSemigroup
