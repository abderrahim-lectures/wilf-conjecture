import NumericalSemigroup.Paper15Saturation
import NumericalSemigroup.Paper15Perfect
import NumericalSemigroup.Paper15LPFamily

open scoped BigOperators
open Finset

namespace NumericalSemigroup
namespace Paper15

noncomputable section


instance boundedRepFintype (S : NS) [NeZero S.mult]
    (A : Finset (ZMod S.mult)) (s : ℕ) : Fintype (BoundedRep A s) := by
  classical
  unfold BoundedRep
  infer_instance

variable {S : NS} {Δ : Finset ℕ}

lemma valSym_residueSym (hΔ : LevelOneOffsets S Δ) {r : ℕ} {M : Sym ℕ r}
    (hM : M ∈ Δ.sym r) : valSym (residueSym S M) = M := by
  unfold valSym residueSym
  rw [Sym.map_map]
  have hcongr : Sym.map
      ((fun z : ZMod S.mult => z.val) ∘ (fun d : ℕ => (d : ZMod S.mult))) M =
      Sym.map (id : ℕ → ℕ) M := by
    apply Sym.map_congr rfl
    intro d hd
    have hdΔ : d ∈ Δ := (Finset.mem_sym_iff.mp hM) d hd
    have hlt : d < S.mult := by
      have hd2 := (hΔ.2.1 d hdΔ).2
      have hr := S.rho_lt_mult
      omega
    change ((d : ZMod S.mult).val) = d
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  rw [hcongr, Sym.map_id]

lemma residueSym_valSym (hΔ : LevelOneOffsets S Δ) {r : ℕ}
    {M : Sym (ZMod S.mult) r} (hM : M ∈ (residueOffsets S Δ).sym r) :
    residueSym S (valSym M) = M := by
  unfold residueSym valSym
  rw [Sym.map_map]
  have hcongr : Sym.map
      ((fun d : ℕ => (d : ZMod S.mult)) ∘ (fun z : ZMod S.mult => z.val)) M =
      Sym.map (id : ZMod S.mult → ZMod S.mult) M := by
    apply Sym.map_congr rfl
    intro z hz
    have hzA := (Finset.mem_sym_iff.mp hM) z hz
    rcases Finset.mem_image.mp hzA with ⟨d, hd, rfl⟩
    have hlt : d < S.mult := by
      have hd2 := (hΔ.2.1 d hd).2
      have hr := S.rho_lt_mult
      omega
    change (((d : ZMod S.mult).val : ℕ) : ZMod S.mult) = (d : ZMod S.mult)
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  rw [hcongr, Sym.map_id]

lemma mem_Xlevel_one_of_mem_delta (hΔ : LevelOneOffsets S Δ) (hq : 4 ≤ S.q)
    {d : ℕ} (hd : d ∈ Δ) : S.mult + d ∈ S.Xlevel 1 := by
  have hd1 := (hΔ.2.1 d hd).1
  have hd2 := (hΔ.2.1 d hd).2
  have hr := S.rho_lt_mult
  have hm := S.mult_pos
  have hP : S.mult + d ∈ S.Pleft := by
    rw [hΔ.2.2, Finset.mem_insert]
    right
    exact Finset.mem_image.mpr ⟨d, hd, rfl⟩
  have hprim := S.mem_primitives.mp (S.mem_Pleft.mp hP).1
  have hS : S.mult + d ∈ S := (S.mem_primitives.mp (S.mem_Pleft.mp hP).1).1
  have hnotm : S.mult + d - S.mult = d := by omega
  have hdnotS : d ∉ S := by
    intro hdS
    have hpos : 0 < d := by omega
    have := S.mult_le hdS hpos
    omega
  have hap : S.mult + d ∈ S.apery := by
    rw [S.mem_apery]
    exact ⟨hS, Or.inr (by rwa [hnotm])⟩
  refine (S.mem_Xlevel).2 ⟨hap, ?_⟩
  unfold NS.inLevel
  constructor <;> omega

/-- The lift of a residue multiset to its natural offset representative. -/
def liftVal (S : NS) {r : ℕ} (M : Sym (ZMod S.mult) r) : ℕ :=
  offsetValue S (valSym M)

lemma liftVal_zero (M : Sym (ZMod S.mult) 0) : liftVal S M = 0 := by
  have hM := Sym.eq_nil_of_card_zero M
  rw [hM]
  simp [liftVal, valSym, offsetValue, Depth5Bands.symSum]

lemma sym_one_eq {α : Type*} [DecidableEq α] {A : Finset α} {M : Sym α 1}
    (hM : M ∈ A.sym 1) : ∃ d ∈ A, M = ⟨{d}, rfl⟩ := by
  obtain ⟨d, hd⟩ := Multiset.card_eq_one.mp M.2
  refine ⟨d, ?_, ?_⟩
  · apply (Finset.mem_sym_iff.mp hM) d
    have hmem : d ∈ (M : Multiset α) := by
      rw [show (M : Multiset α) = {d} from hd]
      simp
    exact hmem
  · exact Sym.ext hd

lemma liftVal_one (hΔ : LevelOneOffsets S Δ) {M : Sym (ZMod S.mult) 1}
    (hM : M ∈ (residueOffsets S Δ).sym 1) :
    ∃ d ∈ Δ, M = ⟨{((d : ZMod S.mult))}, rfl⟩ ∧ liftVal S M = S.mult + d := by
  obtain ⟨z, hzA, hz⟩ := sym_one_eq hM
  rcases Finset.mem_image.mp hzA with ⟨d, hd, rfl⟩
  have hlt : d < S.mult := by
    have hd2 := (hΔ.2.1 d hd).2
    have hr := S.rho_lt_mult
    omega
  have hval : (d : ZMod S.mult).val = d := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  refine ⟨d, hd, hz, ?_⟩
  rw [liftVal, hz]
  have hN : valSym (⟨{(d : ZMod S.mult)}, rfl⟩ : Sym (ZMod S.mult) 1) = ⟨{d}, rfl⟩ := by
    unfold valSym
    apply Sym.ext
    change Multiset.map (fun z : ZMod S.mult => z.val) {(d : ZMod S.mult)} = {d}
    rw [Multiset.map_singleton, hval]
  rw [hN]
  unfold offsetValue Depth5Bands.symSum
  change 1 * S.mult + ({(d : ℕ)} : Multiset ℕ).sum = S.mult + d
  simp

lemma liftVal_two_ge (hΔ : LevelOneOffsets S Δ) {M : Sym (ZMod S.mult) 2}
    (hM : M ∈ (residueOffsets S Δ).sym 2) (hq : 4 ≤ S.q) :
    S.mult + S.mult ≤ liftVal S M := by
  rw [liftVal]
  have hN : valSym M ∈ Δ.sym 2 := valSym_mem hΔ hM
  -- use saturatedLevels? needs profile; but offsetValue for size2 =2m+sum >=2m
  unfold offsetValue
  omega


lemma liftVal_mod (S : NS) {r : ℕ} (M : Sym (ZMod S.mult) r) :
    ((liftVal S M : ℕ) : ZMod S.mult) = (M : Multiset (ZMod S.mult)).sum := by
  letI : NeZero S.mult := ⟨S.mult_pos.ne'⟩
  rw [liftVal, cast_offsetValue, symSum_valSym_cast]

lemma liftVal_pos_of_pos_card (S : NS) {r : ℕ} (hr : 0 < r) (M : Sym (ZMod S.mult) r) :
    0 < liftVal S M := by
  rw [liftVal]
  unfold offsetValue
  have hm := S.mult_pos
  have hsum : 0 ≤ Depth5Bands.symSum (valSym M) := Nat.zero_le _
  have hmul : S.mult ≤ r * S.mult := by simpa using Nat.mul_le_mul_right S.mult hr
  omega

lemma liftVal_ge_two_mul (S : NS) {r : ℕ} (hr : 2 ≤ r) (M : Sym (ZMod S.mult) r) :
    2 * S.mult ≤ liftVal S M := by
  rw [liftVal]
  unfold offsetValue
  have hsum : 0 ≤ Depth5Bands.symSum (valSym M) := Nat.zero_le _
  have hm := S.mult_pos
  have hmul : 2 * S.mult ≤ r * S.mult := Nat.mul_le_mul_right S.mult hr
  omega

lemma liftVal_mem_Xlevel (hΔ : LevelOneOffsets S Δ) (hq : 4 ≤ S.q)
    (hpq : S.p S.q = 0) (hα2 : S.alpha 2 = 0)
    (hα : ∀ j, 3 ≤ j → j ≤ S.q →
      S.alpha j = (Δ.card + j - 2).choose (j - 1))
    {r : ℕ} (hr : 2 ≤ r) (hrq : r ≤ S.q - 1)
    {M : Sym (ZMod S.mult) r} (hM : M ∈ (residueOffsets S Δ).sym r) :
    liftVal S M ∈ S.Xlevel (r + 1) := by
  rw [liftVal]
  have hN := valSym_mem hΔ hM
  have hsat := saturatedLevels hΔ hq hpq hα2 hα r hr hrq
  exact hsat.1 (valSym M) hN

lemma liftVal_mem_apery (hΔ : LevelOneOffsets S Δ) (hq : 4 ≤ S.q)
    (hpq : S.p S.q = 0) (hα2 : S.alpha 2 = 0)
    (hα : ∀ j, 3 ≤ j → j ≤ S.q →
      S.alpha j = (Δ.card + j - 2).choose (j - 1))
    {r : ℕ} (hr : r ≤ S.q - 1)
    {M : Sym (ZMod S.mult) r} (hM : M ∈ (residueOffsets S Δ).sym r) :
    liftVal S M ∈ S.apery := by
  by_cases h0 : r = 0
  · subst r
    rw [liftVal_zero M]
    exact (S.mem_apery).2 S.isApery_zero
  · by_cases h1 : r = 1
    · subst r
      obtain ⟨d, hd, hMd, hval⟩ := liftVal_one hΔ hM
      rw [hval]
      exact (S.mem_Xlevel).1 (mem_Xlevel_one_of_mem_delta hΔ hq hd) |>.1
    · have hr2 : 2 ≤ r := by omega
      have hX := liftVal_mem_Xlevel hΔ hq hpq hα2 hα hr2 hr hM
      exact (S.mem_Xlevel).1 hX |>.1

lemma liftVal_inj_same (hΔ : LevelOneOffsets S Δ) (hq : 4 ≤ S.q)
    (hpq : S.p S.q = 0) (hα2 : S.alpha 2 = 0)
    (hα : ∀ j, 3 ≤ j → j ≤ S.q →
      S.alpha j = (Δ.card + j - 2).choose (j - 1))
    {r : ℕ} (hr : r ≤ S.q - 1)
    {M N : Sym (ZMod S.mult) r}
    (hM : M ∈ (residueOffsets S Δ).sym r)
    (hN : N ∈ (residueOffsets S Δ).sym r)
    (heq : liftVal S M = liftVal S N) : M = N := by
  letI : NeZero S.mult := ⟨S.mult_pos.ne'⟩
  by_cases h0 : r = 0
  · subst r
    have hM0 := Sym.eq_nil_of_card_zero M
    have hN0 := Sym.eq_nil_of_card_zero N
    rw [hM0, hN0]
  · by_cases h1 : r = 1
    · subst r
      obtain ⟨d, hd, hMd, hvald⟩ := liftVal_one hΔ hM
      obtain ⟨e, he, hNe, hvale⟩ := liftVal_one hΔ hN
      have hde : d = e := by omega
      subst e
      rw [hMd, hNe]
    · have hr2 : 2 ≤ r := by omega
      have hsat := saturatedLevels hΔ hq hpq hα2 hα r hr2 hr
      have hN1 := valSym_mem hΔ hM
      have hN2 := valSym_mem hΔ hN
      have heq' : offsetValue S (valSym M) = offsetValue S (valSym N) := heq
      have hvalEq := hsat.2.1 hN1 hN2 heq'
      exact valSym_injective hvalEq

lemma liftVal_inj_cross (hΔ : LevelOneOffsets S Δ) (hq : 4 ≤ S.q)
    (hpq : S.p S.q = 0) (hα2 : S.alpha 2 = 0)
    (hα : ∀ j, 3 ≤ j → j ≤ S.q →
      S.alpha j = (Δ.card + j - 2).choose (j - 1))
    {h k : ℕ} (hh : h ≤ S.q - 1) (hk : k ≤ S.q - 1)
    {M : Sym (ZMod S.mult) h} {N : Sym (ZMod S.mult) k}
    (hM : M ∈ (residueOffsets S Δ).sym h)
    (hN : N ∈ (residueOffsets S Δ).sym k)
    (heq : liftVal S M = liftVal S N) : h = k ∧ HEq M N := by
  have hq2 : 2 ≤ S.q := by omega
  by_cases h0 : h = 0
  · subst h
    by_cases k0 : k = 0
    · subst k
      have hM0 := Sym.eq_nil_of_card_zero M
      have hN0 := Sym.eq_nil_of_card_zero N
      refine ⟨rfl, ?_⟩
      rw [hM0, hN0]
    · have hkpos : 0 < k := by omega
      have hpos := liftVal_pos_of_pos_card S hkpos N
      rw [liftVal_zero M] at heq
      omega
  · by_cases k0 : k = 0
    · subst k
      have hpos := liftVal_pos_of_pos_card S (by omega : 0 < h) M
      rw [liftVal_zero N] at heq
      omega
    · by_cases h1 : h = 1
      · subst h
        by_cases k1 : k = 1
        · subst k
          refine ⟨rfl, ?_⟩
          have hm := liftVal_inj_same hΔ hq hpq hα2 hα hk hM hN heq
          exact heq_of_eq hm
        · have hk2 : 2 ≤ k := by omega
          obtain ⟨d, hd, hMd, hvald⟩ := liftVal_one hΔ hM
          have hge := liftVal_ge_two_mul S hk2 N
          have hdlt : S.mult + d < 2 * S.mult := by
            have hd2 := (hΔ.2.1 d hd).2
            have hr := S.rho_lt_mult
            omega
          omega
      · by_cases k1 : k = 1
        · subst k
          obtain ⟨d, hd, hMd, hvald⟩ := liftVal_one hΔ hN
          have hge := liftVal_ge_two_mul S (by omega : 2 ≤ h) M
          have hdlt : S.mult + d < 2 * S.mult := by
            have hd2 := (hΔ.2.1 d hd).2
            have hr := S.rho_lt_mult
            omega
          omega
        · have hh2 : 2 ≤ h := by omega
          have hk2 : 2 ≤ k := by omega
          have hXh := liftVal_mem_Xlevel hΔ hq hpq hα2 hα hh2 hh hM
          have hXk := liftVal_mem_Xlevel hΔ hq hpq hα2 hα hk2 hk hN
          have hlevH := (S.mem_Xlevel.1 hXh).2
          have hlevK := (S.mem_Xlevel.1 hXk).2
          have hheq : h + 1 = k + 1 := by
            apply Section5.inLevel_unique (i := h + 1) (j := k + 1) (x := liftVal S M)
            · exact hlevH
            · rw [heq]; exact hlevK
          have hhk : h = k := by omega
          subst k
          refine ⟨rfl, ?_⟩
          have hm := liftVal_inj_same hΔ hq hpq hα2 hα hh hM hN heq
          exact heq_of_eq hm

lemma card_boundedRep (A : Finset (ZMod S.mult)) [NeZero S.mult] (s : ℕ) :
    Fintype.card (BoundedRep A s) = ∑ h ∈ Finset.range (s + 1), (A.sym h).card := by
  classical
  unfold BoundedRep
  rw [Fintype.card_sigma]
  simp only [Fintype.card_coe]
  rw [Fin.sum_univ_eq_sum_range (fun h => (A.sym h).card) (s + 1)]

lemma card_residue_sym (hΔ : LevelOneOffsets S Δ) (h : ℕ) :
    ((residueOffsets S Δ).sym h).card = (Δ.sym h).card := by
  classical
  symm
  refine Finset.card_bij (fun M _ => residueSym S M) ?_ ?_ ?_
  · intro M hM
    exact residueSym_mem hΔ hM
  · intro M1 hM1 M2 hM2 heq
    have h := congrArg valSym heq
    rw [valSym_residueSym hΔ hM1, valSym_residueSym hΔ hM2] at h
    exact h
  · intro N hN
    exact ⟨valSym N, valSym_mem hΔ hN, residueSym_valSym hΔ hN⟩

lemma card_boundedRep_eq_choose (hΔ : LevelOneOffsets S Δ) (hq : 4 ≤ S.q) [NeZero S.mult] :
    Fintype.card (BoundedRep (residueOffsets S Δ) (S.q - 1)) =
      (Δ.card + S.q - 1).choose (S.q - 1) := by
  classical
  haveI : NeZero S.mult := inferInstance
  rw [card_boundedRep]
  have hsum : (∑ h ∈ Finset.range (S.q - 1 + 1),
      ((residueOffsets S Δ).sym h).card) =
      ∑ h ∈ Finset.range (S.q - 1 + 1), Δ.card.multichoose h := by
    apply Finset.sum_congr rfl
    intro h hh
    rw [card_residue_sym hΔ h, Depth5Bands.card_sym]
    rw [Nat.multichoose_eq]
  have hq1 : S.q - 1 + 1 = S.q := by omega
  rw [hq1] at hsum ⊢
  rw [hsum]
  have hhock := Nat.sum_range_multichoose (S.q - 1) Δ.card
  rw [show S.q - 1 + 1 = S.q by omega] at hhock
  rw [hhock]
  have hcomm : S.q - 1 + Δ.card = Δ.card + S.q - 1 := by omega
  rw [hcomm]
  have hsymm := Nat.choose_symm (n := Δ.card + S.q - 1) (k := S.q - 1) (by omega)
  have hsub : Δ.card + S.q - 1 - (S.q - 1) = Δ.card := by omega
  rw [hsub] at hsymm
  exact hsymm

def liftRep (S : NS) (Δ : Finset ℕ) (s : ℕ)
    (B : BoundedRep (residueOffsets S Δ) s) : ℕ :=
  liftVal S B.2.1

lemma liftRep_injective (hΔ : LevelOneOffsets S Δ) (hq : 4 ≤ S.q)
    (hpq : S.p S.q = 0) (hα2 : S.alpha 2 = 0)
    (hα : ∀ j, 3 ≤ j → j ≤ S.q →
      S.alpha j = (Δ.card + j - 2).choose (j - 1)) :
    Function.Injective (liftRep S Δ (S.q - 1)) := by
  intro B1 B2 hval
  rcases B1 with ⟨i1, ⟨M, hM⟩⟩
  rcases B2 with ⟨i2, ⟨N, hN⟩⟩
  have hi1 : i1.1 ≤ S.q - 1 := by omega
  have hi2 : i2.1 ≤ S.q - 1 := by omega
  have hvalL : liftVal S M = liftVal S N := by
    simpa [liftRep] using hval
  obtain ⟨hik, hHeq⟩ := liftVal_inj_cross hΔ hq hpq hα2 hα hi1 hi2 hM hN hvalL
  have hfin : (⟨i1.1, i1.2⟩ : Fin (S.q - 1 + 1)) = i2 := Fin.ext hik
  have hi : i1 = i2 := hfin
  subst i2
  have hMN : M = N := eq_of_heq hHeq
  subst hMN
  rfl

lemma liftRep_mem_apery (hΔ : LevelOneOffsets S Δ) (hq : 4 ≤ S.q)
    (hpq : S.p S.q = 0) (hα2 : S.alpha 2 = 0)
    (hα : ∀ j, 3 ≤ j → j ≤ S.q →
      S.alpha j = (Δ.card + j - 2).choose (j - 1))
    (B : BoundedRep (residueOffsets S Δ) (S.q - 1)) :
    liftRep S Δ (S.q - 1) B ∈ S.apery := by
  rcases B with ⟨i, ⟨M, hM⟩⟩
  have hi : i.1 ≤ S.q - 1 := by omega
  exact liftVal_mem_apery hΔ hq hpq hα2 hα hi hM

lemma residueMap_injective (S : NS) :
    Function.Injective (fun x : ↥S.apery => (x.1 : ZMod S.mult)) := by
  letI : NeZero S.mult := ⟨S.mult_pos.ne'⟩
  intro x y hxy
  have hmod := (ZMod.natCast_eq_natCast_iff' x.1 y.1 S.mult).mp hxy
  have hxap : x.1 ∈ S.apery := x.2
  have hyap : y.1 ∈ S.apery := y.2
  have hxyNat := apery_eq_of_mod_eq hxap hyap hmod
  exact Subtype.ext hxyNat

theorem lem_saturation (hΔ : LevelOneOffsets S Δ) (hq : 4 ≤ S.q)
    (hpq : S.p S.q = 0)
    (hα1 : S.alpha 1 = Δ.card) (hα2 : S.alpha 2 = 0)
    (hα : ∀ j, 3 ≤ j → j ≤ S.q →
      S.alpha j = (Δ.card + j - 2).choose (j - 1)) :
    S.mult = (Δ.card + S.q - 1).choose (S.q - 1) ∧
      PerfectBasis (residueOffsets S Δ) (S.q - 1) := by
  classical
  letI : NeZero S.mult := ⟨S.mult_pos.ne'⟩
  let A := residueOffsets S Δ
  let s := S.q - 1
  have hm := mult_eq_choose_saturated hΔ hq hpq hα1 hα2 hα
  constructor
  · exact hm
  · -- card of domain equals card of Apéry
    let lift : BoundedRep A s → ↥S.apery := fun B =>
      ⟨liftRep S Δ s B, liftRep_mem_apery hΔ hq hpq hα2 hα B⟩
    have hlift_inj : Function.Injective lift := by
      intro B1 B2 h
      apply liftRep_injective hΔ hq hpq hα2 hα
      exact congrArg Subtype.val h
    have hcard_dom : Fintype.card (BoundedRep A s) = S.mult := by
      have hc := card_boundedRep_eq_choose (S := S) (Δ := Δ) hΔ hq
      change Fintype.card (BoundedRep A s) = S.mult
      rw [hc]
      exact hm.symm
    have hcard_ap : Fintype.card ↥S.apery = S.mult := by
      rw [Fintype.card_coe, S.apery_card]
    have hlift_bij : Function.Bijective lift :=
      (Fintype.bijective_iff_injective_and_card lift).mpr
        ⟨hlift_inj, by rw [hcard_dom, hcard_ap]⟩
    let resMap : ↥S.apery → ZMod S.mult := fun x => (x.1 : ZMod S.mult)
    have hres_inj : Function.Injective resMap := residueMap_injective S
    have hcard_Z : Fintype.card (ZMod S.mult) = S.mult := ZMod.card S.mult
    have hres_bij : Function.Bijective resMap :=
      (Fintype.bijective_iff_injective_and_card resMap).mpr
        ⟨hres_inj, by rw [hcard_ap, hcard_Z]⟩
    have hcomp : boundedRepSum (A := A) (s := s) = resMap ∘ lift := by
      funext B
      rcases B with ⟨i, ⟨M, hM⟩⟩
      -- boundedRepSum B = M.sum, liftRep = liftVal S M
      change (M : Multiset (ZMod S.mult)).sum =
        ((liftVal S M : ℕ) : ZMod S.mult)
      exact (liftVal_mod S M).symm
    change Function.Bijective (boundedRepSum (A := A) (s := s))
    rw [hcomp]
    exact hres_bij.comp hlift_bij

/-- **Theorem `thm:perfectbasis`** (q ≥ 4 branch unconditional; the q = 3
saturation step is isolated as the explicit hypothesis `hq3sat`). -/
theorem thm_perfectbasis (hΔ : LevelOneOffsets S Δ) (hq : 3 ≤ S.q)
    (hpq : S.p S.q = 0)
    (hα1 : S.alpha 1 = Δ.card) (hα2 : S.alpha 2 = 0)
    (hα : ∀ j, 3 ≤ j → j ≤ S.q →
      S.alpha j = (Δ.card + j - 2).choose (j - 1))
    (hA : 2 ≤ Δ.card)
    (hq3sat : S.q = 3 → PerfectBasis (residueOffsets S Δ) 2) : False := by
  classical
  letI : NeZero S.mult := ⟨S.mult_pos.ne'⟩
  have hcardA : (residueOffsets S Δ).card = Δ.card := card_residueOffsets hΔ
  by_cases hq3 : S.q = 3
  · exact lem_bbj (G := ZMod S.mult) (A := residueOffsets S Δ) (s := 2)
      (by rw [hcardA]; exact hA) (by norm_num) (hq3sat hq3)
  · have hq4 : 4 ≤ S.q := by omega
    obtain ⟨-, hperf⟩ := lem_saturation hΔ hq4 hpq hα1 hα2 hα
    exact lem_bbj (G := ZMod S.mult) (A := residueOffsets S Δ) (s := S.q - 1)
      (by rw [hcardA]; exact hA) (by omega) hperf

/-- The paper's explicit union bound for `thm:perfectpq`, isolated as a
finite residue-cover inequality (not a statement about `W`). -/
def PerfectPQResidueCoverBound (S : NS) (Δ : Finset ℕ) : Prop :=
  S.dq + (S.q - 2) * (Δ.card + S.q - 3).choose (S.q - 1) ≤ S.mult

/-- **Theorem `thm:perfectpq`**, conditional on the paper's union-bound
residue-cover inequality `PerfectPQResidueCoverBound`. -/
theorem thm_perfectpq (hΔ : LevelOneOffsets S Δ) (hq : 3 ≤ S.q)
    (hA : 2 ≤ Δ.card)
    (hα1 : S.alpha 1 = Δ.card) (hα2 : S.alpha 2 = 0)
    (hα : ∀ j, 3 ≤ j → j ≤ S.q →
      S.alpha j = (Δ.card + j - 2).choose (j - 1))
    (hcover : PerfectPQResidueCoverBound S Δ) :
    (S.q - 2) * (Δ.card + S.q - 3).choose (S.q - 1) ≤ S.p S.q := by
  have hpq := S.p_q_add_dq
  unfold PerfectPQResidueCoverBound at hcover
  omega

end
end Paper15
end NumericalSemigroup
