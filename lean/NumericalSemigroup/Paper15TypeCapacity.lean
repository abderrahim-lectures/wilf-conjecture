import NumericalSemigroup.Paper15LPSemantic
/-! # Finite type-capacity combinatorics for Paper 15 -/

open scoped BigOperators
open Finset

namespace NumericalSemigroup.Paper15.LP

open NumericalSemigroup
open NumericalSemigroup.Paper12.TypeWindow
open NumericalSemigroup.Paper11.LP.Core

noncomputable section

/-- The padded profile used by the type LP. -/
abbrev semProfile (S : NS) : Profile S.q := Paper12.TypeWindow.pOf S S.q

/-- Level slice of `Bset`. -/
abbrev BLevelJ (S : NS) (j : ℕ) : Finset ℕ := Paper11.LP.Core.BleJ S j

/-- Level slice indexed by `u : Fin q`. -/
def BLevel (S : NS) (u : Fin S.q) : Finset ℕ := BLevelJ S (u.1 + 1)

/-- Membership in `BLevel`. -/
theorem mem_BLevel {S : NS} {u : Fin S.q} {a : ℕ} :
    a ∈ BLevel S u ↔ a ∈ Bset S ∧ S.inLevel (u.1 + 1) a :=
  Paper11.LP.Core.mem_BleJ

/-- Every element of `Bset` occurs in its own padded level slice. -/
theorem exists_BLevel {S : NS} {a : ℕ} (ha : a ∈ Bset S) :
    ∃ u : Fin S.q, a ∈ BLevel S u := by
  obtain ⟨hx, hj1, hjq⟩ := mem_Xlevel_levelOf_of_mem_Bset ha
  have hlt : Paper28Section2.levelOf S a < S.q := by omega
  let u : Fin S.q := ⟨Paper28Section2.levelOf S a - 1, by omega⟩
  have hu : u.1 + 1 = Paper28Section2.levelOf S a := by dsimp [u]; omega
  refine ⟨u, mem_BLevel.mpr ⟨ha, ?_⟩⟩
  rw [hu]
  exact ((S.mem_Xlevel).mp hx).2

/-- At a positive level below `q`, the level slice is `Plevel` with `m`
removed. -/
theorem BLevelJ_eq_Plevel_erase {S : NS} {j : ℕ} (hj1 : 1 ≤ j) (hjlt : j < S.q) :
    BLevelJ S j = (S.Plevel j).erase S.mult := by
  classical
  ext x
  constructor
  · intro hx
    rcases Paper11.LP.Core.mem_BleJ.mp hx with ⟨hxB, hlev⟩
    rcases Paper11.LP.Core.mem_Bset.mp hxB with ⟨hxP, hxne⟩
    have hprim := Paper11.LP.Core.Pleft_primitive hxP
    have hxS := Paper11.LP.Core.Pleft_mem_S hxP
    rw [Finset.mem_erase]
    exact ⟨hxne, (S.mem_Plevel).2 ⟨hxS, hlev, (S.mem_primitives).2 hprim⟩⟩
  · intro hx
    rw [Finset.mem_erase] at hx
    rcases hx with ⟨hxne, hxPle⟩
    rcases (S.mem_Plevel).1 hxPle with ⟨hxS, hlev, hprimMem⟩
    have hprim := (S.mem_primitives).1 hprimMem
    have hxltc : x < S.conductor :=
      GeneralProfileBands.Plevel_lt_conductor_gen hj1 hjlt hxPle
    exact Paper11.LP.Core.mem_BleJ.mpr
      ⟨Paper11.LP.Core.mem_Bset.mpr
        ⟨(S.mem_Pleft).2 ⟨hprimMem, hxltc⟩, hxne⟩, hlev⟩

/-- Cardinality of a level slice is exactly the Paper-12 `bOf` supply. -/
theorem BLevel_card (S : NS) (u : Fin S.q) :
    (BLevel S u).card = Paper12.TypeWindow.bOf (semProfile S) u := by
  classical
  by_cases hult : u.1 + 1 < S.q
  · change (BLevelJ S (u.1 + 1)).card = _
    rw [BLevelJ_eq_Plevel_erase (by omega) hult]
    have hlevelm : S.inLevel 1 S.mult := Paper9.mult_inLevel_one S
    have hmultP1 : S.mult ∈ S.Plevel 1 := Paper9.mult_mem_Plevel_one S
    by_cases hu0 : u.1 = 0
    · have hu : u.1 + 1 = 1 := by omega
      rw [hu]
      have h0lt : 0 + 1 < S.q := by omega
      simp only [Paper12.TypeWindow.bOf, hu0, ite_true, Paper12.TypeWindow.pOf,
        h0lt, Finset.card_erase_of_mem hmultP1, Nat.zero_add]
      rfl
    · have hne : S.mult ∉ S.Plevel (u.1 + 1) := by
        intro hm
        have hlev := ((S.mem_Plevel).1 hm).2.1
        exact (by omega : u.1 + 1 ≠ 1) (Section5.inLevel_unique hlev hlevelm)
      rw [Finset.erase_eq_of_notMem hne]
      simp only [Paper12.TypeWindow.bOf, hu0, hult, ite_false, Paper12.TypeWindow.pOf]
      rfl
  · have huq : u.1 + 1 = S.q := by omega
    have hempty : BLevel S u = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨-, hj1, hjq⟩ := mem_Xlevel_levelOf_of_mem_Bset (mem_BLevel.mp ha).1
      have hla := Paper28Section2.levelOf_eq_of_inLevel S (mem_BLevel.mp ha).2
      rw [huq] at hla
      omega
    rw [hempty]
    simp [Paper12.TypeWindow.bOf, Paper12.TypeWindow.pOf, hult, huq]

/-- Restrict a multiset to one level. -/
def levelFilter15 (S : NS) (u : Fin S.q) (M : Multiset ℕ) : Multiset ℕ := by
  classical
  exact M.filter (fun a => S.inLevel (u.1 + 1) a)

/-- Number of terms in one level. -/
def symCount15 (S : NS) (u : Fin S.q) {r : ℕ} (m : Sym ℕ r) : ℕ := by
  classical
  exact Multiset.countP (fun a => S.inLevel (u.1 + 1) a) (m : Multiset ℕ)

/-- A level multiplicity is bounded by the total representation length. -/
theorem symCount15_le_card (S : NS) (u : Fin S.q) {r : ℕ} (m : Sym ℕ r) :
    symCount15 S u m ≤ r := by
  classical
  exact (Multiset.countP_le_card _ _).trans_eq m.property

/-- Count vector of a symmetric power. -/
def idxOfSym15 (S : NS) {r : ℕ} (hr : r ≤ S.q) (m : Sym ℕ r) : TypeVec S.q :=
  fun u => ⟨symCount15 S u m, Nat.lt_succ_of_le ((symCount15_le_card S u m).trans hr)⟩

/-- Evaluation of the count vector. -/
theorem idxOfSym15_apply (S : NS) {r : ℕ} (hr : r ≤ S.q) (m : Sym ℕ r) (u : Fin S.q) :
    (idxOfSym15 S hr m u : ℕ) = symCount15 S u m := rfl

/-- `symCount15` as multiplicities over a finite level slice. -/
theorem symCount15_eq_sum_BLevel {S : NS} {r : ℕ} (m : Sym ℕ r)
    (hm : ∀ a ∈ m, a ∈ Bset S) (u : Fin S.q) :
    symCount15 S u m = ∑ a ∈ BLevel S u, Multiset.count a (m : Multiset ℕ) := by
  classical
  unfold symCount15
  rw [Multiset.countP_eq_card_filter]
  let p : ℕ → Prop := fun a => S.inLevel (u.1 + 1) a
  have hmem : ∀ a ∈ Multiset.filter p (m : Multiset ℕ), a ∈ BLevel S u := by
    intro a ha
    rw [Multiset.mem_filter] at ha
    exact mem_BLevel.mpr ⟨hm a ha.1, ha.2⟩
  have hsum := Multiset.sum_count_eq_card (s := BLevel S u)
    (m := Multiset.filter p (m : Multiset ℕ)) hmem
  rw [← hsum]
  apply Finset.sum_congr rfl
  intro a ha
  have hpa : p a := (mem_BLevel.mp ha).2
  rw [Multiset.count_filter]
  simp [hpa]

/-- The sum of all level multiplicities is the representation length. -/
theorem sum_symCount15_eq {S : NS} {r : ℕ} (m : Sym ℕ r)
    (hm : ∀ a ∈ m, a ∈ Bset S) :
    (∑ u : Fin S.q, symCount15 S u m) = r := by
  classical
  simp_rw [symCount15_eq_sum_BLevel m hm]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin S.q)) : Set (Fin S.q))
      (fun u => BLevel S u) := by
    intro u _ v _ huv
    change Disjoint (BLevel S u) (BLevel S v)
    rw [Finset.disjoint_left]
    intro a hau hav
    have h1 := (mem_BLevel.mp hau).2
    have h2 := (mem_BLevel.mp hav).2
    have hlevel := Section5.inLevel_unique h1 h2
    apply huv
    exact Fin.ext (by omega)
  have hunion : (Finset.univ : Finset (Fin S.q)).biUnion (fun u => BLevel S u) = Bset S := by
    ext a
    constructor
    · intro ha
      rcases Finset.mem_biUnion.mp ha with ⟨u, -, hau⟩
      exact (mem_BLevel.mp hau).1
    · intro ha
      obtain ⟨u, hu⟩ := exists_BLevel ha
      exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, hu⟩
  have hsw : (∑ u : Fin S.q, ∑ a ∈ BLevel S u, Multiset.count a (m : Multiset ℕ)) =
      ∑ a ∈ Bset S, Multiset.count a (m : Multiset ℕ) := by
    rw [← hunion]
    exact (Finset.sum_biUnion hdisj).symm
  rw [hsw]
  have hcard := Multiset.sum_count_eq_card (s := Bset S) (m := (m : Multiset ℕ)) hm
  rw [hcard]
  exact m.property

/-- Restrict a symmetric power to one level, as a multiset of that slice. -/
def splitMultiset15 (S : NS) (u : Fin S.q) {r : ℕ} (m : Sym ℕ r)
    (hm : ∀ a ∈ m, a ∈ Bset S) : Multiset ↥(BLevel S u) := by
  classical
  let p : ℕ → Prop := fun a => S.inLevel (u.1 + 1) a
  refine Multiset.pmap
    (fun a (ha : a ∈ Multiset.filter p (m : Multiset ℕ)) => ?_)
    (Multiset.filter p (m : Multiset ℕ)) (fun a ha => ha)
  rw [Multiset.mem_filter] at ha
  exact ⟨a, mem_BLevel.mpr ⟨hm a ha.1, ha.2⟩⟩

/-- Underlying multiset of a level split. -/
theorem splitMultiset15_map_val (S : NS) (u : Fin S.q) {r : ℕ} (m : Sym ℕ r)
    (hm : ∀ a ∈ m, a ∈ Bset S) :
    Multiset.map Subtype.val (splitMultiset15 S u m hm) =
      levelFilter15 S u (m : Multiset ℕ) := by
  classical
  unfold splitMultiset15 levelFilter15
  rw [Multiset.map_pmap]
  change Multiset.pmap (fun a (_ : a ∈ Multiset.filter
    (fun a => S.inLevel (u.1 + 1) a) (m : Multiset ℕ)) => a) _ _ = _
  rw [Multiset.pmap_eq_map]
  exact Multiset.map_id _

/-- Cardinality of a level split. -/
theorem splitMultiset15_card (S : NS) (u : Fin S.q) {r : ℕ} (m : Sym ℕ r)
    (hm : ∀ a ∈ m, a ∈ Bset S) :
    (splitMultiset15 S u m hm).card = symCount15 S u m := by
  classical
  unfold splitMultiset15 symCount15
  rw [Multiset.card_pmap, Multiset.countP_eq_card_filter]

/-- Split with the multiplicity prescribed by `τ`. -/
def splitSymFixed15 (S : NS) (τ : TypeVec S.q) (hr : tauR τ ≤ S.q)
    (m : Sym ℕ (tauR τ)) (hm : ∀ a ∈ m, a ∈ Bset S)
    (htype : idxOfSym15 S hr m = τ) (u : Fin S.q) :
    Sym ↥(BLevel S u) (τ u : ℕ) := by
  refine ⟨splitMultiset15 S u m hm, ?_⟩
  rw [splitMultiset15_card]
  have hval : (idxOfSym15 S hr m u : ℕ) = (τ u : ℕ) :=
    congrArg Fin.val (congrFun htype u)
  exact hval

/-- Underlying multiset of a fixed split. -/
theorem splitSymFixed15_map_val (S : NS) (τ : TypeVec S.q) (hr : tauR τ ≤ S.q)
    (m : Sym ℕ (tauR τ)) (hm : ∀ a ∈ m, a ∈ Bset S)
    (htype : idxOfSym15 S hr m = τ) (u : Fin S.q) :
    Multiset.map Subtype.val (splitSymFixed15 S τ hr m hm htype u :
      Multiset ↥(BLevel S u)) = levelFilter15 S u (m : Multiset ℕ) := by
  unfold splitSymFixed15
  exact splitMultiset15_map_val S u m hm

/-- Level splitting is injective on a fixed type. -/
theorem splitSymFixed15_injective (S : NS) (τ : TypeVec S.q) (hr : tauR τ ≤ S.q)
    {m m' : Sym ℕ (tauR τ)}
    (hm : ∀ a ∈ m, a ∈ Bset S) (hm' : ∀ a ∈ m', a ∈ Bset S)
    (htype : idxOfSym15 S hr m = τ) (htype' : idxOfSym15 S hr m' = τ)
    (h : ∀ u, splitSymFixed15 S τ hr m hm htype u =
      splitSymFixed15 S τ hr m' hm' htype' u) : m = m' := by
  classical
  have hfilter : ∀ u : Fin S.q,
      levelFilter15 S u (m : Multiset ℕ) = levelFilter15 S u (m' : Multiset ℕ) := by
    intro u
    have hsu := congrArg (fun s : Sym ↥(BLevel S u) (τ u : ℕ) =>
      (s : Multiset ↥(BLevel S u))) (h u)
    have hmv := congrArg (Multiset.map Subtype.val) hsu
    rw [splitSymFixed15_map_val, splitSymFixed15_map_val] at hmv
    exact hmv
  have hle : (m : Multiset ℕ) ≤ (m' : Multiset ℕ) := by
    rw [Multiset.le_iff_count]
    intro a
    by_cases ha : a ∈ (m : Multiset ℕ)
    · obtain ⟨u, hu⟩ := exists_BLevel (hm a ha)
      have hpa : S.inLevel (u.1 + 1) a := (mem_BLevel.mp hu).2
      have hc := congrArg (fun M : Multiset ℕ => Multiset.count a M) (hfilter u)
      rw [show Multiset.count a (levelFilter15 S u (m : Multiset ℕ)) =
          Multiset.count a (m : Multiset ℕ) from by
        unfold levelFilter15
        rw [Multiset.count_filter]
        simp [hpa],
        show Multiset.count a (levelFilter15 S u (m' : Multiset ℕ)) =
          Multiset.count a (m' : Multiset ℕ) from by
        unfold levelFilter15
        rw [Multiset.count_filter]
        simp [hpa]] at hc
      exact le_of_eq hc
    · have hcount0 : Multiset.count a (m : Multiset ℕ) = 0 := by
        rw [Multiset.count_eq_zero]
        exact ha
      rw [hcount0]
      exact Nat.zero_le _
  have hcardle : (m' : Multiset ℕ).card ≤ (m : Multiset ℕ).card := by
    rw [show (m' : Multiset ℕ).card = tauR τ from m'.property,
      show (m : Multiset ℕ).card = tauR τ from m.property]
  exact Subtype.ext (Multiset.eq_of_le_of_card_le hle hcardle)

/-- Product target: one symmetric power per active level. -/
abbrev TypeTarget (S : NS) (τ : TypeVec S.q) : Type :=
  ∀ u : Fin S.q, Sym ↥(BLevel S u) (τ u : ℕ)

/-- Tuple of level-split symmetric powers. -/
def tupleOfSym15 (S : NS) (τ : TypeVec S.q) (hr : tauR τ ≤ S.q)
    (m : Sym ℕ (tauR τ)) (hm : ∀ a ∈ m, a ∈ Bset S)
    (htype : idxOfSym15 S hr m = τ) : TypeTarget S τ :=
  fun u => splitSymFixed15 S τ hr m hm htype u

/-- Product-of-binomials capacity for all multisets of one fixed type. -/
theorem cap_card_le15 (S : NS) (τ : TypeVec S.q) (hr : tauR τ ≤ S.q)
    (U : Finset (Sym ℕ (tauR τ)))
    (hm : ∀ m ∈ U, ∀ a ∈ m, a ∈ Bset S)
    (htype : ∀ m ∈ U, idxOfSym15 S hr m = τ) :
    U.card ≤ cap (semProfile S) τ := by
  classical
  by_cases hUempty : U = ∅
  · simp [hUempty]
  · obtain ⟨m0, hm0⟩ := Finset.nonempty_iff_ne_empty.mpr hUempty
    let fallback : TypeTarget S τ := tupleOfSym15 S τ hr m0 (hm m0 hm0) (htype m0 hm0)
    let f : Sym ℕ (tauR τ) → TypeTarget S τ := fun m =>
      if hU : m ∈ U then tupleOfSym15 S τ hr m (hm m hU) (htype m hU) else fallback
    have hmaps : Set.MapsTo f ↑U ↑(Finset.univ : Finset (TypeTarget S τ)) := by
      intro m _
      simp
    have hinj : Set.InjOn f ↑U := by
      intro m hmU m' hmU' hff
      have hmUm : m ∈ U := hmU
      have hmUm' : m' ∈ U := hmU'
      have hfm : f m = tupleOfSym15 S τ hr m (hm m hmUm) (htype m hmUm) := by
        simp [f, hmUm]
      have hfm' : f m' = tupleOfSym15 S τ hr m' (hm m' hmUm') (htype m' hmUm') := by
        simp [f, hmUm']
      rw [hfm, hfm'] at hff
      exact splitSymFixed15_injective S τ hr (hm m hmUm) (hm m' hmUm')
        (htype m hmUm) (htype m' hmUm') (fun u => congrFun hff u)
    have hle := Finset.card_le_card_of_injOn f hmaps hinj
    rw [Finset.card_univ] at hle
    refine hle.trans ?_
    unfold TypeTarget
    change Fintype.card (∀ u : Fin S.q, Sym ↥(BLevel S u) (τ u : ℕ)) ≤
      ∏ u : Fin S.q, if (τ u : ℕ) = 0 then 1 else
        Nat.choose (Paper12.TypeWindow.bOf (semProfile S) u + (τ u : ℕ) - 1) (τ u : ℕ)
    rw [Fintype.card_pi]
    apply Finset.prod_le_prod
    intro u _
    rw [Sym.card_sym_eq_choose, Fintype.card_coe, BLevel_card]
    by_cases hz : (τ u : ℕ) = 0 <;> simp [hz]


/-- A symmetric-power representative attached to a realized-fibre element. -/
def fibreSym (S : NS) (τ : TypeVec S.q) (j x : ℕ) : Sym ℕ (tauR τ) :=
  dite (x ∈ RealizedFibre S τ j)
    (fun hx => Sym.mk (fibreRep S τ j x) (fibreRep_spec hx).2.2.2.1.symm)
    (fun _ => default)

/-- Underlying multiset of `fibreSym` on its domain. -/
theorem fibreSym_val {S : NS} {τ : TypeVec S.q} {j x : ℕ}
    (hx : x ∈ RealizedFibre S τ j) :
    (fibreSym S τ j x : Multiset ℕ) = fibreRep S τ j x := by
  rw [fibreSym, dif_pos hx]
  exact Sym.coe_mk _ _

/-- The type fibre with every active-level multiplicity fixed. -/
def TypedFibre (S : NS) (τ : TypeVec S.q) (j : ℕ) : Finset ℕ := by
  classical
  exact (RealizedFibre S τ j).filter (fun x =>
    ∀ u : Fin S.q, symCount15 S u (fibreSym S τ j x) = (τ u : ℕ))

/-- Expanded membership in `TypedFibre`. -/
theorem mem_TypedFibre {S : NS} {τ : TypeVec S.q} {j x : ℕ} :
    x ∈ TypedFibre S τ j ↔ x ∈ RealizedFibre S τ j ∧
      ∀ u : Fin S.q, symCount15 S u (fibreSym S τ j x) = (τ u : ℕ) := by
  classical
  simp [TypedFibre]

/-- The canonical symmetric representative has exactly the prescribed type. -/
theorem fibreSym_type {S : NS} {τ : TypeVec S.q} {j x : ℕ}
    (hr : tauR τ ≤ S.q) (hx : x ∈ TypedFibre S τ j) :
    idxOfSym15 S hr (fibreSym S τ j x) = τ := by
  funext u
  apply Fin.ext
  exact (mem_TypedFibre.mp hx).2 u

/-- Capacity of an actual type fibre. -/
theorem typedFibre_card_le_cap (S : NS) (τ : TypeVec S.q) (j : ℕ)
    (hr : tauR τ ≤ S.q) :
    (TypedFibre S τ j).card ≤ cap (semProfile S) τ := by
  classical
  let f : ℕ → Sym ℕ (tauR τ) := fibreSym S τ j
  have hinj : Set.InjOn f ↑(TypedFibre S τ j) := by
    intro x hx y hy hxy
    have hxR := (mem_TypedFibre.mp hx).1
    have hyR := (mem_TypedFibre.mp hy).1
    have hmx : (f : ℕ → Sym ℕ (tauR τ)) x = fibreSym S τ j x := rfl
    have hmy : (f : ℕ → Sym ℕ (tauR τ)) y = fibreSym S τ j y := rfl
    rw [hmx, hmy] at hxy
    have hreps : fibreRep S τ j x = fibreRep S τ j y := by
      rw [← fibreSym_val hxR, ← fibreSym_val hyR, hxy]
    calc
      x = (fibreRep S τ j x).sum := (fibreRep_spec hxR).2.1.symm
      _ = (fibreRep S τ j y).sum := by rw [hreps]
      _ = y := fibreRep_spec hyR |>.2.1
  have hcard : ((TypedFibre S τ j).image f).card = (TypedFibre S τ j).card :=
    Finset.card_image_of_injOn hinj
  rw [← hcard]
  apply cap_card_le15 S τ hr
  · intro m hm
    rcases Finset.mem_image.mp hm with ⟨x, hx, rfl⟩
    have hxR := (mem_TypedFibre.mp hx).1
    change ∀ a ∈ (fibreSym S τ j x : Multiset ℕ), a ∈ Bset S
    rw [fibreSym_val hxR]
    exact (fibreRep_spec hxR).2.2.1
  · intro m hm
    rcases Finset.mem_image.mp hm with ⟨x, hx, rfl⟩
    exact fibreSym_type hr hx

/-- `lem:offsetwidth`, now with both the offset and type-capacity bounds
proved for the actual fibre. -/
theorem typedFibre_card_le_min (S : NS) (τ : TypeVec S.q) (j : ℕ)
    (hr : tauR τ ≤ S.q) :
    (TypedFibre S τ j).card ≤ min (cap (semProfile S) τ) (offsetWidth S τ j) := by
  apply lem_offsetwidth_of_injective S (semProfile S) τ j (TypedFibre S τ j)
    (fibreOffset S τ) ?_ ?_ (typedFibre_card_le_cap S τ j hr)
  · intro x hx
    exact fibreOffset_mem_offsetSet (mem_TypedFibre.mp hx).1
  · intro x hx y hy hxy
    apply Nat.cast_injective (R := ℤ)
    unfold fibreOffset at hxy
    linarith

end

end NumericalSemigroup.Paper15.LP
