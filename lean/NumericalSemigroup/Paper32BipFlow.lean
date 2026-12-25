import Mathlib

/-!
# Finite bipartite `b`-matching flows: weak duality and the min-cut theorem

We define feasible integer bipartite flows with source/target capacities and
infinite arc capacities, their maximum value, and cut capacities.  Weak
duality and the existence of an optimal flow are proved unconditionally.
The attainment of a minimum cut (the max-flow min-cut theorem) is proved
from Hall's theorem in the finite bipartite case.
-/

open scoped BigOperators

namespace NumericalSemigroup
namespace Paper32

section BipFlow

variable {P C : Type*} [Fintype P] [DecidableEq P] [Fintype C] [DecidableEq C]

/-- Feasible integral bipartite flow. -/
def IsBipFlow (capP : P → ℕ) (capC : C → ℕ) (R : P → C → Prop)
    (f : P → C → ℕ) : Prop :=
  (∀ p c, ¬ R p c → f p c = 0) ∧
  (∀ p, (∑ c, f p c) ≤ capP p) ∧
  (∀ c, (∑ p, f p c) ≤ capC c)

/-- Value of a bipartite flow. -/
def bipFlowValue (f : P → C → ℕ) : ℕ := ∑ p, ∑ c, f p c

/-- Total source capacity. -/
def totalCapP (capP : P → ℕ) : ℕ := ∑ p, capP p

lemma zero_isBipFlow (capP : P → ℕ) (capC : C → ℕ) (R : P → C → Prop) :
    IsBipFlow capP capC R (fun _ _ => 0) := by
  constructor
  · intro p c _; rfl
  · constructor <;> simp

lemma bipFlowValue_le_total (capP : P → ℕ) (capC : C → ℕ) (R : P → C → Prop)
    {f : P → C → ℕ} (hf : IsBipFlow capP capC R f) :
    bipFlowValue f ≤ totalCapP capP := by
  unfold bipFlowValue totalCapP
  exact Finset.sum_le_sum (fun p _ => hf.2.1 p)

/-- Maximum integral bipartite flow value. -/
noncomputable def bipMaxFlow (capP : P → ℕ) (capC : C → ℕ) (R : P → C → Prop) : ℕ :=
  by classical
     exact Nat.findGreatest
       (fun v => ∃ f : P → C → ℕ, IsBipFlow capP capC R f ∧ bipFlowValue f = v)
       (totalCapP capP)

lemma bipMaxFlow_spec (capP : P → ℕ) (capC : C → ℕ) (R : P → C → Prop) :
    ∃ f : P → C → ℕ, IsBipFlow capP capC R f ∧
      bipFlowValue f = bipMaxFlow capP capC R := by
  classical
  let Q : ℕ → Prop := fun v => ∃ f : P → C → ℕ, IsBipFlow capP capC R f ∧ bipFlowValue f = v
  have h0 : Q 0 := ⟨fun _ _ => 0, zero_isBipFlow capP capC R, by simp [bipFlowValue]⟩
  exact Nat.findGreatest_spec (m := 0) (n := totalCapP capP) (Nat.zero_le _) h0

lemma bipFlowValue_le_max (capP : P → ℕ) (capC : C → ℕ) (R : P → C → Prop)
    {f : P → C → ℕ} (hf : IsBipFlow capP capC R f) :
    bipFlowValue f ≤ bipMaxFlow capP capC R := by
  classical
  unfold bipMaxFlow
  exact Nat.le_findGreatest (bipFlowValue_le_total capP capC R hf) ⟨f, hf, rfl⟩

lemma bipMaxFlow_le_of_bound (capP : P → ℕ) (capC : C → ℕ) (R : P → C → Prop)
    {K : ℕ} (h : ∀ f, IsBipFlow capP capC R f → bipFlowValue f ≤ K) :
    bipMaxFlow capP capC R ≤ K := by
  classical
  rcases bipMaxFlow_spec capP capC R with ⟨f, hf, hval⟩
  rw [← hval]
  exact h f hf

/-- Capacity of the cut `Y ⊆ C` (targets on the source side). -/
noncomputable def bipCutVal (capP : P → ℕ) (capC : C → ℕ) (R : P → C → Prop)
    (Y : Finset C) : ℕ :=
  by classical
     exact (∑ p : P, if ∃ c : C, c ∉ Y ∧ R p c then capP p else 0) + ∑ c ∈ Y, capC c

/-- Weak duality: every feasible flow is bounded by every cut. -/
theorem bipFlowValue_le_cut (capP : P → ℕ) (capC : C → ℕ) (R : P → C → Prop)
    {f : P → C → ℕ} (hf : IsBipFlow capP capC R f) (Y : Finset C) :
    bipFlowValue f ≤ bipCutVal capP capC R Y := by
  classical
  let A : Finset P := Finset.univ.filter (fun p : P => ∃ c : C, c ∉ Y ∧ R p c)
  let B : Finset P := Finset.univ.filter (fun p : P => ¬ ∃ c : C, c ∉ Y ∧ R p c)
  have hAB : bipFlowValue f = (∑ p ∈ A, ∑ c, f p c) + ∑ p ∈ B, ∑ c, f p c := by
    unfold bipFlowValue
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun p : P => ∃ c : C, c ∉ Y ∧ R p c) (f := fun p => ∑ c, f p c)]
  have hA : ∑ p ∈ A, ∑ c, f p c ≤
      ∑ p : P, if ∃ c : C, c ∉ Y ∧ R p c then capP p else 0 := by
    calc
      ∑ p ∈ A, ∑ c, f p c ≤ ∑ p ∈ A, capP p :=
        Finset.sum_le_sum (fun p _ => hf.2.1 p)
      _ = ∑ p : P, if ∃ c : C, c ∉ Y ∧ R p c then capP p else 0 := by
        rw [← Finset.sum_filter]
  have hpc : ∀ p ∈ B, ∀ c, c ∉ Y → f p c = 0 := by
    intro p hp c hc
    have hpB := (Finset.mem_filter.mp hp).2
    apply hf.1
    intro hR
    exact hpB ⟨c, hc, hR⟩
  have hB : ∑ p ∈ B, ∑ c, f p c ≤ ∑ c ∈ Y, capC c := by
    calc
      ∑ p ∈ B, ∑ c, f p c = ∑ p ∈ B, ∑ c ∈ Y, f p c := by
        apply Finset.sum_congr rfl
        intro p hp
        symm
        apply Finset.sum_subset (Finset.subset_univ Y)
        intro c _ hc
        have hcn : c ∉ Y := by simpa using hc
        exact hpc p hp c hcn
      _ = ∑ c ∈ Y, ∑ p ∈ B, f p c := Finset.sum_comm
      _ ≤ ∑ c ∈ Y, ∑ p : P, f p c := by
        apply Finset.sum_le_sum
        intro c _
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
          (fun p _ _ => Nat.zero_le _)
      _ ≤ ∑ c ∈ Y, capC c :=
        Finset.sum_le_sum (fun c _ => hf.2.2 c)
  rw [hAB]
  unfold bipCutVal
  exact add_le_add hA hB

/-- Unconditional weak-duality form: the max flow is bounded by every cut. -/
theorem bipMaxFlow_le_cut (capP : P → ℕ) (capC : C → ℕ) (R : P → C → Prop)
    (Y : Finset C) :
    bipMaxFlow capP capC R ≤ bipCutVal capP capC R Y := by
  rcases bipMaxFlow_spec capP capC R with ⟨f, hf, hval⟩
  rw [← hval]
  exact bipFlowValue_le_cut capP capC R hf Y


lemma zero_col_le_total {P C : Type*} [Fintype P] [DecidableEq P]
    [Fintype C] [DecidableEq C]
    (capP : P → ℕ) (capC : C → ℕ) (R : P → C → Prop) {f : P → C → ℕ}
    (hf : IsBipFlow capP capC R f) (c : C) :
    (∑ p, f p c) ≤ totalCapP capP := by
  calc
    (∑ p, f p c) ≤ ∑ p, ∑ c', f p c' := by
      apply Finset.sum_le_sum
      intro p _
      exact Finset.single_le_sum (fun c' _ => Nat.zero_le (f p c'))
        (Finset.mem_univ c)
    _ = bipFlowValue f := rfl
    _ ≤ totalCapP capP := bipFlowValue_le_total capP capC R hf

/-- The finite bipartite max-flow min-cut statement: some cut attains the
maximum flow value.  (All upper bounds are already proved above.) -/
structure BipMinCut (capP : P → ℕ) (capC : C → ℕ) (R : P → C → Prop) : Prop where
  exists_cut_eq : ∃ Y : Finset C,
    bipCutVal capP capC R Y = bipMaxFlow capP capC R

end BipFlow

section CloneFacts

variable {P C : Type*} [Fintype P] [DecidableEq P] [Fintype C] [DecidableEq C]

abbrev CloneL (P : Type*) [Fintype P] (capP : P → ℕ) := Σ p : P, Fin (capP p)
abbrev CloneR (C : Type*) [Fintype C] (capC : C → ℕ) := Σ c : C, Fin (capC c)

lemma card_cloneL_fiber (capP : P → ℕ) (p : P) :
    (Finset.univ.filter (fun x : CloneL P capP => x.1 = p)).card = capP p := by
  classical
  have himg : Finset.univ.filter (fun x : CloneL P capP => x.1 = p) =
      Finset.univ.image (fun i : Fin (capP p) => (⟨p, i⟩ : CloneL P capP)) := by
    ext x
    constructor
    · intro hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rcases x with ⟨p', i⟩
      simp only at hx
      subst hx
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    · intro hx
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
      obtain ⟨i, rfl⟩ := hx
      simp
  rw [himg, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    injection hab

lemma card_cloneR_fiber (capC : C → ℕ) (c : C) :
    (Finset.univ.filter (fun y : CloneR C capC => y.1 = c)).card = capC c := by
  classical
  have himg : Finset.univ.filter (fun y : CloneR C capC => y.1 = c) =
      Finset.univ.image (fun i : Fin (capC c) => (⟨c, i⟩ : CloneR C capC)) := by
    ext y
    constructor
    · intro hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      rcases y with ⟨c', i⟩
      simp only at hy
      subst hy
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    · intro hy
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hy
      obtain ⟨i, rfl⟩ := hy
      simp
  rw [himg, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    injection hab

def flowOfMatch (capP : P → ℕ) (capC : C → ℕ)
    (dom : Finset (CloneL P capP)) (ψ : CloneL P capP → CloneR C capC)
    (p : P) (c : C) : ℕ :=
  (dom.filter (fun x => x.1 = p ∧ (ψ x).1 = c)).card

lemma flowOfMatch_row (capP : P → ℕ) (capC : C → ℕ)
    (dom : Finset (CloneL P capP)) (ψ : CloneL P capP → CloneR C capC) (p : P) :
    (∑ c, flowOfMatch capP capC dom ψ p c) =
      (dom.filter (fun x => x.1 = p)).card := by
  classical
  let s := dom.filter (fun x : CloneL P capP => x.1 = p)
  have h := Finset.card_eq_sum_card_fiberwise (s := s) (t := (Finset.univ : Finset C))
    (f := fun x : CloneL P capP => (ψ x).1)
    (fun x _ => Finset.mem_univ _)
  rw [h]
  apply Finset.sum_congr rfl
  intro c _
  unfold flowOfMatch
  congr 1
  ext x
  simp only [Finset.mem_filter, s]
  tauto

lemma flowOfMatch_col (capP : P → ℕ) (capC : C → ℕ)
    (dom : Finset (CloneL P capP)) (ψ : CloneL P capP → CloneR C capC) (c : C) :
    (∑ p, flowOfMatch capP capC dom ψ p c) =
      (dom.filter (fun x => (ψ x).1 = c)).card := by
  classical
  let s := dom.filter (fun x : CloneL P capP => (ψ x).1 = c)
  have h := Finset.card_eq_sum_card_fiberwise (s := s) (t := (Finset.univ : Finset P))
    (f := fun x : CloneL P capP => x.1)
    (fun x _ => Finset.mem_univ _)
  rw [h]
  apply Finset.sum_congr rfl
  intro p _
  unfold flowOfMatch
  congr 1
  ext x
  simp only [Finset.mem_filter, s]
  tauto

lemma flowOfMatch_value (capP : P → ℕ) (capC : C → ℕ)
    (dom : Finset (CloneL P capP)) (ψ : CloneL P capP → CloneR C capC) :
    bipFlowValue (flowOfMatch capP capC dom ψ) = dom.card := by
  classical
  unfold bipFlowValue
  calc (∑ p : P, ∑ c : C, flowOfMatch capP capC dom ψ p c)
      = ∑ p : P, (dom.filter (fun x : CloneL P capP => x.1 = p)).card := by
        apply Finset.sum_congr rfl
        intro p _
        exact flowOfMatch_row capP capC dom ψ p
    _ = dom.card := by
        have h := Finset.card_eq_sum_card_fiberwise (s := dom)
          (t := (Finset.univ : Finset P)) (f := fun x : CloneL P capP => x.1)
          (fun x _ => Finset.mem_univ _)
        rw [h]


lemma flowOfMatch_isBipFlow (capP : P → ℕ) (capC : C → ℕ) (R : P → C → Prop)
    (dom : Finset (CloneL P capP)) (ψ : CloneL P capP → CloneR C capC)
    (hψinj : Set.InjOn ψ dom)
    (hAdj : ∀ x ∈ dom, R x.1 (ψ x).1) :
    IsBipFlow capP capC R (flowOfMatch capP capC dom ψ) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro p c hnot
    unfold flowOfMatch
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx hcond
    obtain ⟨h1, h2⟩ := hcond
    exact hnot (by rw [← h1, ← h2]; exact hAdj x hx)
  · intro p
    rw [flowOfMatch_row]
    calc (dom.filter (fun x : CloneL P capP => x.1 = p)).card
        ≤ (Finset.univ.filter (fun x : CloneL P capP => x.1 = p)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ dom))
      _ = capP p := card_cloneL_fiber capP p
  · intro c
    rw [flowOfMatch_col]
    have himg : (Finset.image ψ (dom.filter (fun x : CloneL P capP => (ψ x).1 = c))).card
        = (dom.filter (fun x : CloneL P capP => (ψ x).1 = c)).card := by
      apply Finset.card_image_of_injOn
      exact hψinj.mono (Finset.filter_subset _ _)
    rw [← himg]
    calc (Finset.image ψ (dom.filter (fun x : CloneL P capP => (ψ x).1 = c))).card
        ≤ (Finset.univ.filter (fun y : CloneR C capC => y.1 = c)).card := by
          apply Finset.card_le_card
          intro y hy
          simp only [Finset.mem_image] at hy
          obtain ⟨x, hx, rfl⟩ := hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact (Finset.mem_filter.mp hx).2
      _ = capC c := card_cloneR_fiber capC c

theorem exists_isBipFlow_ge_of_cuts
    (capP : P → ℕ) (capC : C → ℕ) (R : P → C → Prop) (K : ℕ)
    (hK : ∀ Y : Finset C, K ≤ bipCutVal capP capC R Y) :
    ∃ f : P → C → ℕ, IsBipFlow capP capC R f ∧ K ≤ bipFlowValue f := by
  classical
  rcases Nat.eq_zero_or_pos K with hK0 | hKpos
  · subst hK0
    exact ⟨fun _ _ => 0, zero_isBipFlow _ _ _, by simp [bipFlowValue]⟩
  have hKle : K ≤ totalCapP capP := by
    have h0 := hK ∅
    have h1 : bipCutVal capP capC R ∅ ≤ totalCapP capP := by
      unfold bipCutVal totalCapP
      have hsum : (∑ p : P, if ∃ c : C, c ∉ (∅ : Finset C) ∧ R p c then capP p else 0)
          ≤ ∑ p : P, capP p := by
        apply Finset.sum_le_sum
        intro p _
        split_ifs <;> simp
      have hzero : ∑ c ∈ (∅ : Finset C), capC c = 0 := by simp
      omega
    omega
  let L := CloneL P capP
  let Rc := CloneR C capC
  let Adj : L → Rc → Prop := fun x y => R x.1 y.1
  let d : ℕ := totalCapP capP - K
  have hcardL : Fintype.card L = totalCapP capP := by
    simp [L, CloneL, Fintype.card_sigma, totalCapP]
  -- Hall-type inequality on clones
  have hHall0 : ∀ A : Finset L, A.card ≤
      (Finset.univ.filter (fun y : Rc => ∃ x ∈ A, Adj x y)).card + d := by
    intro A
    let B : Finset P := Finset.univ.filter (fun p => ∃ i : Fin (capP p), (⟨p, i⟩ : L) ∈ A)
    let Y : Finset C := Finset.univ.filter (fun c => ∃ p ∈ B, R p c)
    have hAcardB : A.card ≤ ∑ p ∈ B, capP p := by
      have hrow := Finset.card_eq_sum_card_fiberwise (s := A) (t := (Finset.univ : Finset P))
        (f := fun x : L => x.1) (fun x _ => Finset.mem_univ _)
      rw [hrow]
      calc (∑ p : P, (A.filter (fun x : L => x.1 = p)).card)
          ≤ ∑ p : P, if (∃ i : Fin (capP p), (⟨p, i⟩ : L) ∈ A) then capP p else 0 := by
            apply Finset.sum_le_sum
            intro p _
            split_ifs with hp
            · calc (A.filter (fun x : L => x.1 = p)).card
                  ≤ (Finset.univ.filter (fun x : L => x.1 = p)).card :=
                    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ A))
                _ = capP p := card_cloneL_fiber capP p
            · have hset : A.filter (fun x : L => x.1 = p) = ∅ := by
                rw [Finset.filter_eq_empty_iff]
                intro x hx hxp
                subst hxp
                exact hp ⟨x.2, hx⟩
              rw [hset]
              simp
        _ = ∑ p ∈ B, capP p := by
            rw [← Finset.sum_filter]
    have hNcard : (Finset.univ.filter (fun y : Rc => ∃ x ∈ A, Adj x y)).card =
        ∑ c ∈ Y, capC c := by
      have hNset : (Finset.univ.filter (fun y : Rc => ∃ x ∈ A, Adj x y)) =
          Finset.univ.filter (fun y : Rc => y.1 ∈ Y) := by
        ext y
        simp only [Y, B, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨x, hx, hR⟩
          exact ⟨x.1, ⟨x.2, hx⟩, hR⟩
        · rintro ⟨p, ⟨i, hi⟩, hR⟩
          exact ⟨⟨p, i⟩, hi, hR⟩
      rw [hNset]
      have hfib := Finset.card_eq_sum_card_fiberwise
        (s := Finset.univ.filter (fun y : Rc => y.1 ∈ Y))
        (t := (Finset.univ : Finset C)) (f := fun y : Rc => y.1)
        (fun y _ => Finset.mem_univ _)
      rw [hfib]
      calc (∑ c : C, ((Finset.univ.filter (fun y : Rc => y.1 ∈ Y)).filter
              (fun y : Rc => y.1 = c)).card)
          = ∑ c : C, if c ∈ Y then capC c else 0 := by
            apply Finset.sum_congr rfl
            intro c _
            by_cases hc : c ∈ Y
            · rw [if_pos hc]
              have hset : ((Finset.univ.filter (fun y : Rc => y.1 ∈ Y)).filter
                  (fun y : Rc => y.1 = c)) =
                  (Finset.univ.filter (fun y : Rc => y.1 = c)) := by
                ext y
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · intro h; exact h.2
                · intro h; exact ⟨by rw [h]; exact hc, h⟩
              rw [hset]
              exact card_cloneR_fiber capC c
            · rw [if_neg hc]
              have hset : ((Finset.univ.filter (fun y : Rc => y.1 ∈ Y)).filter
                  (fun y : Rc => y.1 = c)) = ∅ := by
                rw [Finset.filter_eq_empty_iff]
                intro y hy hyc
                exact hc (by rw [← hyc]; exact (Finset.mem_filter.mp hy).2)
              rw [hset]
              simp
        _ = ∑ c ∈ Y, capC c := by
            rw [← Finset.sum_filter]
            congr 1
            ext c
            simp [Y, Finset.mem_filter]
    let W : ℕ := ∑ p : P, if (∃ c : C, c ∉ Y ∧ R p c) then capP p else 0
    let W' : ℕ := ∑ p : P, if (¬ ∃ c : C, c ∉ Y ∧ R p c) then capP p else 0
    have hcut : bipCutVal capP capC R Y = W + ∑ c ∈ Y, capC c := by
      unfold bipCutVal W
      rfl
    have hsplit : totalCapP capP = W + W' := by
      unfold totalCapP W W'
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p _
      by_cases hp : ∃ c : C, c ∉ Y ∧ R p c <;> simp [hp]
    have hBsub : ∑ p ∈ B, capP p ≤ W' := by
      have hsub : B ⊆ Finset.univ.filter (fun p : P => ¬ ∃ c : C, c ∉ Y ∧ R p c) := by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro hcon
        obtain ⟨c, hcY, hR⟩ := hcon
        have : c ∈ Y := by
          simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨p, hp, hR⟩
        exact hcY this
      calc ∑ p ∈ B, capP p
          ≤ ∑ p ∈ Finset.univ.filter (fun p : P => ¬ ∃ c : C, c ∉ Y ∧ R p c), capP p :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
        _ = W' := by
            unfold W'
            rw [← Finset.sum_filter]
    have hWcut : K ≤ W + (∑ c ∈ Y, capC c) := by
      have := hK Y
      rwa [hcut] at this
    have hWA : W + A.card ≤ totalCapP capP := by
      omega
    have hNcard' := hNcard
    have hgoal := hNcard
    -- final arithmetic
    have h1 : A.card + K ≤ totalCapP capP + (∑ c ∈ Y, capC c) := by
      omega
    have hNc := hNcard
    change A.card ≤ (Finset.univ.filter (fun y : Rc => ∃ x ∈ A, Adj x y)).card + d
    omega
  -- extend Hall relation with d dummies
  let r : L → (Rc ⊕ Fin d) → Prop := fun x y =>
    match y with
    | Sum.inl y' => Adj x y'
    | Sum.inr _ => True
  have hHall : ∀ A : Finset L,
      A.card ≤ (Finset.univ.filter (fun y : Rc ⊕ Fin d => ∃ x ∈ A, r x y)).card := by
    intro A
    by_cases hAempty : A = ∅
    · subst hAempty
      simp
    have hne : A.Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]
      exact hAempty
    have hbase := hHall0 A
    have hcard : (Finset.univ.filter (fun y : Rc ⊕ Fin d => ∃ x ∈ A, r x y)).card
        = (Finset.univ.filter (fun y : Rc => ∃ x ∈ A, Adj x y)).card + d := by
      let S1 : Finset (Rc ⊕ Fin d) :=
        (Finset.univ.filter (fun y : Rc => ∃ x ∈ A, Adj x y)).image Sum.inl
      let S2 : Finset (Rc ⊕ Fin d) :=
        (Finset.univ : Finset (Fin d)).image Sum.inr
      have heq : (Finset.univ.filter (fun y : Rc ⊕ Fin d => ∃ x ∈ A, r x y)) = S1 ∪ S2 := by
        ext y
        rcases y with y' | i
        · constructor
          · intro hy
            rw [Finset.mem_filter] at hy
            rcases hy.2 with ⟨x, hx, hr⟩
            rw [Finset.mem_union]
            left
            rw [Finset.mem_image]
            refine ⟨y', ?_, rfl⟩
            rw [Finset.mem_filter]
            exact ⟨Finset.mem_univ _, x, hx, hr⟩
          · intro hy
            rw [Finset.mem_union] at hy
            rcases hy with h1 | h2
            · rw [Finset.mem_image] at h1
              obtain ⟨z, hz, hzy⟩ := h1
              rw [Finset.mem_filter] at hz
              rcases hz.2 with ⟨x, hx, hr⟩
              have hzy' : z = y' := Sum.inl.inj hzy
              subst hzy'
              rw [Finset.mem_filter]
              exact ⟨Finset.mem_univ _, x, hx, hr⟩
            · rw [Finset.mem_image] at h2
              obtain ⟨j, _, hj⟩ := h2
              exact absurd hj (by simp)
        · constructor
          · intro _
            rw [Finset.mem_union]
            right
            rw [Finset.mem_image]
            exact ⟨i, Finset.mem_univ _, rfl⟩
          · intro _
            rw [Finset.mem_filter]
            obtain ⟨x0, hx0⟩ := hne
            exact ⟨Finset.mem_univ _, x0, hx0, trivial⟩
      rw [heq]
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        rw [Finset.mem_image] at hy1 hy2
        obtain ⟨z, _, rfl⟩ := hy1
        obtain ⟨i, _, hi⟩ := hy2
        simp at hi
      rw [Finset.card_union_of_disjoint hdisj]
      congr 1
      · rw [Finset.card_image_of_injective]
        intro a b hab
        exact Sum.inl.inj hab
      · rw [Finset.card_image_of_injective]
        · simp
        · intro a b hab
          exact Sum.inr.inj hab
    rw [hcard]
    omega
  have hHallEx := (Fintype.all_card_le_filter_rel_iff_exists_injective r).mp hHall
  obtain ⟨φ, hφinj, hφrel⟩ := hHallEx
  let dom : Finset L := Finset.univ.filter (fun x : L => ∃ y : Rc, φ x = Sum.inl y)
  let comp : Finset L := Finset.univ.filter (fun x : L => ¬ ∃ y : Rc, φ x = Sum.inl y)
  have hdomcard : K ≤ dom.card := by
    have hsplit : dom.card + comp.card = totalCapP capP := by
      have h := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset L)) (p := fun x : L => ∃ y : Rc, φ x = Sum.inl y)
      rw [h, Finset.card_univ, hcardL]
    have hcomp_card : comp.card ≤ d := by
      let hcase : ∀ x : comp, ∃ i : Fin d, φ x.1 = Sum.inr i := by
        intro x
        have hx := (Finset.mem_filter.mp x.2).2
        cases h : φ x.1 with
        | inl y => exact absurd ⟨y, h⟩ hx
        | inr i => exact ⟨i, rfl⟩
      let f : comp → Fin d := fun x => Classical.choose (hcase x)
      have hfspec : ∀ x : comp, φ x.1 = Sum.inr (f x) := fun x => Classical.choose_spec (hcase x)
      have hfinj : Function.Injective f := by
        intro x y hxy
        apply Subtype.ext
        apply hφinj
        rw [hfspec x, hfspec y, hxy]
      have h1 : Fintype.card comp ≤ Fintype.card (Fin d) :=
        Fintype.card_le_of_injective f hfinj
      simpa using h1
    omega
  have hdomne : dom.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro h0
    have : dom.card = 0 := by simp [h0]
    omega
  have hRcne : Nonempty Rc := by
    obtain ⟨x, hx⟩ := hdomne
    obtain ⟨y, _⟩ := (Finset.mem_filter.mp hx).2
    exact ⟨y⟩
  let ψ : L → Rc := fun x =>
    if h : ∃ y : Rc, φ x = Sum.inl y then Classical.choose h else Classical.choice hRcne
  have hψspec : ∀ x ∈ dom, φ x = Sum.inl (ψ x) := by
    intro x hx
    have h : ∃ y : Rc, φ x = Sum.inl y := (Finset.mem_filter.mp hx).2
    simp only [ψ, dif_pos h]
    exact Classical.choose_spec h
  have hψinj : Set.InjOn ψ dom := by
    intro x hx y hy hxy
    apply hφinj
    rw [hψspec x hx, hψspec y hy, hxy]
  have hψadj : ∀ x ∈ dom, R x.1 (ψ x).1 := by
    intro x hx
    have hrel := hφrel x
    rw [hψspec x hx] at hrel
    simpa [r, Adj] using hrel
  refine ⟨flowOfMatch capP capC dom ψ,
    flowOfMatch_isBipFlow capP capC R dom ψ hψinj hψadj, ?_⟩
  rw [flowOfMatch_value]
  exact hdomcard


theorem bipMinCut_proved (capP : P → ℕ) (capC : C → ℕ) (R : P → C → Prop) :
    BipMinCut capP capC R := by
  classical
  obtain ⟨Y0, _, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (Finset C))
    (fun Y => bipCutVal capP capC R Y) ⟨∅, Finset.mem_univ _⟩
  have hle : ∀ Y : Finset C, bipCutVal capP capC R Y0 ≤ bipCutVal capP capC R Y :=
    fun Y => hmin Y (Finset.mem_univ Y)
  obtain ⟨f, hf, hval⟩ := exists_isBipFlow_ge_of_cuts capP capC R
    (bipCutVal capP capC R Y0) hle
  exact ⟨Y0, le_antisymm (le_trans hval (bipFlowValue_le_max capP capC R hf))
    (bipMaxFlow_le_cut capP capC R Y0)⟩

end CloneFacts


end Paper32
end NumericalSemigroup
