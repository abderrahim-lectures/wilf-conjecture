import NumericalSemigroup.Basic
import NumericalSemigroup.Paper28MatchingWall
import NumericalSemigroup.Paper32BipFlow

/-!
# Paper 32, value-level relaxation: definitions and foundational lemmas

* `bAllowedBits`: the bit-level admissibility relation of Paper 32;
  `bAllowedBits_iff` shows it agrees with Paper 28's `bAllowed`.
* `BipB q lam z`: the bipartite `b`-matching value with zero-target capacity
  `z`; `BMatching_eq_BipB` identifies it with Paper 28's `BMatching q m lam`
  for `z = m - 1 - |lam|`.
* `Wbound q lam m`: the value-level bound `m Δ - B(q,λ,m)(q+Δ)` in `ℤ`.
-/

open scoped BigOperators

namespace NumericalSemigroup
namespace Paper32

open Paper28

/-- Bit-level admissibility from Paper 32: a source pair `(a,b)` is admissible
to a target `c` if there are bits `δ_a, δ_b, δ_c` (forced to zero at `q-1`)
and `ε` satisfying the value equation and the two order constraints. -/
def bAllowedBits (q a b c δa δb δc : ℕ) : Prop :=
  δa ≤ 1 ∧ δb ≤ 1 ∧ δc ≤ 1 ∧
  (a = q - 1 → δa = 0) ∧ (b = q - 1 → δb = 0) ∧ (c = q - 1 → δc = 0) ∧
  (a = b → δa = δb) ∧
  ∃ ε : ℕ, ε ≤ 1 ∧
    (a : ℤ) + (b : ℤ) - (c : ℤ) - (q : ℤ) =
      (ε : ℤ) + (δc : ℤ) - (δa : ℤ) - (δb : ℤ) ∧
    (ε = 0 → 1 ≤ δa + δb → δc = 1) ∧
    (ε = 1 → ¬ (δa = 1 ∧ δb = 1) → δc = 0)

lemma bAllowed_of_bits {q a b c δa δb δc : ℕ}
    (ha : a ≤ q - 1) (hb : b ≤ q - 1)
    (h : bAllowedBits q a b c δa δb δc) :
    Paper28.bAllowed q (a, b) c := by
  obtain ⟨hδa, hδb, hδc, hfa, hfb, hfc, hself, ε, hε, heq, ho1, ho2⟩ := h
  unfold Paper28.bAllowed
  interval_cases δa <;> interval_cases δb <;> interval_cases δc <;>
    interval_cases ε <;> omega

lemma bits_of_bAllowed {q a b c : ℕ} (hq : 2 ≤ q)
    (ha : a ≤ q - 1) (hb : b ≤ q - 1)
    (h : Paper28.bAllowed q (a, b) c) :
    ∃ δa δb δc, bAllowedBits q a b c δa δb δc := by
  unfold Paper28.bAllowed at h
  rcases h with h | h | ⟨h, ha2, hb2⟩
  · by_cases hc : c = q - 1
    · refine ⟨0, 0, 0, ?_⟩
      refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, 1, by norm_num, ?_, ?_, ?_⟩
      · intro _; rfl
      · intro _; rfl
      · intro hc'; rfl
      · intro _; rfl
      · omega
      · intro h0; exact absurd h0 (by norm_num)
      · intro _ _; rfl
    · refine ⟨0, 0, 1, ?_⟩
      refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, 0, by norm_num, ?_, ?_, ?_⟩
      · intro _; rfl
      · intro _; rfl
      · intro hc'; exact absurd hc' hc
      · intro _; rfl
      · omega
      · intro _ _; rfl
      · intro h1; exact absurd h1 (by norm_num)
  · refine ⟨0, 0, 0, ?_⟩
    refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, 0, by norm_num, ?_, ?_, ?_⟩
    · intro _; rfl
    · intro _; rfl
    · intro _; rfl
    · intro _; rfl
    · omega
    · intro _ h1; exact absurd h1 (by norm_num)
    · intro h1; exact absurd h1 (by norm_num)
  · refine ⟨1, 1, 0, ?_⟩
    refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, 1, by norm_num, ?_, ?_, ?_⟩
    · intro h; omega
    · intro h; omega
    · intro _; rfl
    · intro _; rfl
    · omega
    · intro h0; exact absurd h0 (by norm_num)
    · intro _ hnot; exact absurd ⟨rfl, rfl⟩ hnot

/-- The bit-level admissibility relation agrees with Paper 28's `bAllowed`. -/
theorem bAllowedBits_iff (q a b c : ℕ) (hq : 2 ≤ q)
    (ha : a ≤ q - 1) (hb : b ≤ q - 1) :
    (∃ δa δb δc, bAllowedBits q a b c δa δb δc) ↔
      Paper28.bAllowed q (a, b) c := by
  constructor
  · rintro ⟨δa, δb, δc, h⟩
    exact bAllowed_of_bits ha hb h
  · intro h
    exact bits_of_bAllowed hq ha hb h

/-! ## The bipartite `b`-matching instance attached to a list `λ` -/

/-- Source nodes: unordered source pairs of `λ`. -/
abbrev Src (lam : List ℕ) := {p : ℕ × ℕ // p ∈ Paper28.sourcePairs lam}

/-- Target nodes: positive parts of `λ` together with the zero target. -/
abbrev Tgt (lam : List ℕ) := {c : ℕ // c ∈ Paper28.targetSet lam}

/-- Source capacities. -/
def srcCap (lam : List ℕ) : Src lam → ℕ := fun p => Paper28.sourceCap lam p.1

/-- Target capacities with zero-target capacity `z`. -/
def tgtCapZ (lam : List ℕ) (z : ℕ) : Tgt lam → ℕ :=
  fun c => if c.1 = 0 then z else Paper28.lamCount lam c.1

/-- Admissibility relation. -/
def bRel (q : ℕ) (lam : List ℕ) : Src lam → Tgt lam → Prop :=
  fun p c => Paper28.bAllowed q p.1 c.1

/-- The bipartite `b`-matching value `B(q,λ,m)` expressed through the
zero-target capacity `z = m - 1 - |λ|`. -/
noncomputable def BipB (q : ℕ) (lam : List ℕ) (z : ℕ) : ℕ :=
  bipMaxFlow (srcCap lam) (tgtCapZ lam z) (bRel q lam)

/-- The value `B(q,λ,m)` of Paper 32. -/
noncomputable def Bval (q m : ℕ) (lam : List ℕ) : ℕ :=
  BipB q lam (m - 1 - lam.length)

/-- The value-level bound `W_bound(q,λ,m) = m Δ - B(q,λ,m)(q+Δ)` in `ℤ`. -/
noncomputable def Wbound (q m : ℕ) (lam : List ℕ) : ℤ :=
  (m : ℤ) * (lam.sum : ℤ) - (Bval q m lam : ℤ) * ((q : ℤ) + (lam.sum : ℤ))

lemma sum_subtype_eq_finset {α : Type*} [DecidableEq α] (s : Finset α) (g : α → ℕ) :
    (∑ x ∈ s, g x) = ∑ x : {x // x ∈ s}, g x.1 := by
  classical
  symm
  refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
  · intro x _; exact x.2
  · intro x _ y _ h; exact Subtype.ext h
  · intro a ha; exact ⟨⟨a, ha⟩, Finset.mem_univ _, rfl⟩
  · intro x _; rfl

lemma targetCap_eq_tgtCapZ (m : ℕ) (lam : List ℕ) (c : Tgt lam) :
    Paper28.targetCap m lam c.1 = tgtCapZ lam (m - 1 - lam.length) c := by
  unfold Paper28.targetCap tgtCapZ
  by_cases h : c.1 = 0 <;> simp [h]

/-- Paper 28's `BMatching q m lam` equals our flow value `BipB`. -/
theorem BMatching_eq_BipB (q m : ℕ) (lam : List ℕ) :
    Paper28.BMatching q m lam = BipB q lam (m - 1 - lam.length) := by
  classical
  let capP : Src lam → ℕ := srcCap lam
  let capC : Tgt lam → ℕ := tgtCapZ lam (m - 1 - lam.length)
  let R : Src lam → Tgt lam → Prop := bRel q lam
  unfold BipB
  apply le_antisymm
  · change Paper28.BMatching q m lam ≤ bipMaxFlow capP capC R
    rcases Paper28.BMatching_spec q m lam with ⟨F, hF, hval⟩
    have hflow : IsBipFlow capP capC R (fun p c => F p.1 c.1) := by
      refine ⟨?_, ?_, ?_⟩
      · intro p c hnot
        exact hF.1 p.1 c.1 (Or.inr (Or.inr hnot))
      · intro p
        have hsum := hF.2.1 p.1 p.2
        have hrewrite :
            (∑ c : Tgt lam, F p.1 c.1) = ∑ c ∈ Paper28.targetSet lam, F p.1 c :=
          (sum_subtype_eq_finset (Paper28.targetSet lam) (fun c => F p.1 c)).symm
        rw [hrewrite]
        exact hsum
      · intro c
        have hsum := hF.2.2 c.1 c.2
        have hrewrite :
            (∑ p : Src lam, F p.1 c.1) = ∑ p ∈ Paper28.sourcePairs lam, F p c.1 :=
          (sum_subtype_eq_finset (Paper28.sourcePairs lam) (fun p => F p c.1)).symm
        rw [hrewrite]
        have hcap : capC c = Paper28.targetCap m lam c.1 :=
          (targetCap_eq_tgtCapZ m lam c).symm
        rw [hcap]
        exact hsum
    have hle := bipFlowValue_le_max capP capC R hflow
    have hv : bipFlowValue (P := Src lam) (C := Tgt lam) (fun p c => F p.1 c.1) =
        Paper28.bFlowValue lam F := by
      unfold bipFlowValue Paper28.bFlowValue
      rw [show (∑ p : Src lam, ∑ c : Tgt lam, F p.1 c.1) =
          ∑ p : Src lam, ∑ c ∈ Paper28.targetSet lam, F p.1 c from by
        apply Finset.sum_congr rfl
        intro p _
        exact (sum_subtype_eq_finset (Paper28.targetSet lam) (fun c => F p.1 c)).symm]
      rw [← sum_subtype_eq_finset (Paper28.sourcePairs lam)
        (fun p => ∑ c ∈ Paper28.targetSet lam, F p c)]
    have : Paper28.bFlowValue lam F = Paper28.BMatching q m lam := hval
    rw [hv, this] at hle
    exact hle
  · change bipMaxFlow capP capC R ≤ Paper28.BMatching q m lam
    apply bipMaxFlow_le_of_bound capP capC R
    intro f hf
    let F : (ℕ × ℕ) → ℕ → ℕ := fun p c =>
      if hp : p ∈ Paper28.sourcePairs lam then
        if hc : c ∈ Paper28.targetSet lam then f ⟨p, hp⟩ ⟨c, hc⟩ else 0
      else 0
    have hF : Paper28.IsBFlow q m lam F := by
      refine ⟨?_, ?_, ?_⟩
      · intro p c h
        by_cases hp : p ∈ Paper28.sourcePairs lam
        · by_cases hc : c ∈ Paper28.targetSet lam
          · rcases h with h | h | h
            · exact absurd hp h
            · exact absurd hc h
            · have := hf.1 ⟨p, hp⟩ ⟨c, hc⟩ h
              simpa [F, hp, hc] using this
          · simp [F, hp, hc]
        · simp [F, hp]
      · intro p hp
        have hsum := hf.2.1 (⟨p, hp⟩ : Src lam)
        have hrewrite : (∑ c ∈ Paper28.targetSet lam, F p c) =
            ∑ c : Tgt lam, f (⟨p, hp⟩ : Src lam) c := by
          rw [sum_subtype_eq_finset (Paper28.targetSet lam) (fun c => F p c)]
          apply Finset.sum_congr rfl
          intro c _
          simp [F, hp, c.2]
        rw [hrewrite]
        exact hsum
      · intro c hc
        have hsum := hf.2.2 (⟨c, hc⟩ : Tgt lam)
        have hrewrite : (∑ p ∈ Paper28.sourcePairs lam, F p c) =
            ∑ p : Src lam, f p (⟨c, hc⟩ : Tgt lam) := by
          rw [sum_subtype_eq_finset (Paper28.sourcePairs lam) (fun p => F p c)]
          apply Finset.sum_congr rfl
          intro p _
          simp [F, p.2, hc]
        rw [hrewrite]
        have hcap : capC ⟨c, hc⟩ = Paper28.targetCap m lam c :=
          (targetCap_eq_tgtCapZ m lam ⟨c, hc⟩).symm
        exact hcap ▸ hsum
    have hval : Paper28.bFlowValue lam F = bipFlowValue f := by
      unfold Paper28.bFlowValue bipFlowValue
      rw [sum_subtype_eq_finset (Paper28.sourcePairs lam)
        (fun p => ∑ c ∈ Paper28.targetSet lam, F p c)]
      apply Finset.sum_congr rfl
      intro p _
      rw [sum_subtype_eq_finset (Paper28.targetSet lam) (fun c => F p.1 c)]
      apply Finset.sum_congr rfl
      intro c _
      simp [F, p.2, c.2]
    have hbound := Paper28.flowValue_le_BMatching hF
    rw [hval] at hbound
    exact hbound

lemma count_cons_eq' (x : ℕ) (t : List ℕ) (a : ℕ) :
    (x :: t).count a = t.count a + (if x = a then 1 else 0) := by
  by_cases h : x = a
  · subst h; simp
  · simp [h]

lemma sum_count_toFinset' (l : List ℕ) :
    ∑ a ∈ l.toFinset, l.count a = l.length := by
  classical
  induction l with
  | nil => simp
  | cons x t ih =>
      by_cases hx : x ∈ t
      · have hset : (x :: t).toFinset = t.toFinset := by
          rw [List.toFinset_cons, Finset.insert_eq_of_mem (List.mem_toFinset.mpr hx)]
        have hcount : ∀ a, (x :: t).count a = t.count a + (if a = x then 1 else 0) := by
          intro a
          rw [count_cons_eq']
          by_cases ha : a = x
          · subst ha; simp
          · have hxa : x ≠ a := Ne.symm ha
            simp [hxa, ha]
        calc ∑ a ∈ (x :: t).toFinset, (x :: t).count a
            = ∑ a ∈ t.toFinset, (t.count a + (if a = x then 1 else 0)) := by
              rw [hset]
              exact Finset.sum_congr rfl (fun a _ => hcount a)
          _ = (∑ a ∈ t.toFinset, t.count a) +
                ∑ a ∈ t.toFinset, (if a = x then (1:ℕ) else 0) :=
              Finset.sum_add_distrib
          _ = t.length + 1 := by
              rw [ih]
              have hmem : x ∈ t.toFinset := List.mem_toFinset.mpr hx
              rw [Finset.sum_eq_single x]
              · simp
              · intro b _ hb; simp [hb]
              · intro hnot; exact absurd hmem hnot
          _ = (x :: t).length := by simp
      · have hset : (x :: t).toFinset = insert x t.toFinset := List.toFinset_cons
        have hxn : x ∉ t.toFinset := by
          simpa [List.mem_toFinset] using hx
        have hcount_x : (x :: t).count x = 1 := by
          have hc0 : t.count x = 0 := by
            rw [List.count_eq_zero]
            simpa using hx
          rw [count_cons_eq']
          simp [hc0]
        have hrest : ∀ a ∈ t.toFinset, (x :: t).count a = t.count a := by
          intro a ha
          have hax : a ≠ x := by
            intro h; subst h; exact hxn ha
          have hxa : x ≠ a := Ne.symm hax
          rw [count_cons_eq']
          simp [hxa]
        calc ∑ a ∈ (x :: t).toFinset, (x :: t).count a
            = (x :: t).count x + ∑ a ∈ t.toFinset, (x :: t).count a := by
              rw [hset, Finset.sum_insert hxn]
          _ = 1 + ∑ a ∈ t.toFinset, t.count a := by
              rw [hcount_x]
              congr 1
              exact Finset.sum_congr rfl hrest
          _ = 1 + t.length := by rw [ih]
          _ = (x :: t).length := by simp [Nat.add_comm]

lemma two_mul_div_two_mul_succ (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) := by
  have h : 2 ∣ n * (n + 1) := by
    rw [← even_iff_two_dvd]
    exact Nat.even_mul_succ_self n
  exact Nat.mul_div_cancel' h

lemma two_mul_sumSourceCaps' (lam : List ℕ) :
    2 * Paper28.sumSourceCaps lam = lam.length * (lam.length + 1) := by
  classical
  let V : Finset ℕ := lam.toFinset
  let m : ℕ → ℕ := fun a => lam.count a
  have hVsum : ∑ a ∈ V, m a = lam.length := sum_count_toFinset' lam
  have hpair : Paper28.sourcePairs lam =
      V.diag ∪ V.offDiag.filter (fun p : ℕ × ℕ => p.1 < p.2) := by
    ext p
    simp only [Paper28.sourcePairs, Finset.mem_filter, Finset.mem_product, V,
      Finset.mem_union, Finset.mem_diag, Finset.mem_offDiag]
    constructor
    · rintro ⟨⟨h1, h2⟩, hle⟩
      rcases Nat.lt_or_eq_of_le hle with hlt | heq
      · right
        exact ⟨⟨h1, h2, ne_of_lt hlt⟩, hlt⟩
      · left
        exact ⟨h1, heq⟩
    · rintro (⟨h1, heq⟩ | ⟨⟨h1, h2, hne⟩, hlt⟩)
      · exact ⟨⟨h1, by rw [← heq]; exact h1⟩, le_of_eq heq⟩
      · exact ⟨⟨h1, h2⟩, le_of_lt hlt⟩
  have hdisj : Disjoint V.diag (V.offDiag.filter (fun p : ℕ × ℕ => p.1 < p.2)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_diag] at hp1
    rw [Finset.mem_filter, Finset.mem_offDiag] at hp2
    exact hp2.1.2.2 hp1.2
  have hdiag : ∑ p ∈ V.diag, Paper28.sourceCap lam p =
      ∑ a ∈ V, m a * (m a + 1) / 2 := by
    have hdiag_eq : V.diag = V.image (fun a : ℕ => (a, a)) := by
      ext p
      simp only [Finset.mem_diag, Finset.mem_image]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨p.1, h1, Prod.ext rfl h2⟩
      · rintro ⟨a, ha, hpa⟩
        rw [← hpa]
        exact ⟨ha, rfl⟩
    rw [hdiag_eq, Finset.sum_image (f := fun p : ℕ × ℕ => Paper28.sourceCap lam p)
      (g := fun a : ℕ => (a, a)) (fun a _ b _ hab => by injection hab)]
    apply Finset.sum_congr rfl
    intro a _
    simp [Paper28.sourceCap, Paper28.lamCount, m]
  let T : Finset (ℕ × ℕ) := V.offDiag.filter (fun p => p.1 < p.2)
  let T' : Finset (ℕ × ℕ) := V.offDiag.filter (fun p => p.2 < p.1)
  have hoff : ∑ p ∈ T, Paper28.sourceCap lam p = ∑ p ∈ T, m p.1 * m p.2 := by
    apply Finset.sum_congr rfl
    intro p hp
    have hne : p.1 ≠ p.2 := by
      have h1 := (Finset.mem_filter.mp hp).1
      exact (Finset.mem_offDiag.mp h1).2.2
    simp [Paper28.sourceCap, Paper28.lamCount, m, hne]
  have hTsplit : V.offDiag = T ∪ T' := by
    ext p
    simp only [T, T', Finset.mem_filter, Finset.mem_union, Finset.mem_offDiag]
    constructor
    · rintro ⟨h1, h2, hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · left; exact ⟨⟨h1, h2, hne⟩, hlt⟩
      · right; exact ⟨⟨h1, h2, hne⟩, hgt⟩
    · rintro (⟨⟨h1, h2, hne⟩, _⟩ | ⟨⟨h1, h2, hne⟩, _⟩) <;> exact ⟨h1, h2, hne⟩
  have hTdisj : Disjoint T T' := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_filter.mp hp1).2
    have h2 := (Finset.mem_filter.mp hp2).2
    omega
  have hswap : ∑ p ∈ T, m p.1 * m p.2 = ∑ p ∈ T', m p.1 * m p.2 := by
    apply Finset.sum_nbij (fun p : ℕ × ℕ => (p.2, p.1))
    · intro p hp
      have hp' : p ∈ V.offDiag.filter (fun p : ℕ × ℕ => p.1 < p.2) := hp
      rw [Finset.mem_filter] at hp'
      obtain ⟨hpd, hlt⟩ := hp'
      obtain ⟨h1, h2, hne⟩ := Finset.mem_offDiag.mp hpd
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_offDiag.mpr ⟨h2, h1, Ne.symm hne⟩, hlt⟩
    · intro p _ q _ hpq
      injection hpq with h1 h2
      exact Prod.ext h2 h1
    · intro q hq
      have hq' : q ∈ V.offDiag.filter (fun p : ℕ × ℕ => p.2 < p.1) := hq
      rw [Finset.mem_filter] at hq'
      obtain ⟨hqd, hlt⟩ := hq'
      obtain ⟨h1, h2, hne⟩ := Finset.mem_offDiag.mp hqd
      refine ⟨(q.2, q.1), ?_, ?_⟩
      · change (q.2, q.1) ∈ V.offDiag.filter (fun p : ℕ × ℕ => p.1 < p.2)
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_offDiag.mpr ⟨h2, h1, Ne.symm hne⟩, hlt⟩
      · exact Prod.ext rfl rfl
    · intro p _
      ring
  have hsum_off : ∑ p ∈ V.offDiag, m p.1 * m p.2 = 2 * ∑ p ∈ T, m p.1 * m p.2 := by
    rw [hTsplit, Finset.sum_union hTdisj, hswap]
    ring
  have hdiag_sq : ∑ p ∈ V.diag, m p.1 * m p.2 = ∑ a ∈ V, m a * m a := by
    have hdiag_eq : V.diag = V.image (fun a : ℕ => (a, a)) := by
      ext p
      simp only [Finset.mem_diag, Finset.mem_image]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨p.1, h1, Prod.ext rfl h2⟩
      · rintro ⟨a, ha, hpa⟩
        rw [← hpa]
        exact ⟨ha, rfl⟩
    rw [hdiag_eq, Finset.sum_image (f := fun p : ℕ × ℕ => m p.1 * m p.2)
      (g := fun a : ℕ => (a, a)) (fun a _ b _ hab => by injection hab)]
  have hprod_split : ∑ p ∈ V ×ˢ V, m p.1 * m p.2 =
      (∑ a ∈ V, m a * m a) + ∑ p ∈ V.offDiag, m p.1 * m p.2 := by
    rw [← Finset.diag_union_offDiag V, Finset.sum_union (Finset.disjoint_diag_offDiag V)]
    rw [hdiag_sq]
  have hprod : ∑ p ∈ V ×ˢ V, m p.1 * m p.2 =
      (∑ a ∈ V, m a) * (∑ b ∈ V, m b) := by
    rw [Finset.sum_product, Finset.sum_mul_sum]
  have hS : Paper28.sumSourceCaps lam =
      (∑ a ∈ V, m a * (m a + 1) / 2) + ∑ p ∈ T, m p.1 * m p.2 := by
    unfold Paper28.sumSourceCaps
    rw [hpair, Finset.sum_union hdisj, hdiag, hoff]
  calc 2 * Paper28.sumSourceCaps lam
      = 2 * ((∑ a ∈ V, m a * (m a + 1) / 2) + ∑ p ∈ T, m p.1 * m p.2) := by rw [hS]
    _ = 2 * (∑ a ∈ V, m a * (m a + 1) / 2) + 2 * ∑ p ∈ T, m p.1 * m p.2 := by ring
    _ = (∑ a ∈ V, 2 * (m a * (m a + 1) / 2)) + 2 * ∑ p ∈ T, m p.1 * m p.2 := by
        rw [Finset.mul_sum]
    _ = (∑ a ∈ V, m a * (m a + 1)) + ∑ p ∈ V.offDiag, m p.1 * m p.2 := by
        rw [hsum_off]
        congr 1
        apply Finset.sum_congr rfl
        intro a _
        exact two_mul_div_two_mul_succ (m a)
    _ = (∑ a ∈ V, m a * m a) + (∑ a ∈ V, m a) +
          ∑ p ∈ V.offDiag, m p.1 * m p.2 := by
        have : ∑ a ∈ V, m a * (m a + 1) = ∑ a ∈ V, (m a * m a + m a) := by
          apply Finset.sum_congr rfl
          intro a _; ring
        rw [this, Finset.sum_add_distrib]
    _ = (∑ p ∈ V ×ˢ V, m p.1 * m p.2) + ∑ a ∈ V, m a := by
        rw [hprod_split]
        ring
    _ = (∑ a ∈ V, m a) * (∑ b ∈ V, m b) + ∑ a ∈ V, m a := by rw [hprod]
    _ = lam.length * (lam.length + 1) := by
        rw [hVsum]
        ring


/-- Total source capacity of the `λ`-instance equals the sum of source caps. -/
lemma totalCapP_srcCap_eq_sumSourceCaps (lam : List ℕ) :
    totalCapP (srcCap lam) = Paper28.sumSourceCaps lam := by
  classical
  unfold totalCapP srcCap Paper28.sumSourceCaps
  rw [sum_subtype_eq_finset (Paper28.sourcePairs lam) (fun p => Paper28.sourceCap lam p)]

/-- The combinatorial total source capacity bound
`∑ sourceCap ≤ |λ|(|λ|+1)/2`. -/
lemma totalCapP_srcCap_le (lam : List ℕ) :
    totalCapP (srcCap lam) ≤ lam.length * (lam.length + 1) / 2 := by
  rw [totalCapP_srcCap_eq_sumSourceCaps]
  have h2 := two_mul_sumSourceCaps' lam
  have hdiv : lam.length * (lam.length + 1) =
      2 * (lam.length * (lam.length + 1) / 2) := by
    rw [two_mul_div_two_mul_succ]
  rw [hdiv] at h2
  omega

/-- The combinatorial total source capacity bound as a structure. -/
structure TotalSourceBound (lam : List ℕ) : Prop where
  le : totalCapP (srcCap lam) ≤ lam.length * (lam.length + 1) / 2

theorem totalSourceBound_proved (lam : List ℕ) : TotalSourceBound lam :=
  ⟨totalCapP_srcCap_le lam⟩

end Paper32
end NumericalSemigroup
