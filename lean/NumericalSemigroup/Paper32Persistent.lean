import NumericalSemigroup.Paper32Critical

/-!
# Paper 32, Theorem `thm:persistent-core`

The `q`-independent reduced matching instance attached to the large part
`q - A` and the small multiset `μ` is defined explicitly.  The equivalence of
the full and reduced flow values is recorded as the explicit hypothesis
`PersistentTrafficEquiv` (it is the combinatorial content of the three
range conditions on `q`).  The final value formula follows from
`thm_critical_m`.
-/

open scoped BigOperators

namespace NumericalSemigroup
namespace Paper32

open Paper28

/-- Source nodes of the reduced `q`-independent traffic: the distinct small
parts of `μ`. -/
abbrev PersistSrc (mu : List ℕ) := {x : ℕ // x ∈ mu.toFinset}

/-- Target nodes of the reduced traffic: `0` and the distinct parts of `μ`. -/
abbrev PersistTgt (mu : List ℕ) := {c : ℕ // c ∈ insert 0 mu.toFinset}

/-- Reduced admissibility of the pair `(q-A, x)` to `c`: it depends only on
`A, x, c`.  The upper neighbour `x-A+1` is excluded when `A = 1` and `c = x`
because `q-A = q-1` then fails the endpoint condition `≤ q-2`. -/
def persistAllowed (A x c : ℕ) : Prop :=
  (c : ℤ) = (x : ℤ) - (A : ℤ) - 1 ∨
  (c : ℤ) = (x : ℤ) - (A : ℤ) ∨
  ((c : ℤ) = (x : ℤ) - (A : ℤ) + 1 ∧ (2 ≤ A ∨ c ≠ x))

def persistSrcCap (mu : List ℕ) : PersistSrc mu → ℕ :=
  fun x => Paper28.lamCount mu x.1

def persistTgtCap (mu : List ℕ) (z : ℕ) : PersistTgt mu → ℕ :=
  fun c => if c.1 = 0 then z else Paper28.lamCount mu c.1

def persistRel (A : ℕ) (mu : List ℕ) : PersistSrc mu → PersistTgt mu → Prop :=
  fun x c => persistAllowed A x.1 c.1

/-- The `q`-independent matching value with zero-target capacity `z`. -/
noncomputable def persistB (A : ℕ) (mu : List ℕ) (z : ℕ) : ℕ :=
  bipMaxFlow (persistSrcCap mu) (persistTgtCap mu z) (persistRel A mu)

/-- Total source capacity of the reduced traffic is `|μ|`. -/
lemma persistTotalP_eq (mu : List ℕ) :
    totalCapP (persistSrcCap mu) = mu.length := by
  classical
  unfold totalCapP persistSrcCap
  have h1 : (∑ x : PersistSrc mu, Paper28.lamCount mu x.1) =
      ∑ x ∈ mu.toFinset, Paper28.lamCount mu x :=
    (sum_subtype_eq_finset mu.toFinset (fun x => Paper28.lamCount mu x)).symm
  rw [h1]
  exact sum_count_toFinset' mu

/-- For zero-target capacity at least the total supply, the reduced value is
constant. -/
lemma persistB_stabilize (A : ℕ) (mu : List ℕ) (z : ℕ) (hz : mu.length ≤ z) :
    persistB A mu z = persistB A mu mu.length := by
  classical
  unfold persistB
  apply le_antisymm
  · apply bipMaxFlow_le_of_bound (persistSrcCap mu) (persistTgtCap mu z) (persistRel A mu)
    intro f hf
    have hf' : IsBipFlow (persistSrcCap mu) (persistTgtCap mu mu.length) (persistRel A mu) f := by
      refine ⟨hf.1, hf.2.1, ?_⟩
      intro c
      by_cases hc : c.1 = 0
      · have hcap : persistTgtCap mu mu.length c = mu.length := by simp [persistTgtCap, hc]
        rw [hcap]
        have hcol := zero_col_le_total (persistSrcCap mu) (persistTgtCap mu z) (persistRel A mu) hf c
        rw [persistTotalP_eq mu] at hcol
        exact hcol
      · have heq : persistTgtCap mu mu.length c = persistTgtCap mu z c := by
          unfold persistTgtCap; simp [hc]
        rw [heq]
        exact hf.2.2 c
    exact bipFlowValue_le_max (persistSrcCap mu) (persistTgtCap mu mu.length) (persistRel A mu) hf'
  · apply bipMaxFlow_le_of_bound (persistSrcCap mu) (persistTgtCap mu mu.length) (persistRel A mu)
    intro f hf
    have hf' : IsBipFlow (persistSrcCap mu) (persistTgtCap mu z) (persistRel A mu) f := by
      refine ⟨hf.1, hf.2.1, ?_⟩
      intro c
      by_cases hc : c.1 = 0
      · have hcap : persistTgtCap mu z c = z := by simp [persistTgtCap, hc]
        have hcap2 : persistTgtCap mu mu.length c = mu.length := by simp [persistTgtCap, hc]
        have h1 := hf.2.2 c
        rw [hcap2] at h1
        rw [hcap]
        exact le_trans h1 hz
      · have heq : persistTgtCap mu z c = persistTgtCap mu mu.length c := by
          unfold persistTgtCap; simp [hc]
        rw [heq]
        exact hf.2.2 c
    exact bipFlowValue_le_max (persistSrcCap mu) (persistTgtCap mu z) (persistRel A mu) hf'

/-- The combinatorial equivalence between the full instance `(q, λ_q)` and
the reduced `q`-independent traffic. -/
structure PersistentTrafficEquiv (A : ℕ) (mu : List ℕ) (q : ℕ) : Prop where
  flow_eq : ∀ z : ℕ,
    bipMaxFlow (srcCap ((q - A) :: mu)) (tgtCapZ ((q - A) :: mu) z)
        (bRel q ((q - A) :: mu)) = persistB A mu z

theorem persistTrafficEquiv_proved (A : ℕ) (hA : 1 ≤ A) (mu : List ℕ)
    (hmu_pos : ∀ x ∈ mu, 1 ≤ x) (b : ℕ) (hb_mem : b ∈ mu)
    (hb_max : ∀ x ∈ mu, x ≤ b)
    (q : ℕ) (hq1 : b < q - A) (hq2 : 2 * b ≤ q - 2) (hq3 : b + 2 * A + 2 ≤ q) :
    PersistentTrafficEquiv A mu q := by
  classical
  have hb_pos : 1 ≤ b := hmu_pos b hb_mem
  have hAq : A ≤ q := by omega
  have hcast : ((q - A : ℕ) : ℤ) = (q : ℤ) - (A : ℤ) := Nat.cast_sub hAq
  have small_le_qA : ∀ x ∈ mu, x ≤ q - A := by
    intro x hx
    have := hb_max x hx
    omega
  have small_lt_qA : ∀ x ∈ mu, x < q - A := by
    intro x hx
    have := hb_max x hx
    omega
  have small_le_qm2 : ∀ x ∈ mu, x ≤ q - 2 := by
    intro x hx
    have h1 := hb_max x hx
    omega
  have qA_not_mem_mu_toFinset : q - A ∉ mu.toFinset := by
    intro h
    have := hb_max (q - A) (List.mem_toFinset.mp h)
    omega
  have qA_pos : 0 < q - A := by
    have := hq1
    omega
  have count_small : ∀ x ∈ mu.toFinset,
      Paper28.lamCount ((q - A) :: mu) x = Paper28.lamCount mu x := by
    intro x hx
    have hne : q - A ≠ x := by
      have := hb_max x (List.mem_toFinset.mp hx)
      omega
    unfold Paper28.lamCount
    rw [count_cons_eq']
    simp [hne]
  have count_qA : Paper28.lamCount ((q - A) :: mu) (q - A) = 1 := by
    unfold Paper28.lamCount
    rw [count_cons_eq']
    have hzero : mu.count (q - A) = 0 := by
      rw [List.count_eq_zero]
      intro hm
      exact qA_not_mem_mu_toFinset (List.mem_toFinset.mpr hm)
    simp [hzero]
  let liftTgt : PersistTgt mu → Tgt ((q - A) :: mu) := fun d =>
    ⟨d.1, by
      have hd : d.1 ∈ insert 0 mu.toFinset := d.2
      simp only [Paper28.targetSet, List.toFinset_cons, Finset.mem_insert] at hd ⊢
      tauto⟩
  let liftSrc : PersistSrc mu → Src ((q - A) :: mu) := fun x =>
    ⟨(x.1, q - A), by
      have hxmem : x.1 ∈ mu := List.mem_toFinset.mp x.2
      have hxle : x.1 ≤ q - A := small_le_qA x.1 hxmem
      simp only [Paper28.sourcePairs, Finset.mem_filter, Finset.mem_product, List.toFinset_cons]
      refine ⟨⟨Finset.mem_insert.mpr (Or.inr x.2), Finset.mem_insert.mpr (Or.inl rfl)⟩, hxle⟩⟩
  let cBig : Tgt ((q - A) :: mu) := ⟨q - A, by simp [Paper28.targetSet]⟩
  have liftTgt_injective : Function.Injective liftTgt := by
    intro d1 d2 h
    apply Subtype.ext
    exact congrArg (fun t : Tgt ((q - A) :: mu) => t.val) h
  have liftTgt_ne_big : ∀ d : PersistTgt mu, liftTgt d ≠ cBig := by
    intro d h
    have hval : d.1 = q - A := congrArg Subtype.val h
    have hd := d.2
    simp only [Finset.mem_insert] at hd
    rcases hd with h0 | hm
    · omega
    · have := hb_max d.1 (List.mem_toFinset.mp hm)
      omega
  have liftTgt_surj : ∀ c : Tgt ((q - A) :: mu), c ≠ cBig →
      ∃ d : PersistTgt mu, liftTgt d = c := by
    intro c hcne
    have hc := c.2
    simp only [Paper28.targetSet, List.toFinset_cons, Finset.mem_insert] at hc
    have hcne' : c.1 ≠ q - A := by
      intro h; exact hcne (Subtype.ext h)
    rcases hc with h0 | hq | hm
    · refine ⟨⟨c.1, ?_⟩, Subtype.ext rfl⟩
      simp only [Finset.mem_insert]; left; exact h0
    · exact absurd hq hcne'
    · refine ⟨⟨c.1, ?_⟩, Subtype.ext rfl⟩
      simp only [Finset.mem_insert]; right; exact hm
  let cutPre : Finset (Tgt ((q - A) :: mu)) → Finset (PersistTgt mu) :=
    fun Y => Finset.univ.filter (fun d : PersistTgt mu => liftTgt d ∈ Y)
  have bAllowed_live_iff : ∀ (x : PersistSrc mu) (c : ℕ),
      Paper28.bAllowed q (x.1, q - A) c ↔ persistAllowed A x.1 c := by
    intro x c
    have hxmem : x.1 ∈ mu := List.mem_toFinset.mp x.2
    have hxle2 : x.1 ≤ q - 2 := small_le_qm2 x.1 hxmem
    unfold Paper28.bAllowed persistAllowed
    rw [hcast]
    constructor
    · rintro (h | h | ⟨h, hx', hq'⟩)
      · left; omega
      · right; left; omega
      · right; right
        refine ⟨by omega, ?_⟩
        by_cases hA2 : 2 ≤ A
        · exact Or.inl hA2
        · omega
    · rintro (h | h | ⟨h, hAor⟩)
      · left; omega
      · right; left; omega
      · right; right
        have hA2 : 2 ≤ A := by
          rcases hAor with h2 | hne
          · exact h2
          · by_contra hnot
            have hA1 : A = 1 := by omega
            subst hA1
            omega
        exact ⟨by omega, hxle2, by omega⟩
  have not_bAllowed_small : ∀ (p : ℕ × ℕ), p.1 ∈ mu.toFinset → p.2 ∈ mu.toFinset →
      ∀ c : ℕ, ¬ Paper28.bAllowed q p c := by
    intro p hp1 hp2 c h
    have h1 := hb_max p.1 (List.mem_toFinset.mp hp1)
    have h2 := hb_max p.2 (List.mem_toFinset.mp hp2)
    unfold Paper28.bAllowed at h
    rcases h with h | h | ⟨h, _, _⟩ <;> omega
  have not_bAllowed_large_large : ∀ c : ℕ, c ∈ Paper28.targetSet ((q - A) :: mu) →
      ¬ Paper28.bAllowed q (q - A, q - A) c := by
    intro c hc h
    have hc' : c = 0 ∨ c = q - A ∨ c ∈ mu.toFinset := by
      have hd := hc
      simp only [Paper28.targetSet, List.toFinset_cons, Finset.mem_insert] at hd
      tauto
    unfold Paper28.bAllowed at h
    rw [hcast] at h
    rcases h with h | h | ⟨h, hle1, hle2⟩ <;> rcases hc' with rfl | rfl | hcm <;> try omega
    all_goals
      have := hb_max c (List.mem_toFinset.mp hcm)
      omega
  have not_bAllowed_live_qA : ∀ x : PersistSrc mu,
      ¬ Paper28.bAllowed q (x.1, q - A) (q - A) := by
    intro x h
    have hxmem : x.1 ∈ mu := List.mem_toFinset.mp x.2
    have hxle : x.1 ≤ b := hb_max x.1 hxmem
    unfold Paper28.bAllowed at h
    rw [hcast] at h
    rcases h with h | h | ⟨h, _, _⟩ <;> omega
  have srcCap_live_eq : ∀ x : PersistSrc mu,
      Paper28.sourceCap ((q - A) :: mu) (x.1, q - A) = persistSrcCap mu x := by
    intro x
    have hxmem : x.1 ∈ mu := List.mem_toFinset.mp x.2
    have hxlt : x.1 < q - A := small_lt_qA x.1 hxmem
    have hne : (x.1, q - A).1 ≠ (x.1, q - A).2 := by
      show x.1 ≠ q - A
      omega
    unfold Paper28.sourceCap persistSrcCap
    rw [if_neg hne]
    rw [count_small x.1 x.2, count_qA, Nat.mul_one]
  have source_cond_live : ∀ (x : PersistSrc mu) (Y : Finset (Tgt ((q - A) :: mu))),
      (∃ c : Tgt ((q - A) :: mu), c ∉ Y ∧ Paper28.bAllowed q (x.1, q - A) c.1) ↔
      (∃ d : PersistTgt mu, d ∉ cutPre Y ∧ persistAllowed A x.1 d.1) := by
    intro x Y
    constructor
    · rintro ⟨c, hcY, hba⟩
      have hcne : c.1 ≠ q - A := by
        intro hqA
        have hb' : Paper28.bAllowed q (x.1, q - A) (q - A) := by
          rwa [hqA] at hba
        exact not_bAllowed_live_qA x hb'
      have hdmem : c.1 ∈ insert 0 mu.toFinset := by
        have hc2 := c.2
        simp only [Paper28.targetSet, List.toFinset_cons, Finset.mem_insert] at hc2 ⊢
        rcases hc2 with h0 | hq | hm
        · left; exact h0
        · exact absurd hq hcne
        · right; exact hm
      refine ⟨⟨c.1, hdmem⟩, ?_, (bAllowed_live_iff x c.1).mp hba⟩
      intro hmem
      dsimp only [cutPre] at hmem
      rw [Finset.mem_filter] at hmem
      have hcY' : liftTgt (⟨c.1, hdmem⟩ : PersistTgt mu) ∈ Y := hmem.2
      have heq : liftTgt (⟨c.1, hdmem⟩ : PersistTgt mu) = c := Subtype.ext rfl
      rw [heq] at hcY'
      exact hcY hcY'
    · rintro ⟨d, hdY, hpa⟩
      refine ⟨liftTgt d, ?_, ?_⟩
      · intro hmem
        have : d ∈ cutPre Y := by
          dsimp only [cutPre]
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, hmem⟩
        exact hdY this
      · have h := (bAllowed_live_iff x d.1).mpr hpa
        simpa [liftTgt] using h
  have flow_eq : ∀ z : ℕ,
      bipMaxFlow (srcCap ((q - A) :: mu)) (tgtCapZ ((q - A) :: mu) z)
          (bRel q ((q - A) :: mu)) = persistB A mu z := by
    intro z
    have target_cap_lift : ∀ d : PersistTgt mu,
        tgtCapZ ((q - A) :: mu) z (liftTgt d) = persistTgtCap mu z d := by
      intro d
      unfold tgtCapZ persistTgtCap
      by_cases h0 : d.1 = 0
      · have hlift0 : (liftTgt d).1 = 0 := h0
        simp [hlift0, h0]
      · have hmem : d.1 ∈ mu.toFinset := by
          have hd := d.2
          simp only [Finset.mem_insert] at hd
          rcases hd with h | h
          · exact absurd h h0
          · exact h
        have hliftne : (liftTgt d).1 ≠ 0 := by
          simpa [liftTgt] using h0
        simp [liftTgt, h0, count_small d.1 hmem]
    have tgtCapZ_big : tgtCapZ ((q - A) :: mu) z cBig = 1 := by
      unfold tgtCapZ
      have hne0 : cBig.1 ≠ 0 := by
        show q - A ≠ 0
        omega
      simp only [hne0, if_false]
      exact count_qA
    have source_sum_eq : ∀ Y : Finset (Tgt ((q - A) :: mu)),
        (∑ p : Src ((q - A) :: mu),
            if (∃ c : Tgt ((q - A) :: mu), c ∉ Y ∧ bRel q ((q - A) :: mu) p c) then
              srcCap ((q - A) :: mu) p else 0)
        = ∑ x : PersistSrc mu,
            if (∃ d : PersistTgt mu, d ∉ cutPre Y ∧ persistRel A mu x d) then
              persistSrcCap mu x else 0 := by
      intro Y
      let g : ℕ × ℕ → ℕ := fun p =>
        if (∃ c : Tgt ((q - A) :: mu), c ∉ Y ∧ Paper28.bAllowed q p c.1) then
          Paper28.sourceCap ((q - A) :: mu) p else 0
      have hL : (∑ p : Src ((q - A) :: mu),
            if (∃ c : Tgt ((q - A) :: mu), c ∉ Y ∧ bRel q ((q - A) :: mu) p c) then
              srcCap ((q - A) :: mu) p else 0)
          = ∑ p ∈ Paper28.sourcePairs ((q - A) :: mu), g p := by
        have := sum_subtype_eq_finset (Paper28.sourcePairs ((q - A) :: mu)) g
        simpa [g, srcCap, bRel] using this.symm
      have hlive_image : (Paper28.sourcePairs ((q - A) :: mu)).filter
            (fun p => p.1 ∈ mu.toFinset ∧ p.2 = q - A)
          = mu.toFinset.image (fun x : ℕ => (x, q - A)) := by
        ext p
        constructor
        · intro hp
          rw [Finset.mem_filter] at hp
          obtain ⟨_, h1mem, h2eq⟩ := hp
          exact Finset.mem_image.mpr ⟨p.1, h1mem, Prod.ext rfl h2eq.symm⟩
        · intro hp
          rw [Finset.mem_image] at hp
          obtain ⟨x, hx, rfl⟩ := hp
          rw [Finset.mem_filter]
          refine ⟨?_, hx, rfl⟩
          simp only [Paper28.sourcePairs, Finset.mem_filter, Finset.mem_product,
            List.toFinset_cons]
          exact ⟨⟨Finset.mem_insert.mpr (Or.inr hx),
            Finset.mem_insert.mpr (Or.inl rfl)⟩, small_le_qA x (List.mem_toFinset.mp hx)⟩
      have hdead : ∀ p ∈ Paper28.sourcePairs ((q - A) :: mu),
          p ∉ (Paper28.sourcePairs ((q - A) :: mu)).filter
              (fun p => p.1 ∈ mu.toFinset ∧ p.2 = q - A) → g p = 0 := by
        intro p hp hpnot
        dsimp only [g]
        rw [if_neg]
        intro hcon
        obtain ⟨c, hcnot, hba⟩ := hcon
        have hp' := hp
        simp only [Paper28.sourcePairs, Finset.mem_filter, Finset.mem_product,
          List.toFinset_cons, Finset.mem_insert] at hp'
        obtain ⟨⟨h1 | h1, h2 | h2⟩, hle⟩ := hp'
        · have hpeq : p = (q - A, q - A) := Prod.ext h1 h2
          exact not_bAllowed_large_large c.1 c.2 (by rwa [hpeq] at hba)
        · have := hb_max p.2 (List.mem_toFinset.mp h2)
          omega
        · apply hpnot
          rw [Finset.mem_filter]
          exact ⟨hp, h1, h2⟩
        · exact not_bAllowed_small p h1 h2 c.1 hba
      have hsum_live : (∑ p ∈ Paper28.sourcePairs ((q - A) :: mu), g p)
          = ∑ p ∈ mu.toFinset.image (fun x : ℕ => (x, q - A)), g p := by
        rw [← hlive_image]
        symm
        exact Finset.sum_subset (Finset.filter_subset _ _) hdead
      have hg_live : ∀ x : PersistSrc mu,
          g (x.1, q - A) =
            (if (∃ d : PersistTgt mu, d ∉ cutPre Y ∧ persistRel A mu x d) then
              persistSrcCap mu x else 0) := by
        intro x
        dsimp only [g]
        by_cases hred : ∃ d : PersistTgt mu, d ∉ cutPre Y ∧ persistRel A mu x d
        · have hfull : ∃ c : Tgt ((q - A) :: mu),
              c ∉ Y ∧ Paper28.bAllowed q (x.1, q - A) c.1 :=
            (source_cond_live x Y).mpr hred
          rw [if_pos hfull, if_pos hred]
          exact srcCap_live_eq x
        · have hfull : ¬ ∃ c : Tgt ((q - A) :: mu),
              c ∉ Y ∧ Paper28.bAllowed q (x.1, q - A) c.1 :=
            fun hc => hred ((source_cond_live x Y).mp hc)
          rw [if_neg hfull, if_neg hred]
      calc (∑ p : Src ((q - A) :: mu),
            if (∃ c : Tgt ((q - A) :: mu), c ∉ Y ∧ bRel q ((q - A) :: mu) p c) then
              srcCap ((q - A) :: mu) p else 0)
          = ∑ p ∈ Paper28.sourcePairs ((q - A) :: mu), g p := hL
        _ = ∑ p ∈ mu.toFinset.image (fun x : ℕ => (x, q - A)), g p := hsum_live
        _ = ∑ x ∈ mu.toFinset, g (x, q - A) := by
              rw [Finset.sum_image
                (f := g) (g := fun x : ℕ => (x, q - A))
                (fun a _ b _ h => by injection h)]
        _ = ∑ x : PersistSrc mu, g (x.1, q - A) := by
              rw [sum_subtype_eq_finset mu.toFinset (fun x : ℕ => g (x, q - A))]
        _ = ∑ x : PersistSrc mu,
              if (∃ d : PersistTgt mu, d ∉ cutPre Y ∧ persistRel A mu x d) then
                persistSrcCap mu x else 0 := by
              apply Finset.sum_congr rfl
              intro x _
              exact hg_live x
    have target_sum_eq : ∀ Y : Finset (Tgt ((q - A) :: mu)),
        (∑ c ∈ Y, tgtCapZ ((q - A) :: mu) z c)
        = (if cBig ∈ Y then 1 else 0) +
          ∑ d ∈ cutPre Y, persistTgtCap mu z d := by
      intro Y
      have hsplit : (∑ c ∈ Y, tgtCapZ ((q - A) :: mu) z c)
          = (∑ c ∈ Y.filter (fun c => c = cBig), tgtCapZ ((q - A) :: mu) z c)
            + ∑ c ∈ Y.filter (fun c => c ≠ cBig), tgtCapZ ((q - A) :: mu) z c := by
        exact (Finset.sum_filter_add_sum_filter_not Y (fun c => c = cBig)
          (fun c => tgtCapZ ((q - A) :: mu) z c)).symm
      have hbigpart : (∑ c ∈ Y.filter (fun c => c = cBig),
            tgtCapZ ((q - A) :: mu) z c) = (if cBig ∈ Y then 1 else 0) := by
        by_cases hmem : cBig ∈ Y
        · rw [if_pos hmem]
          have hf : Y.filter (fun c => c = cBig) = {cBig} := by
            ext c
            simp only [Finset.mem_filter, Finset.mem_singleton]
            constructor
            · intro h; exact h.2
            · intro h; subst h; exact ⟨hmem, rfl⟩
          rw [hf, Finset.sum_singleton, tgtCapZ_big]
        · rw [if_neg hmem]
          have hf : Y.filter (fun c => c = cBig) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro c hc hce
            exact hmem (hce ▸ hc)
          rw [hf]; simp
      have hrest : (∑ c ∈ Y.filter (fun c => c ≠ cBig),
            tgtCapZ ((q - A) :: mu) z c)
          = ∑ d ∈ cutPre Y, persistTgtCap mu z d := by
        symm
        apply Finset.sum_nbij (fun d : PersistTgt mu => liftTgt d)
        · intro d hd
          have hd' : d ∈ cutPre Y := by simpa using hd
          dsimp only [cutPre] at hd'
          rw [Finset.mem_filter] at hd'
          rw [Finset.mem_filter]
          exact ⟨hd'.2, liftTgt_ne_big d⟩
        · intro d1 _ d2 _ h
          exact liftTgt_injective h
        · intro c hc
          have hc' : c ∈ Y.filter (fun c => c ≠ cBig) := by simpa using hc
          rw [Finset.mem_filter] at hc'
          obtain ⟨hcY, hcne⟩ := hc'
          obtain ⟨d, hd⟩ := liftTgt_surj c hcne
          refine ⟨d, ?_, hd⟩
          have hdm : d ∈ cutPre Y := by
            dsimp only [cutPre]
            rw [Finset.mem_filter]
            exact ⟨Finset.mem_univ _, by rw [hd]; exact hcY⟩
          simpa using hdm
        · intro d _
          exact (target_cap_lift d).symm
      rw [hsplit, hbigpart, hrest]
    have cut_eq : ∀ Y : Finset (Tgt ((q - A) :: mu)),
        bipCutVal (srcCap ((q - A) :: mu)) (tgtCapZ ((q - A) :: mu) z)
            (bRel q ((q - A) :: mu)) Y
          = bipCutVal (persistSrcCap mu) (persistTgtCap mu z) (persistRel A mu) (cutPre Y)
            + (if cBig ∈ Y then 1 else 0) := by
      intro Y
      unfold bipCutVal
      rw [source_sum_eq Y, target_sum_eq Y]
      ring
    apply le_antisymm
    · rcases (bipMinCut_proved (persistSrcCap mu) (persistTgtCap mu z)
          (persistRel A mu)).exists_cut_eq with ⟨Y', hY'⟩
      let Y : Finset (Tgt ((q - A) :: mu)) := Y'.image liftTgt
      have hpre : cutPre Y = Y' := by
        ext d
        simp only [cutPre, Y, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨d', hd', hd⟩
          have heq : d' = d := liftTgt_injective hd
          rwa [heq] at hd'
        · intro hd
          exact ⟨d, hd, rfl⟩
      have hbig : cBig ∉ Y := by
        intro h
        rw [Finset.mem_image] at h
        obtain ⟨d, _, hd⟩ := h
        exact liftTgt_ne_big d hd
      have hcutY : bipCutVal (srcCap ((q - A) :: mu))
            (tgtCapZ ((q - A) :: mu) z) (bRel q ((q - A) :: mu)) Y
          = bipCutVal (persistSrcCap mu) (persistTgtCap mu z) (persistRel A mu) Y' := by
        rw [cut_eq Y, hpre, if_neg hbig, Nat.add_zero]
      calc bipMaxFlow (srcCap ((q - A) :: mu)) (tgtCapZ ((q - A) :: mu) z)
            (bRel q ((q - A) :: mu))
          ≤ bipCutVal (srcCap ((q - A) :: mu)) (tgtCapZ ((q - A) :: mu) z)
              (bRel q ((q - A) :: mu)) Y :=
            bipMaxFlow_le_cut _ _ _ Y
        _ = bipCutVal (persistSrcCap mu) (persistTgtCap mu z) (persistRel A mu) Y' := hcutY
        _ = bipMaxFlow (persistSrcCap mu) (persistTgtCap mu z) (persistRel A mu) := hY'
    · rcases (bipMinCut_proved (srcCap ((q - A) :: mu)) (tgtCapZ ((q - A) :: mu) z)
          (bRel q ((q - A) :: mu))).exists_cut_eq with ⟨Y, hY⟩
      have hrec : bipMaxFlow (persistSrcCap mu) (persistTgtCap mu z) (persistRel A mu)
          ≤ bipCutVal (persistSrcCap mu) (persistTgtCap mu z) (persistRel A mu) (cutPre Y) :=
        bipMaxFlow_le_cut _ _ _ (cutPre Y)
      have hle : bipCutVal (persistSrcCap mu) (persistTgtCap mu z) (persistRel A mu) (cutPre Y)
          ≤ bipCutVal (srcCap ((q - A) :: mu)) (tgtCapZ ((q - A) :: mu) z)
              (bRel q ((q - A) :: mu)) Y := by
        have := cut_eq Y
        omega
      calc bipMaxFlow (persistSrcCap mu) (persistTgtCap mu z) (persistRel A mu)
          ≤ bipCutVal (persistSrcCap mu) (persistTgtCap mu z) (persistRel A mu) (cutPre Y) := hrec
        _ ≤ bipCutVal (srcCap ((q - A) :: mu)) (tgtCapZ ((q - A) :: mu) z)
              (bRel q ((q - A) :: mu)) Y := hle
        _ = bipMaxFlow (srcCap ((q - A) :: mu)) (tgtCapZ ((q - A) :: mu) z)
              (bRel q ((q - A) :: mu)) := hY
  exact ⟨flow_eq⟩


/-- Paper 32, Theorem `thm:persistent-core`. -/
theorem thm_persistent_core (A : ℕ) (hA : 1 ≤ A) (mu : List ℕ)
    (hmu_pos : ∀ x ∈ mu, 1 ≤ x) (b : ℕ) (hb_mem : b ∈ mu)
    (hb_max : ∀ x ∈ mu, x ≤ b)
    (q : ℕ) (hq1 : b < q - A) (hq2 : 2 * b ≤ q - 2) (hq3 : b + 2 * A + 2 ≤ q) :
    (let r := mu.length
     let s := mu.sum
     let B0star := persistB A mu 0
     let Binfstar := persistB A mu r
     let Z := Binfstar - B0star
     let m0 := max 20 (r + 2 + Z)
     Bval q (r + 2) ((q - A) :: mu) = B0star ∧
     Bval q (r + 2 + (r + 1) * (r + 2) / 2) ((q - A) :: mu) = Binfstar ∧
     Wbound q m0 ((q - A) :: mu) =
       ((s : ℤ) - (A : ℤ)) * ((m0 : ℤ) - (Binfstar : ℤ)) -
         (2 * (Binfstar : ℤ) - (m0 : ℤ)) * (q : ℤ)) := by
  classical
  have hCap : TotalSourceBound ((q - A) :: mu) := totalSourceBound_proved _
  have hMC : ∀ z : ℕ, BipMinCut (srcCap ((q - A) :: mu))
      (tgtCapZ ((q - A) :: mu) z) (bRel q ((q - A) :: mu)) :=
    fun z => bipMinCut_proved _ _ _
  have hTraffic : PersistentTrafficEquiv A mu q :=
    persistTrafficEquiv_proved A hA mu hmu_pos b hb_mem hb_max q hq1 hq2 hq3
  intro r s B0star Binfstar Z m0
  have hlam_mem : ∀ a ∈ ((q - A) :: mu), 1 ≤ a ∧ a ≤ q - 1 := by
    intro a ha
    rw [List.mem_cons] at ha
    rcases ha with rfl | hx
    · omega
    · have hxpos := hmu_pos a hx
      have hxle := hb_max a hx
      omega
  have hq2le : 2 ≤ q := by
    have hb1 : 1 ≤ b := by
      have := hmu_pos b hb_mem
      exact this
    omega
  have hlam_len : ((q - A) :: mu).length = r + 1 := by simp [r]
  have hP : r + 2 + (r + 1) * (r + 2) / 2 =
      ((q - A) :: mu).length + 1 +
        ((q - A) :: mu).length * (((q - A) :: mu).length + 1) / 2 := by
    rw [hlam_len]
  have hcrit := thm_critical_m q hq2le ((q - A) :: mu) hlam_mem 20 (by norm_num)
  -- Bval at h+1 and h+1+P
  have hB0 : Bval q (r + 2) ((q - A) :: mu) = B0star := by
    have h := hTraffic.flow_eq 0
    have h1 : Bval q (r + 2) ((q - A) :: mu) =
        bipMaxFlow (srcCap ((q - A) :: mu)) (tgtCapZ ((q - A) :: mu) 0)
          (bRel q ((q - A) :: mu)) := by
      unfold Bval BipB
      have hlen : r + 2 - 1 - ((q - A) :: mu).length = 0 := by
        rw [hlam_len]; omega
      rw [hlen]
    rw [h1, h]
  have hBinf : Bval q (r + 2 + (r + 1) * (r + 2) / 2) ((q - A) :: mu) = Binfstar := by
    have h := hTraffic.flow_eq ((r + 1) * (r + 2) / 2)
    have h1 : Bval q (r + 2 + (r + 1) * (r + 2) / 2) ((q - A) :: mu) =
        bipMaxFlow (srcCap ((q - A) :: mu))
          (tgtCapZ ((q - A) :: mu) ((r + 1) * (r + 2) / 2))
          (bRel q ((q - A) :: mu)) := by
      unfold Bval BipB
      have hlen : r + 2 + (r + 1) * (r + 2) / 2 - 1 - ((q - A) :: mu).length =
          (r + 1) * (r + 2) / 2 := by
        rw [hlam_len]; omega
      rw [hlen]
    rw [h1, h]
    have hr1 : 1 ≤ r := by
      cases mu with
      | nil => simp at hb_mem
      | cons x xs => simp [r]
    have hstab_le : r ≤ (r + 1) * (r + 2) / 2 := by
      rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 2)]
      nlinarith
    exact persistB_stabilize A mu _ hstab_le
  -- final Wbound formula from critical_m
  have hBinf_ge_B0 : B0star ≤ Binfstar := by
    have h0 := hcrit.1 0
    have hmin := Nat.min_le_left
      (Bval q (((q - A) :: mu).length + 1 +
          ((q - A) :: mu).length * (((q - A) :: mu).length + 1) / 2) ((q - A) :: mu))
      (Bval q (((q - A) :: mu).length + 1) ((q - A) :: mu) + 0)
    rw [← h0] at hmin
    have hle : Bval q (r + 2) ((q - A) :: mu) ≤
        Bval q (r + 2 + (r + 1) * (r + 2) / 2) ((q - A) :: mu) := by
      simpa [hlam_len] using hmin
    rw [← hB0, ← hBinf]
    exact hle
  have hZ0eq : B0star + Z = Binfstar := by omega
  have hm0_eq : m0 = max 20 (((q - A) :: mu).length + 1 + Z) := by
    rw [hlam_len]
  let Pfull := ((q - A) :: mu).length * (((q - A) :: mu).length + 1) / 2
  have hidxP : ((q - A) :: mu).length + 1 + Pfull =
      r + 2 + (r + 1) * (r + 2) / 2 := by
    unfold Pfull; rw [hlam_len]
  have hidx0 : ((q - A) :: mu).length + 1 = r + 2 := by rw [hlam_len]
  have hBP : Bval q (((q - A) :: mu).length + 1 + Pfull) ((q - A) :: mu) = Binfstar := by
    rw [hidxP]; exact hBinf
  have hB0full : Bval q (((q - A) :: mu).length + 1) ((q - A) :: mu) = B0star := by
    rw [hidx0]; exact hB0
  have hmaxeq : max 20 (((q - A) :: mu).length + 1 +
      (Bval q (((q - A) :: mu).length + 1 + Pfull) ((q - A) :: mu) -
        Bval q (((q - A) :: mu).length + 1) ((q - A) :: mu))) = m0 := by
    rw [hBP, hB0full, hidx0]
  have hW' : Wbound q m0 ((q - A) :: mu) =
      (m0 : ℤ) * (((q - A) :: mu).sum : ℤ) -
        (Binfstar : ℤ) * ((q : ℤ) + (((q - A) :: mu).sum : ℤ)) := by
    rw [← hmaxeq, ← hBP]
    exact hcrit.2.2
  refine ⟨hB0, hBinf, ?_⟩
  rw [hW']
  have hsumlam : (((q - A) :: mu).sum : ℤ) = (q : ℤ) - (A : ℤ) + (s : ℤ) := by
    have hAq : A ≤ q := by omega
    simp only [List.sum_cons, s]
    rw [Nat.cast_add, Nat.cast_sub hAq]
  rw [hsumlam]
  ring

end Paper32
end NumericalSemigroup
