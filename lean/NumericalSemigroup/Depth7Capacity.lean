import NumericalSemigroup.Depth5GenStrata

/-!
# The depth-seven pairwise sumset-capacity inequality (`lem:d7capacity`)

This file formalizes the combinatorial core of Lemma `lem:d7capacity` of
`papers/wilf-general-profiles.tex`.

For a numerical semigroup `S`, let `B = S.Pleft.erase S.mult` be the set of
left primitive generators different from the multiplicity.  For `r >= 1`
and a level `u`, `AStrata S u r` is the stratum of exact `r`-fold sums of
elements of `B` lying in level `u`:

* for `r = 1`, it is `B ∩ I_u` (primitive generators in that level);
* for `r >= 2`, it is `gStratum S B u r`, i.e. the elements of
  `aperyLevel S u` which are sums of exactly `r` elements of `B` and not
  sums of fewer elements.

The main theorem `capacity_ineq_of_nonempty` proves: for nonempty
`A_{u,r}`, `A_{v,s}` with `t = r + s`,
```
  |A_{u,r}| + |A_{v,s}| + sum_{ell=t}^{min 7 (u+v-2)} beta_{ell,t}
      <= choose (n + t - 2) t + 1,
```
where `n = |S.Pleft|` and `beta_{ell,t} = (gStratum S B ell t).card`.

The proof follows the paper.  Every element of `A_{u,r} + A_{v,s}` has
level at least `u + v - 1`, whereas elements counted by `beta_{ell,t}`
with `ell <= u + v - 2` have level at most `u + v - 2`; the two groups are
therefore disjoint.  Both lie inside the exact `t`-fold sumset of `B`,
which has at most `choose (|B| + t - 1) t` distinct values, and
`|U + V| >= |U| + |V| - 1` for nonempty finite subsets of `ℕ`.

The empty-stratum case needs separate treatment: the sum of the `beta`
terms alone is still at most `choose (|B| + t - 1) t`; the `|U| + |V|`
terms cannot be absorbed into the `+1` when one of the strata is empty.
This matches the big-M support rows of the LP relaxation, which activate the
inequality only when both strata are supported.
-/

open scoped BigOperators
open NumericalSemigroup
open Section5

namespace GeneralProfilesD7

noncomputable section

/-- The generator set `B = P ∩ L \ {m}` used in the paper. -/
def Bset (S : NS) : Finset ℕ := S.Pleft.erase S.mult

/-- The exact-`r` sum stratum in level `u` over `B = Pleft \ {m}`.
For `r = 1` this is `B ∩ I_u`; for `r >= 2` it is `gStratum`. -/
noncomputable def AStrata (S : NS) (u r : ℕ) : Finset ℕ := by
  classical
  exact if r = 1 then (Bset S).filter (fun x => S.inLevel u x)
        else Depth5Gen.gStratum S (Bset S) u r

lemma AStrata_eq_gStratum {S : NS} {u r : ℕ} (hr : r ≠ 1) :
    AStrata S u r = Depth5Gen.gStratum S (Bset S) u r := by
  classical
  unfold AStrata
  simp [hr]

/-- Membership characterization for `r = 1`. -/
lemma mem_AStrata_one {S : NS} {u x : ℕ} :
    x ∈ AStrata S u 1 ↔ x ∈ Bset S ∧ S.inLevel u x := by
  classical
  unfold AStrata
  simp

/-- Membership characterization for `r ≠ 1`. -/
lemma mem_AStrata_of_ne_one {S : NS} {u r x : ℕ} (hr : r ≠ 1) :
    x ∈ AStrata S u r ↔
      x ∈ Depth5Bands.aperyLevel S u ∧ x ∈ sumExact (Bset S) r ∧
        (r = 0 ∨ x ∉ sumLe (Bset S) (r - 1)) := by
  rw [AStrata_eq_gStratum hr, Depth5Gen.mem_gStratum]

/-- Every element of `A_{u,r}` lies in level `u`. -/
lemma AStrata_inLevel {S : NS} {u r x : ℕ} (hx : x ∈ AStrata S u r) :
    S.inLevel u x := by
  classical
  by_cases hr : r = 1
  · subst r
    exact (mem_AStrata_one.mp hx).2
  · rw [AStrata_eq_gStratum hr] at hx
    have hxX := Depth5Bands.aperyLevel_subset_Xlevel S u
      (Depth5Gen.gStratum_subset_aperyLevel (S := S) (A := Bset S) hx)
    exact ((S.mem_Xlevel).1 hxX).2

/-- Every element of `A_{u,r}` is an exact `r`-fold sum of elements of `B`. -/
lemma AStrata_mem_sumExact {S : NS} {u r x : ℕ} (hx : x ∈ AStrata S u r) :
    x ∈ sumExact (Bset S) r := by
  classical
  by_cases hr : r = 1
  · subst r
    exact mem_sumExact_one.mpr (mem_AStrata_one.mp hx).1
  · rw [AStrata_eq_gStratum hr] at hx
    exact (Depth5Gen.mem_gStratum.mp hx).2.1

/-- The cardinals of the strata over `B` are the `gbeta` numbers for `r ≠ 1`. -/
lemma card_AStrata_eq_gbeta {S : NS} {u r : ℕ} (hr : r ≠ 1) :
    (AStrata S u r).card = Depth5Gen.gbeta S (Bset S) u r := by
  rw [AStrata_eq_gStratum hr]
  rfl

/-- Disjointness in the level parameter. -/
lemma AStrata_disjoint_level {S : NS} {u v r : ℕ} (huv : u ≠ v) :
    Disjoint (AStrata S u r) (AStrata S v r) := by
  classical
  rw [Finset.disjoint_left]
  intro x hxu hxv
  exact huv (inLevel_unique (AStrata_inLevel hxu) (AStrata_inLevel hxv))

/-- Finite sumset `U + V` of subsets of `ℕ`. -/
def addSet (U V : Finset ℕ) : Finset ℕ :=
  U.biUnion (fun a => V.image (fun b => a + b))

lemma mem_addSet {U V : Finset ℕ} {z : ℕ} :
    z ∈ addSet U V ↔ ∃ a ∈ U, ∃ b ∈ V, a + b = z := by
  simp [addSet, Finset.mem_biUnion, Finset.mem_image, eq_comm]

lemma addSet_subset_sumExact {S : NS} {U V : Finset ℕ} {r s : ℕ}
    (hU : U ⊆ sumExact (Bset S) r) (hV : V ⊆ sumExact (Bset S) s) :
    addSet U V ⊆ sumExact (Bset S) (r + s) := by
  intro z hz
  rcases mem_addSet.mp hz with ⟨a, ha, b, hb, rfl⟩
  exact sumExact_add_mem (hU ha) (hV hb)

/-- **Cardinality lower bound for sumsets of finite sets of integers**:
if `U` and `V` are nonempty, then `|U| + |V| <= |U + V| + 1`.
This is the elementary `|U + V| >= |U| + |V| - 1` inequality. -/
lemma card_addSet_ge (U V : Finset ℕ) (hU : U.Nonempty) (hV : V.Nonempty) :
    U.card + V.card ≤ (addSet U V).card + 1 := by
  classical
  -- Strong induction on `|V|`.
  let P : ℕ → Prop := fun k =>
    ∀ V : Finset ℕ, V.card = k → V.Nonempty →
      U.card + V.card ≤ (addSet U V).card + 1
  have hP : ∀ k, P k := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro V hVcard hVne
      let v := V.max' hVne
      have hvV : v ∈ V := Finset.max'_mem V hVne
      by_cases hV' : (V.erase v).Nonempty
      · -- `Vminus = V \ {max V}` is nonempty and smaller.
        let Vminus := V.erase v
        have hcard_minus : Vminus.card = V.card - 1 := by
          simpa [Vminus] using Finset.card_erase_of_mem hvV
        have hcard' : Vminus.card < k := by
          have hpos : 0 < V.card := hVne.card_pos
          omega
        have ih' := ih Vminus.card hcard' Vminus rfl hV'
        -- `u_max + v` is a new element of `U + V` not in `U + Vminus`.
        let u := U.max' hU
        have huU : u ∈ U := Finset.max'_mem U hU
        have hnew_mem : u + v ∈ addSet U V := by
          rw [mem_addSet]
          exact ⟨u, huU, v, hvV, rfl⟩
        have hnew_not : u + v ∉ addSet U Vminus := by
          intro hm
          rcases mem_addSet.mp hm with ⟨a, ha, b, hb, hab⟩
          have hbV : b ∈ V := Finset.mem_of_mem_erase hb
          have hbne : b ≠ v := (Finset.mem_erase.mp hb).1
          have hbv : b < v :=
            lt_of_le_of_ne (Finset.le_max' V b hbV) hbne
          have hau : a ≤ u := Finset.le_max' U a ha
          omega
        -- Hence `insert (u + v) (addSet U Vminus) ⊆ addSet U V`.
        have hsub : insert (u + v) (addSet U Vminus) ⊆ addSet U V := by
          intro z hz
          rw [Finset.mem_insert] at hz
          rcases hz with rfl | hz'
          · exact hnew_mem
          · rcases mem_addSet.mp hz' with ⟨a, ha, b, hb, rfl⟩
            rw [mem_addSet]
            exact ⟨a, ha, b, Finset.mem_of_mem_erase hb, rfl⟩
        have hcard_union : (insert (u + v) (addSet U Vminus)).card =
            (addSet U Vminus).card + 1 := by
          rw [Finset.card_insert_of_notMem hnew_not]
        have hle := Finset.card_le_card hsub
        have hVcard_eq : V.card = Vminus.card + 1 := by omega
        omega
      · -- `V` is a singleton.
        have hVsingle : V = {v} := by
          apply Finset.eq_singleton_iff_unique_mem.mpr
          refine ⟨hvV, ?_⟩
          intro x hx
          by_contra hxv
          apply hV'
          exact ⟨x, Finset.mem_erase.mpr ⟨hxv, hx⟩⟩
        rw [hVsingle]
        have himg : addSet U {v} = U.image (fun a => a + v) := by
          ext z
          rw [mem_addSet]
          constructor
          · rintro ⟨a, ha, b, hb, rfl⟩
            rw [Finset.mem_singleton] at hb
            subst hb
            exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
          · intro hz
            rcases Finset.mem_image.mp hz with ⟨a, ha, rfl⟩
            exact ⟨a, ha, v, Finset.mem_singleton_self v, rfl⟩
        rw [himg]
        have hinj : Function.Injective (fun a : ℕ => a + v) := by
          intro a b hab
          dsimp only at hab
          omega
        rw [Finset.card_image_of_injective _ hinj]
        simp
  exact hP V.card V rfl hV

/-- The level lower bound for sums: if `a` is in level `u ≥ 1` and `b` in
level `v ≥ 1`, then `a + b` has level at least `u + v - 1`. -/
lemma inLevel_add_ge {S : NS} {u v a b : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (ha : S.inLevel u a) (hb : S.inLevel v b) :
    (u + v - 1) * S.mult - S.rho ≤ a + b := by
  have hm := S.mult_pos
  have hrho := S.rho_lt_mult
  -- Lower bounds on the two summands, converted to subtraction-free form.
  have h1 : u * S.mult - S.rho ≤ a := ha.1
  have h2 : v * S.mult - S.rho ≤ b := hb.1
  have huM : u * S.mult ≤ a + S.rho := by omega
  have hvM : v * S.mult ≤ b + S.rho := by omega
  -- Write `v = (v - 1) + 1`.
  have hv' : v = (v - 1) + 1 := by omega
  have hmul2 : v * S.mult = (v - 1) * S.mult + S.mult := by
    calc v * S.mult = ((v - 1) + 1) * S.mult := congrArg (fun x => x * S.mult) hv'
      _ = (v - 1) * S.mult + 1 * S.mult := Nat.add_mul _ _ _
      _ = (v - 1) * S.mult + S.mult := by rw [one_mul]
  -- From `v*m <= b + rho` and `rho < m`, get `(v-1)*m <= b`.
  have hb' : (v - 1) * S.mult ≤ b := by omega
  have hsum : u * S.mult + (v - 1) * S.mult ≤ a + b + S.rho := by omega
  -- Rewrite `(u+v-1)*m` and remove the subtraction using `omega`.
  have huv : u + v - 1 = u + (v - 1) := by omega
  have hmul : (u + v - 1) * S.mult =
      u * S.mult + (v - 1) * S.mult := by
    rw [huv, Nat.add_mul]
  rw [hmul]
  omega

/-- The sum of `gbeta` over a range of levels `ell ∈ [t, h]` is bounded by
the number of `t`-multisets of `B`, for `t ≥ 2`. -/
lemma beta_sum_le_choose {S : NS} {t h : ℕ} (ht : 2 ≤ t) :
    ∑ ell ∈ Finset.Ico t (h + 1), Depth5Gen.gbeta S (Bset S) ell t ≤
      Nat.choose ((Bset S).card + t - 1) t := by
  classical
  -- The levels in the range are pairwise disjoint strata of exact `t`-sums.
  let fam : ℕ → Finset ℕ := fun ell => AStrata S ell t
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Ico t (h + 1)) : Set ℕ) fam := by
    intro i _ j _ hij
    exact AStrata_disjoint_level (S := S) hij
  have hsub : ((Finset.Ico t (h + 1)).biUnion fam) ⊆ sumExact (Bset S) t := by
    intro z hz
    rcases Finset.mem_biUnion.mp hz with ⟨ell, _, hzell⟩
    exact AStrata_mem_sumExact hzell
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj] at hcard
  have hgb : ∀ ell, Depth5Gen.gbeta S (Bset S) ell t = (AStrata S ell t).card := by
    intro ell
    exact (card_AStrata_eq_gbeta (S := S) (u := ell) (r := t) (by omega)).symm
  simp_rw [hgb]
  exact hcard.trans (Depth5Bands.card_sumExact_le (Bset S) t)

/-- The multiplicity `m` belongs to `Pleft` at depth `q = 7`. -/
lemma mult_mem_Pleft {S : NS} (hq : S.q = 7) : S.mult ∈ S.Pleft := by
  refine (S.mem_Pleft).2 ⟨(S.mem_primitives).2 ?_, ?_⟩
  · refine ⟨S.mult_mem, S.mult_pos, ?_⟩
    intro y z hy hz hypos hzpos heq
    have hyge := S.mult_le hy hypos
    have hzge := S.mult_le hz hzpos
    omega
  · have hc : S.conductor = 7 * S.mult - S.rho := by
      rw [S.conductor_eq_q_mul_sub_rho, hq]
    have hrho := S.rho_lt_mult
    have hm := S.mult_pos
    omega

lemma Bset_card {S : NS} (hq : S.q = 7) : (Bset S).card = S.Pleft.card - 1 := by
  unfold Bset
  exact Finset.card_erase_of_mem (mult_mem_Pleft hq)

/-- **Main capacity inequality (nonempty strata).**  For a depth-seven
semigroup (`q = 7`), nonempty exact strata `A_{u,r}` and `A_{v,s}` satisfy
the paper's inequality with `t = r + s`. -/
theorem capacity_ineq_of_nonempty {S : NS} (hq : S.q = 7)
    {r s u v : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hUne : (AStrata S u r).Nonempty) (hVne : (AStrata S v s).Nonempty) :
    (AStrata S u r).card + (AStrata S v s).card +
        ∑ ell ∈ Finset.Ico (r + s) (min 7 (u + v - 2) + 1),
          Depth5Gen.gbeta S (Bset S) ell (r + s)
      ≤ Nat.choose (S.Pleft.card + (r + s) - 2) (r + s) + 1 := by
  classical
  set t := r + s with htdef
  set U := AStrata S u r
  set V := AStrata S v s
  set W := addSet U V
  have ht2 : 2 ≤ t := by omega
  -- The low-level `beta` strata union.
  set low : Finset ℕ := (Finset.Ico t (min 7 (u + v - 2) + 1)).biUnion
    (fun ell => AStrata S ell t)
  have hlow_disj : Set.PairwiseDisjoint
      (↑(Finset.Ico t (min 7 (u + v - 2) + 1)) : Set ℕ)
      (fun ell => AStrata S ell t) := by
    intro i _ j _ hij
    exact AStrata_disjoint_level (S := S) hij
  have hlow_card : low.card = ∑ ell ∈ Finset.Ico t (min 7 (u + v - 2) + 1),
      (AStrata S ell t).card := by
    rw [Finset.card_biUnion hlow_disj]
  -- Both `W` and `low` are subsets of `sumExact B t`.
  have hWsub : W ⊆ sumExact (Bset S) t := by
    exact addSet_subset_sumExact (fun x hx => AStrata_mem_sumExact hx)
      (fun x hx => AStrata_mem_sumExact hx)
  have hlow_sub : low ⊆ sumExact (Bset S) t := by
    intro z hz
    rcases Finset.mem_biUnion.mp hz with ⟨ell, _, hzell⟩
    exact AStrata_mem_sumExact hzell
  -- Disjointness: `W` has level at least `u+v-1`, `low` at most `u+v-2`.
  have hWlow_disj : Disjoint W low := by
    rw [Finset.disjoint_left]
    intro z hzW hzlow
    rcases mem_addSet.mp hzW with ⟨a, ha, b, hb, rfl⟩
    have hlowlev : ((u + v - 1) * S.mult - S.rho) ≤ a + b :=
      inLevel_add_ge hu hv (AStrata_inLevel ha) (AStrata_inLevel hb)
    rcases Finset.mem_biUnion.mp hzlow with ⟨ell, hell, hzell⟩
    have hell_le : ell ≤ u + v - 2 := by
      have := (Finset.mem_Ico.mp hell).2
      omega
    have hzup : a + b < (ell + 1) * S.mult - S.rho := (AStrata_inLevel hzell).2
    have hmul : (ell + 1) * S.mult ≤ (u + v - 1) * S.mult :=
      Nat.mul_le_mul_right _ (by omega)
    have hsub : (ell + 1) * S.mult - S.rho ≤ (u + v - 1) * S.mult - S.rho :=
      Nat.sub_le_sub_right hmul S.rho
    omega
  -- The union is contained in `sumExact B t`.
  have hunion_sub : W ∪ low ⊆ sumExact (Bset S) t := by
    intro z hz
    rw [Finset.mem_union] at hz
    exact hz.elim (fun h => hWsub h) (fun h => hlow_sub h)
  have hcard_union_le := Finset.card_le_card hunion_sub
  have hcard_union : (W ∪ low).card = W.card + low.card :=
    Finset.card_union_of_disjoint hWlow_disj
  have hsumExact_le := Depth5Bands.card_sumExact_le (Bset S) t
  -- Rewrite the right-hand side with `n = |Pleft|` using `|B| = n - 1`.
  have hBcard := Bset_card hq
  have hnpos : 0 < S.Pleft.card :=
    Finset.card_pos.mpr ⟨S.mult, mult_mem_Pleft hq⟩
  have harg : (Bset S).card + t - 1 = S.Pleft.card + t - 2 := by omega
  have hchooseEq : Nat.choose ((Bset S).card + t - 1) t =
      Nat.choose (S.Pleft.card + t - 2) t := by rw [harg]
  have hWlow_le : W.card + low.card ≤
      Nat.choose (S.Pleft.card + t - 2) t := by
    have h1 : W.card + low.card ≤ Nat.choose ((Bset S).card + t - 1) t := by
      rw [← hcard_union]
      exact hcard_union_le.trans hsumExact_le
    rwa [hchooseEq] at h1
  -- Cardinal of the low union equals the sum of `gbeta`.
  have hlow_gbeta : low.card =
      ∑ ell ∈ Finset.Ico t (min 7 (u + v - 2) + 1),
        Depth5Gen.gbeta S (Bset S) ell t := by
    rw [hlow_card]
    apply Finset.sum_congr rfl
    intro ell _
    exact card_AStrata_eq_gbeta (S := S) (u := ell) (r := t) (by omega)
  -- Sumset cardinal lower bound.
  have hWV := card_addSet_ge U V hUne hVne
  -- Combine the inequalities.
  have hmain : U.card + V.card + low.card ≤
      Nat.choose (S.Pleft.card + t - 2) t + 1 := by
    calc U.card + V.card + low.card
        ≤ (W.card + 1) + low.card := Nat.add_le_add_right hWV low.card
      _ = W.card + low.card + 1 := by omega
      _ ≤ Nat.choose (S.Pleft.card + t - 2) t + 1 :=
          Nat.add_le_add_right hWlow_le 1
  rw [hlow_gbeta] at hmain
  exact hmain

/-- Empty-stratum part: the `beta` sum alone is always bounded by the
`t`-multiset count (no nonemptiness needed). -/
theorem beta_sum_le {S : NS} (hq : S.q = 7)
    {r s u v : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    ∑ ell ∈ Finset.Ico (r + s) (min 7 (u + v - 2) + 1),
        Depth5Gen.gbeta S (Bset S) ell (r + s)
      ≤ Nat.choose (S.Pleft.card + (r + s) - 2) (r + s) := by
  have ht2 : 2 ≤ r + s := by omega
  have h := beta_sum_le_choose (S := S) (t := r + s)
    (h := min 7 (u + v - 2)) ht2
  have hBcard := Bset_card hq
  have hnpos : 0 < S.Pleft.card :=
    Finset.card_pos.mpr ⟨S.mult, mult_mem_Pleft hq⟩
  have harg : (Bset S).card + (r + s) - 1 =
      S.Pleft.card + (r + s) - 2 := by omega
  have hchooseEq : Nat.choose ((Bset S).card + (r + s) - 1) (r + s) =
      Nat.choose (S.Pleft.card + (r + s) - 2) (r + s) := by rw [harg]
  rwa [hchooseEq] at h

end

end GeneralProfilesD7
