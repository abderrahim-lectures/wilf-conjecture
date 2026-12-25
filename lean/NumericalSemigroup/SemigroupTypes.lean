import NumericalSemigroup.Q6LPModel
import NumericalSemigroup.Q6Levels

/-!
# Semigroup-side multiset types for the `q = 6` LP relaxation

For a numerical semigroup `S` with `q = 6` and `p_5 = 0`, this file
associates to each exact-length stratum element a chosen multiset of the
generator set `B = Pleft \ {m}` (via `Sym`), records its level count
vector, and proves the level-interval bounds and multiset-type capacity
inequalities needed for primal feasibility of the LP.
-/

open NumericalSemigroup
open scoped BigOperators

namespace Q6LP

noncomputable section

open Q6 GeneralProfilesQ6 Depth5Gen

/-! ## Chosen multiset representations and level counts -/

/-- A chosen symmetric-power representation of `x` by `r` elements of
`B = Pleft \ {m}`, when one exists; otherwise a default repeated `0`. -/
noncomputable def repSym (S : NS) (r x : Nat) : Sym Nat r := by
  classical
  exact if h : ∃ m : Sym Nat r, ((m : Multiset Nat).sum = x ∧
      ∀ a ∈ (m : Multiset Nat), a ∈ Bset S)
    then Classical.choose h
    else Sym.replicate r 0

lemma repSym_spec {S : NS} (r x : Nat)
    (h : ∃ m : Sym Nat r, ((m : Multiset Nat).sum = x ∧
      ∀ a ∈ (m : Multiset Nat), a ∈ Bset S)) :
    ((repSym S r x : Sym Nat r) : Multiset Nat).sum = x ∧
      ∀ a ∈ ((repSym S r x : Sym Nat r) : Multiset Nat), a ∈ Bset S := by
  classical
  unfold repSym
  rw [dite_eq_left h]
  exact Classical.choose_spec h

/-- A multiset representation exists for every element of an exact-length
stratum over `Pleft`. -/
lemma exists_sym_of_mem_gStratum {S : NS} {j r x : Nat}
    (hx : x ∈ gStratum S S.Pleft j r) :
    ∃ m : Sym Nat r, ((m : Multiset Nat).sum = x ∧
      ∀ a ∈ (m : Multiset Nat), a ∈ Bset S) := by
  have hxa : x ∈ Depth5Bands.aperyLevel S j := (mem_gStratum.mp hx).1
  have hxex := (mem_gStratum.mp hx).2.1
  have hxX : x ∈ S.Xlevel j := Depth5Bands.aperyLevel_subset_Xlevel S j hxa
  have hxAp : S.IsApery x := Section5.Xlevel_isApery hxX
  have hxApery : x ∈ S.apery := (S.mem_apery).2 hxAp
  have hxBex := (Q6.sumExact_Pleft_iff_Bset hxApery).1 hxex
  rw [Depth5Bands.sumExact_eq_image_symSum] at hxBex
  rcases Finset.mem_image.mp hxBex with ⟨m, hm, hsum⟩
  refine ⟨m, ?_, ?_⟩
  · show (m : Multiset Nat).sum = x
    rw [← hsum]
    rfl
  · exact Finset.mem_sym_iff.mp hm

/-- The level count vector `(c_1,c_2,c_3,c_4)` of a multiset of
generators. -/
def levelCounts (S : NS) {r : Nat} (m : Sym Nat r) : Nat × Nat × Nat × Nat :=
  (Multiset.count 1 ((m : Multiset Nat).map (lvlOf S)),
   Multiset.count 2 ((m : Multiset Nat).map (lvlOf S)),
   Multiset.count 3 ((m : Multiset Nat).map (lvlOf S)),
   Multiset.count 4 ((m : Multiset Nat).map (lvlOf S)))

/-- The level sum `S_τ = c_1 + 2 c_2 + 3 c_3 + 4 c_4`. -/
def tauSum (v : Nat × Nat × Nat × Nat) : Nat :=
  v.1 + 2 * v.2.1 + 3 * v.2.2.1 + 4 * v.2.2.2

/-- The level-1 count `n_1(τ)`. -/
def tauN1 (v : Nat × Nat × Nat × Nat) : Nat := v.1

/-- The canonical multiset with prescribed level counts `(c1,c2,c3,c4)`. -/
def tauMs (c1 c2 c3 c4 : Nat) : Multiset Nat :=
  Multiset.replicate c1 1 + Multiset.replicate c2 2 +
    Multiset.replicate c3 3 + Multiset.replicate c4 4

lemma tauMs_card (c1 c2 c3 c4 : Nat) :
    (tauMs c1 c2 c3 c4).card = c1 + c2 + c3 + c4 := by
  simp [tauMs, Multiset.card_add]

lemma count_replicate_nat (a b n : Nat) :
    Multiset.count a (Multiset.replicate n b) = if a = b then n else 0 := by
  rw [Multiset.count_replicate]
  by_cases h : a = b <;> simp [h, eq_comm]

lemma count_tauMs_one (c1 c2 c3 c4 : Nat) :
    Multiset.count 1 (tauMs c1 c2 c3 c4) = c1 := by
  simp [tauMs, Multiset.count_add, count_replicate_nat]

lemma count_tauMs_two (c1 c2 c3 c4 : Nat) :
    Multiset.count 2 (tauMs c1 c2 c3 c4) = c2 := by
  simp [tauMs, Multiset.count_add, count_replicate_nat]

lemma count_tauMs_three (c1 c2 c3 c4 : Nat) :
    Multiset.count 3 (tauMs c1 c2 c3 c4) = c3 := by
  simp [tauMs, Multiset.count_add, count_replicate_nat]

lemma count_tauMs_four (c1 c2 c3 c4 : Nat) :
    Multiset.count 4 (tauMs c1 c2 c3 c4) = c4 := by
  simp [tauMs, Multiset.count_add, count_replicate_nat]

lemma card_filter_levels_eq (ell : Nat → Nat) (m : Multiset Nat)
    (h : ∀ a ∈ m, ell a ∈ Finset.Icc 1 4) :
    (∑ u ∈ Finset.Icc 1 4, (m.filter (fun a => ell a = u)).card) = m.card := by
  have hsplit := multiset_eq_sum_levelFilters ell m h
  rw [← Multiset.card_sum]
  rw [← hsplit]

lemma levelCounts_sum_eq {S : NS} (hq : S.q = 6) (hp5 : S.p 5 = 0)
    {r : Nat} {m : Sym Nat r}
    (hm : ∀ a ∈ (m : Multiset Nat), a ∈ Bset S) :
    (levelCounts S m).1 + (levelCounts S m).2.1 +
      (levelCounts S m).2.2.1 + (levelCounts S m).2.2.2 = r := by
  have hlev : ∀ a ∈ (m : Multiset Nat), lvlOf S a ∈ Finset.Icc 1 4 :=
    fun a ha => Bset_lvl_mem_Icc14 hq hp5 (hm a ha)
  have hsplit := multiset_eq_sum_levelFilters (lvlOf S) (m : Multiset Nat) hlev
  have hcardm : (m : Multiset Nat).card = r := m.2
  have h1 : Multiset.count 1 ((m : Multiset Nat).map (lvlOf S)) =
      ((m : Multiset Nat).filter (fun a => lvlOf S a = 1)).card :=
    count_map_eq_filter_card (lvlOf S) (m : Multiset Nat) 1
  have h2 : Multiset.count 2 ((m : Multiset Nat).map (lvlOf S)) =
      ((m : Multiset Nat).filter (fun a => lvlOf S a = 2)).card :=
    count_map_eq_filter_card (lvlOf S) (m : Multiset Nat) 2
  have h3 : Multiset.count 3 ((m : Multiset Nat).map (lvlOf S)) =
      ((m : Multiset Nat).filter (fun a => lvlOf S a = 3)).card :=
    count_map_eq_filter_card (lvlOf S) (m : Multiset Nat) 3
  have h4 : Multiset.count 4 ((m : Multiset Nat).map (lvlOf S)) =
      ((m : Multiset Nat).filter (fun a => lvlOf S a = 4)).card :=
    count_map_eq_filter_card (lvlOf S) (m : Multiset Nat) 4
  have hsum := card_filter_levels_eq (lvlOf S) (m : Multiset Nat) hlev
  have hIcc : Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset Nat) := by decide
  rw [hIcc] at hsum
  norm_num [Finset.sum_insert] at hsum
  -- the four card sum equals r
  dsimp only [levelCounts]
  rw [h1, h2, h3, h4]
  omega

lemma sum_map_level_eq_tauSum {S : NS} (hq : S.q = 6) (hp5 : S.p 5 = 0)
    {r : Nat} {m : Sym Nat r}
    (hm : ∀ a ∈ (m : Multiset Nat), a ∈ Bset S) :
    (Multiset.map (lvlOf S) (m : Multiset Nat)).sum = tauSum (levelCounts S m) := by
  -- first show the sum equals the weighted sum of counts on 1..4
  have hlev : ∀ b ∈ Multiset.map (lvlOf S) (m : Multiset Nat), b ∈ Finset.Icc 1 4 := by
    intro b hb
    rw [Multiset.mem_map] at hb
    rcases hb with ⟨a, ha, rfl⟩
    exact Bset_lvl_mem_Icc14 hq hp5 (hm a ha)
  have hsum := multiset_eq_sum_levelFilters id
    (Multiset.map (lvlOf S) (m : Multiset Nat)) (by simpa using hlev)
  -- take multisets sums on both sides
  have hcard_sum : ∀ (s : Finset Nat) (f : Nat → Multiset Nat),
      (∑ u ∈ s, f u).sum = ∑ u ∈ s, (f u).sum := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, Multiset.sum_add, ih]
  have hsum' : (Multiset.map (lvlOf S) (m : Multiset Nat)).sum =
      ∑ u ∈ Finset.Icc 1 4,
        ((Multiset.map (lvlOf S) (m : Multiset Nat)).filter (fun b => id b = u)).sum := by
    conv_lhs => rw [hsum]
    rw [hcard_sum]
  rw [hsum']
  have hterm : ∀ u ∈ Finset.Icc 1 4,
      ((Multiset.map (lvlOf S) (m : Multiset Nat)).filter (fun b => id b = u)).sum =
        u * Multiset.count u (Multiset.map (lvlOf S) (m : Multiset Nat)) := by
    intro u hu
    have hfeq : (Multiset.map (lvlOf S) (m : Multiset Nat)).filter (fun b => id b = u) =
        Multiset.replicate (Multiset.count u (Multiset.map (lvlOf S) (m : Multiset Nat))) u := by
      simpa [eq_comm] using Multiset.filter_eq'
        (Multiset.map (lvlOf S) (m : Multiset Nat)) u
    rw [hfeq, Multiset.sum_replicate]
    simp [Nat.mul_comm]
  rw [Finset.sum_congr rfl hterm]
  have hIcc : Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset Nat) := by decide
  rw [hIcc]
  norm_num [Finset.sum_insert]
  simp only [tauSum, levelCounts]
  ring

end
end Q6LP
