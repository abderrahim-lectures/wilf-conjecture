import NumericalSemigroup.Depth5Bands
import NumericalSemigroup.LevelAdditivity

/-!
# Level capacity directly on the project's numerical-semigroup bands

`Depth5Bands.stratum` and `Depth5Bands.beta` are defined at every depth, despite
the historical module name. We instantiate the integer cardinality theorem on
these exact strata. No depth-five or concentrated-profile assumption occurs in
the main theorem; concentration is used only for the Binomial-cap corollary.
-/

open scoped Pointwise BigOperators

namespace LevelAdditivityNS

open NumericalSemigroup Section5 Depth5Bands LevelAdditivity

/-- Map a finite set of naturals is injectively to a finite set of integers. -/
def natCastFinset (A : Finset ℕ) : Finset ℤ :=
  A.map (⟨fun a : ℕ => (a : ℤ), by
    intro a b h
    exact Int.ofNat.inj h⟩ : ℕ ↪ ℤ)

lemma mem_natCastFinset {A : Finset ℕ} {x : ℤ} :
    x ∈ natCastFinset A ↔ ∃ a ∈ A, (a : ℤ) = x := by
  constructor
  · intro hx
    obtain ⟨a, ha, hax⟩ := Finset.mem_map.mp hx
    exact ⟨a, ha, hax⟩
  · rintro ⟨a, ha, rfl⟩
    exact Finset.mem_map.mpr ⟨a, ha, rfl⟩

@[simp] lemma card_natCastFinset (A : Finset ℕ) :
    (natCastFinset A).card = A.card := by
  exact Finset.card_map _

/-- The natural-number level intervals cast to the integer intervals, including
level zero where the natural left endpoint is truncated. -/
lemma inBand_natCast {S : NS} {j x : ℕ} (hx : S.inLevel j x) :
    InBand (S.mult : ℤ) (S.rho : ℤ) (j : ℤ) (x : ℤ) := by
  have hr := S.rho_lt_mult
  have hmono : S.mult ≤ (j + 1) * S.mult := by
    calc
      S.mult = 1 * S.mult := (Nat.one_mul _).symm
      _ ≤ (j + 1) * S.mult := Nat.mul_le_mul_right _ (by omega)
  have hrleup : S.rho ≤ (j + 1) * S.mult := hr.le.trans hmono
  unfold NS.inLevel at hx
  unfold InBand
  constructor
  · by_cases hl : S.rho ≤ j * S.mult
    · have hcast : (((j * S.mult - S.rho : ℕ) : ℤ)) ≤ (x : ℤ) := by
        exact_mod_cast hx.1
      rw [Nat.cast_sub hl, Nat.cast_mul] at hcast
      exact hcast
    · have hlt : (((j * S.mult : ℕ) : ℤ)) < (S.rho : ℤ) := by
        exact_mod_cast Nat.lt_of_not_ge hl
      rw [Nat.cast_mul] at hlt
      have hxnon : (0 : ℤ) ≤ (x : ℤ) := Int.natCast_nonneg x
      omega
  · have hcast : (x : ℤ) < (((j + 1) * S.mult - S.rho : ℕ) : ℤ) := by
      exact_mod_cast hx.2
    rw [Nat.cast_sub hrleup, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hcast
    exact hcast

/-- Membership in a stratum supplies its integer level interval. -/
lemma inBand_of_mem_stratum {S : NS} {j r x : ℕ} (hx : x ∈ stratum S j r) :
    InBand (S.mult : ℤ) (S.rho : ℤ) (j : ℤ) (x : ℤ) := by
  apply inBand_natCast
  exact ((S.mem_Xlevel).1 (aperyLevel_subset_Xlevel S j (mem_stratum.mp hx).1)).2

/-- Union of all exact strata in levels `0,...,K`. -/
noncomputable def lowStrata (S : NS) (K r : ℕ) : Finset ℕ :=
  (Finset.range (K + 1)).biUnion (fun j => stratum S j r)

lemma card_lowStrata (S : NS) (K r : ℕ) :
    (lowStrata S K r).card = ∑ j ∈ Finset.range (K + 1), beta S j r := by
  classical
  unfold lowStrata beta
  apply Finset.card_biUnion
  intro i hi j hj hij
  exact stratum_disjoint_level hij

/-- **Pairwise level-capacity inequality on the project beta table.** If two
source entries are positive and `K+2=u+v`, then all target exact strata through
level `K`, together with the two source sumsets, fit in the full `(r+s)`-fold
sumset. No depth-five or concentrated-profile hypothesis is needed. -/
theorem beta_pairwise_level_capacity (S : NS) (u v r s K : ℕ)
    (hK : K + 2 = u + v)
    (hu : 0 < beta S u r) (hv : 0 < beta S v s) :
    (∑ j ∈ Finset.range (K + 1), beta S j (r + s)) + beta S u r + beta S v s ≤
      ((S.Xlevel 1).card + (r + s) - 1).choose (r + s) + 1 := by
  let A := natCastFinset (stratum S u r)
  let B := natCastFinset (stratum S v s)
  let C := natCastFinset (sumExact (S.Xlevel 1) (r + s))
  let D := natCastFinset (lowStrata S K (r + s))
  have hm : (0 : ℤ) < (S.mult : ℤ) := by exact_mod_cast S.mult_pos
  have hrho0 : (0 : ℤ) ≤ (S.rho : ℤ) := Int.natCast_nonneg _
  have hrhom : (S.rho : ℤ) < (S.mult : ℤ) := by exact_mod_cast S.rho_lt_mult
  have hA : A.Nonempty := by
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hu
    exact ⟨(a : ℤ), mem_natCastFinset.mpr ⟨a, ha, rfl⟩⟩
  have hB : B.Nonempty := by
    obtain ⟨b, hb⟩ := Finset.card_pos.mp hv
    exact ⟨(b : ℤ), mem_natCastFinset.mpr ⟨b, hb, rfl⟩⟩
  have hsum : A + B ⊆ C := by
    intro z hz
    rcases Finset.mem_add.mp hz with ⟨x, hx, y, hy, rfl⟩
    rcases mem_natCastFinset.mp hx with ⟨a, ha, rfl⟩
    rcases mem_natCastFinset.mp hy with ⟨b, hb, rfl⟩
    apply mem_natCastFinset.mpr
    refine ⟨a + b, ?_, by norm_num⟩
    exact sumExact_add_mem (mem_stratum.mp ha).2.1 (mem_stratum.mp hb).2.1
  have htarget : D ⊆ C := by
    intro z hz
    rcases mem_natCastFinset.mp hz with ⟨a, ha, rfl⟩
    apply mem_natCastFinset.mpr
    refine ⟨a, ?_, rfl⟩
    obtain ⟨j, hj, haj⟩ := Finset.mem_biUnion.mp ha
    exact (mem_stratum.mp haj).2.1
  have hcap : C.card ≤ ((S.Xlevel 1).card + (r + s) - 1).choose (r + s) := by
    simpa [C] using card_sumExact_le (S.Xlevel 1) (r + s)
  have hlevelA : ∀ x ∈ A, InBand (S.mult : ℤ) (S.rho : ℤ) (u : ℤ) x := by
    intro x hx
    rcases mem_natCastFinset.mp hx with ⟨a, ha, rfl⟩
    exact inBand_of_mem_stratum ha
  have hlevelB : ∀ x ∈ B, InBand (S.mult : ℤ) (S.rho : ℤ) (v : ℤ) x := by
    intro x hx
    rcases mem_natCastFinset.mp hx with ⟨a, ha, rfl⟩
    exact inBand_of_mem_stratum ha
  have hlevelD : ∀ z ∈ D, ∃ j : ℤ, j + 2 ≤ (u : ℤ) + (v : ℤ) ∧
      InBand (S.mult : ℤ) (S.rho : ℤ) j z := by
    intro z hz
    rcases mem_natCastFinset.mp hz with ⟨a, ha, rfl⟩
    obtain ⟨j, hj, haj⟩ := Finset.mem_biUnion.mp ha
    refine ⟨(j : ℤ), ?_, inBand_of_mem_stratum haj⟩
    have hj' := Finset.mem_range.mp hj
    omega
  have h := pairwise_level_capacity hm hrho0 hrhom hA hB hsum htarget hcap
    hlevelA hlevelB hlevelD
  simpa [A, B, D, card_lowStrata, beta] using h

/-- Concentrated-profile form with `n=|P∩L|` and cap `B_(r+s)`. -/
theorem beta_pairwise_level_capacity_concentrated (S : NS)
    (hconc : S.Pleft = firstLevelPrims S) (hn : 2 ≤ S.Pleft.card)
    (u v r s K : ℕ) (hK : K + 2 = u + v)
    (hu : 0 < beta S u r) (hv : 0 < beta S v s) :
    (∑ j ∈ Finset.range (K + 1), beta S j (r + s)) + beta S u r + beta S v s ≤
      (S.Pleft.card + (r + s) - 2).choose (r + s) + 1 := by
  have hcard := Pleft_card_eq hconc
  have heq : (S.Xlevel 1).card + (r + s) - 1 = S.Pleft.card + (r + s) - 2 := by
    omega
  rw [← heq]
  exact beta_pairwise_level_capacity S u v r s K hK hu hv

/-- The original artificial 3/6-fold pattern cannot occur in an actual project
numerical semigroup. `hlow` says that the entire exact 6-fold set through level
8 is the displayed entry at level 8, as in the artificial table. -/
theorem artificial_three_six_impossible_NS (S : NS)
    (hconc : S.Pleft = firstLevelPrims S) (hn : 2 ≤ S.Pleft.card)
    (hcard3 : beta S 5 3 = (S.Pleft.card + 1).choose 3)
    (hcard6 : beta S 8 6 = (S.Pleft.card + 4).choose 6)
    (hlow : (∑ j ∈ Finset.range 9, beta S j 6) = beta S 8 6) : False := by
  have hu : 0 < beta S 5 3 := by
    rw [hcard3]
    exact Nat.choose_pos (by omega)
  have hv : 0 < beta S 5 3 := hu
  have h := beta_pairwise_level_capacity_concentrated S hconc hn 5 5 3 3 8
    (by omega) hu hv
  norm_num only [Nat.reduceAdd] at h
  have heq : S.Pleft.card + 6 - 2 = S.Pleft.card + 4 := by omega
  rw [heq, hcard3, hlow, hcard6] at h
  have hb : 0 < (S.Pleft.card + 1).choose 3 := Nat.choose_pos (by omega)
  omega

end LevelAdditivityNS

#print axioms LevelAdditivityNS.beta_pairwise_level_capacity
#print axioms LevelAdditivityNS.beta_pairwise_level_capacity_concentrated
#print axioms LevelAdditivityNS.artificial_three_six_impossible_NS
