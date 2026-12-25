import NumericalSemigroup.Q7SmallFeas

open scoped BigOperators
open NumericalSemigroup
open Section5

namespace GeneralProfilesD7
namespace Q7Small
attribute [local irreducible] profList cuOf typeAt numTypes stratumAll repList

noncomputable section

/-- Elements of `stratumAll r` having the type `cu` of block `ti`. -/
def typeFilter (S : NS) (c : Cell) (ti : Fin (numTypes (profList S) c)) : Finset Nat :=
  Finset.filter (fun z => cuOf S (typeAt (profList S) c ti).r z =
      (typeAt (profList S) c ti).cu)
    (stratumAll S (typeAt (profList S) c ti).r)

lemma xCount_xOf_eq (S : NS) (c : Cell) (ti : Fin (numTypes (profList S) c))
    (k : typeLevelFin (profList S) c ti) :
    xCount S c (xOf (profList S) c ti k) =
      ((typeFilter S c ti).filter (fun z =>
        levelOf S z = (typeAt (profList S) c ti).lo + k.val)).card := by
  unfold xCount typeFilter
  rw [Finset.filter_filter]
  rw [xOf_type, xOf_level]

lemma typeFilter_level_mem (S : NS) (hq : S.q = 7) (hp6 : S.p 6 = 0)
    {c : Cell} (hcell : c ∈ cells) (hc : c.Contains S.rho S.mult)
    (ti : Fin (numTypes (profList S) c)) {z : Nat} (hz : z ∈ typeFilter S c ti) :
    (typeAt (profList S) c ti).lo ≤ levelOf S z ∧
      levelOf S z ≤ (typeAt (profList S) c ti).hi := by
  rw [typeFilter, Finset.mem_filter] at hz
  exact level_mem_type_range S hq hp6 hcell hc ti hz.1 hz.2

/-- Generic fiber decomposition of a weighted sum over a finset. -/
lemma sum_fiber_weight {α : Type*} [DecidableEq α] (U : Finset α) (f : α → Nat)
    (lo hi : Nat) (hf : ∀ z ∈ U, lo ≤ f z ∧ f z ≤ hi) (w : Nat → ℚ) :
    (∑ j ∈ Finset.Icc lo hi, w j * ((U.filter (fun z => f z = j)).card : ℚ))
      = ∑ z ∈ U, w (f z) := by
  classical
  have hUeq : (Finset.Icc lo hi).biUnion (fun j => U.filter (fun z => f z = j)) = U := by
    ext z
    constructor
    · intro hz
      rcases Finset.mem_biUnion.mp hz with ⟨j, hj, hzj⟩
      exact (Finset.mem_filter.mp hzj).1
    · intro hz
      have hb := hf z hz
      exact Finset.mem_biUnion.mpr ⟨f z, Finset.mem_Icc.mpr hb,
        Finset.mem_filter.mpr ⟨hz, rfl⟩⟩
  have hpw : (↑(Finset.Icc lo hi) : Set Nat).PairwiseDisjoint
      (fun j => U.filter (fun z => f z = j)) := by
    intro i hi' j hj' hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro z hzi hzj
    rw [Finset.mem_filter] at hzi hzj
    exact hij (hzi.2.symm.trans hzj.2)
  have hinner : ∀ j ∈ Finset.Icc lo hi,
      w j * ((U.filter (fun z => f z = j)).card : ℚ) =
        ∑ z ∈ U.filter (fun z => f z = j), w (f z) := by
    intro j hj
    have hcongr : (∑ z ∈ U.filter (fun z => f z = j), w (f z)) =
        ∑ z ∈ U.filter (fun z => f z = j), w j := by
      apply Finset.sum_congr rfl
      intro z hz
      rw [(Finset.mem_filter.mp hz).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    ring
  calc
    (∑ j ∈ Finset.Icc lo hi, w j * ((U.filter (fun z => f z = j)).card : ℚ))
        = ∑ j ∈ Finset.Icc lo hi,
            ∑ z ∈ U.filter (fun z => f z = j), w (f z) :=
          Finset.sum_congr rfl hinner
    _ = ∑ z ∈ U, w (f z) := by
          conv_rhs => rw [← hUeq]
          exact (Finset.sum_biUnion hpw).symm

lemma sum_typeLevel_weight (S : NS) (hq : S.q = 7) (hp6 : S.p 6 = 0)
    {c : Cell} (hcell : c ∈ cells) (hc : c.Contains S.rho S.mult)
    (ti : Fin (numTypes (profList S) c)) (w : Nat → ℚ) :
    (∑ k : typeLevelFin (profList S) c ti,
        w ((typeAt (profList S) c ti).lo + k.val) * xVal S c (xOf (profList S) c ti k))
      = ∑ z ∈ typeFilter S c ti, w (levelOf S z) := by
  classical
  let t := typeAt (profList S) c ti
  let f : Nat → ℚ := fun j =>
    w j * (((typeFilter S c ti).filter (fun z => levelOf S z = j)).card : ℚ)
  have hterm : ∀ k : typeLevelFin (profList S) c ti,
      w (t.lo + k.val) * xVal S c (xOf (profList S) c ti k) = f (t.lo + k.val) := by
    intro k
    unfold xVal
    rw [xCount_xOf_eq S c ti k]
  have hIco : (∑ k : typeLevelFin (profList S) c ti, f (t.lo + k.val)) =
      ∑ j ∈ Finset.Ico t.lo (t.hi + 1), f j := by
    rw [Fin.sum_univ_eq_sum_range (fun x => f (t.lo + x)) (t.hi + 1 - t.lo)]
    exact (Finset.sum_Ico_eq_sum_range f t.lo (t.hi + 1)).symm
  have hIcc : Finset.Ico t.lo (t.hi + 1) = Finset.Icc t.lo t.hi := by
    ext j; simp [Finset.mem_Ico, Finset.mem_Icc]
  have hgen := sum_fiber_weight (typeFilter S c ti) (levelOf S) t.lo t.hi
    (fun z hz => typeFilter_level_mem S hq hp6 hcell hc ti hz) w
  rw [hIcc] at hIco
  rw [show (∑ k : typeLevelFin (profList S) c ti,
        w (t.lo + k.val) * xVal S c (xOf (profList S) c ti k))
      = ∑ k : typeLevelFin (profList S) c ti, f (t.lo + k.val) from
        Finset.sum_congr rfl (fun k hk => hterm k)]
  rw [hIco]
  exact hgen

lemma sum_xVal_weight (S : NS) (hq : S.q = 7) (hp6 : S.p 6 = 0)
    {c : Cell} (hcell : c ∈ cells) (hc : c.Contains S.rho S.mult)
    (wt : Fin (numTypes (profList S) c) → Nat → ℚ) :
    (∑ x : XVar (profList S) c, wt x.val.1 (xLevel (profList S) c x) * xVal S c x)
      = ∑ ti : Fin (numTypes (profList S) c),
          ∑ z ∈ typeFilter S c ti, wt ti (levelOf S z) := by
  rw [sum_xVar_eq (profList S) c
    (fun x => wt x.val.1 (xLevel (profList S) c x) * xVal S c x)]
  apply Finset.sum_congr rfl
  intro ti hti
  exact sum_typeLevel_weight S hq hp6 hcell hc ti (wt ti)

end

end Q7Small
end GeneralProfilesD7
