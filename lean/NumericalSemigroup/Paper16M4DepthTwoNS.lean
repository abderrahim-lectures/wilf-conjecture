import NumericalSemigroup.Paper16M4DepthTwoCore
import NumericalSemigroup.Paper30KunzInvariants

open scoped BigOperators
open NumericalSemigroup
open NumericalSemigroup.Paper30Census
open NumericalSemigroup.Paper30Walls

namespace Paper16

/-- The Kunz list associated with the depth-two dictionary. -/
def kunzList (N ρ : ℕ) (U : Finset ℕ) : List ℕ :=
  List.ofFn (fun i : Fin (N + ρ) => depthTwoX N U (i.1 + 1))

@[simp] lemma kunzList_length (N ρ : ℕ) (U : Finset ℕ) :
    (kunzList N ρ U).length = N + ρ := by simp [kunzList]

lemma nthDef_kunzList (N ρ : ℕ) (U : Finset ℕ) {i : ℕ} (hi : i < N + ρ) :
    nthDef (kunzList N ρ U) i = depthTwoX N U (i + 1) := by
  unfold kunzList
  exact nthDef_ofFn _ (by simpa)

/-- Every dictionary vector is a valid Kunz list, with no genus restriction. -/
theorem isKunzList_depthTwo (N ρ : ℕ) (U : Finset ℕ) (hm : 2 ≤ N + ρ + 1) :
    IsKunzList (N + ρ + 1) (kunzList N ρ U) := by
  refine ⟨hm, by simp, ?_, ?_, ?_⟩
  · intro i hi
    rw [kunzList_length] at hi
    rw [nthDef_kunzList N ρ U hi]
    exact depthTwoX_pos (N := N) U (by omega)
  · intro i j hi hj hij
    have hi' : i < N + ρ := by omega
    have hj' : j < N + ρ := by omega
    have hout : i + j + 1 < N + ρ := by omega
    rw [nthDef_kunzList N ρ U hi', nthDef_kunzList N ρ U hj',
      nthDef_kunzList N ρ U hout]
    have h := depthTwoX_nonwrap N U (m := N + ρ + 1)
      (a := i + 1) (b := j + 1) (by omega) (by omega) (by omega)
    have hidx : i + j + 1 + 1 = (i + 1) + (j + 1) := by omega
    rw [hidx]
    exact h
  · intro i j hi hj hij
    have hi' : i < N + ρ := by omega
    have hj' : j < N + ρ := by omega
    have hout : i + j + 1 - (N + ρ + 1) < N + ρ := by omega
    rw [nthDef_kunzList N ρ U hi', nthDef_kunzList N ρ U hj',
      nthDef_kunzList N ρ U hout]
    have h := depthTwoX_wrap N U (m := N + ρ + 1)
      (a := i + 1) (b := j + 1) (by omega) (by omega) (by omega)
    have hidx : i + j + 1 - (N + ρ + 1) + 1 =
        (i + 1) + (j + 1) - (N + ρ + 1) := by omega
    rw [hidx]
    exact h

/-- The numerical semigroup represented by a dictionary vector. -/
noncomputable def depthTwoNS (N ρ : ℕ) (U : Finset ℕ) (hm : 2 ≤ N + ρ + 1) : NS :=
  nsOfCode (N + ρ + 1) (kunzList N ρ U) (isKunzList_depthTwo N ρ U hm)

lemma depthTwoNS_mult (N ρ : ℕ) (U : Finset ℕ) (hm : 2 ≤ N + ρ + 1) :
    (depthTwoNS N ρ U hm).mult = N + ρ + 1 := by
  exact nsOfCode_mult _ _ _

lemma Xget_kunzList (N ρ : ℕ) (U : Finset ℕ) {r : ℕ}
    (hr : r < N + ρ + 1) :
    Xget (N + ρ + 1) (kunzList N ρ U) r =
      r + (N + ρ + 1) * depthTwoX N U r := by
  unfold Xget
  by_cases hr0 : r = 0
  · simp [hr0]
  · rw [if_neg hr0]
    have hrlt : r - 1 < N + ρ := by omega
    rw [nthDef_kunzList N ρ U hrlt]
    rw [show r - 1 + 1 = r by omega]
    ring

lemma depthTwoNS_aperyRep_of_lt (N ρ : ℕ) (U : Finset ℕ)
    (hm : 2 ≤ N + ρ + 1) {r : ℕ} (hr : r < N + ρ + 1) :
    (depthTwoNS N ρ U hm).aperyRep
      ⟨r, by rw [depthTwoNS_mult]; exact hr⟩ =
      r + (N + ρ + 1) * depthTwoX N U r := by
  let S := depthTwoNS N ρ U hm
  have h := Xget_eq_aperyRep_nsOfCode (N + ρ + 1) (kunzList N ρ U)
    (isKunzList_depthTwo N ρ U hm) hr
  have hrep : S.aperyRep
      ⟨r, by rw [depthTwoNS_mult]; exact hr⟩ =
      Xget (N + ρ + 1) (kunzList N ρ U) r := by
    simpa only [S, depthTwoNS] using h.symm
  rw [hrep]
  exact Xget_kunzList N ρ U hr

lemma depthTwoNS_aperyRep_eq (N ρ : ℕ) (U : Finset ℕ)
    (hm : 2 ≤ N + ρ + 1) (r : Fin (depthTwoNS N ρ U hm).mult) :
    (depthTwoNS N ρ U hm).aperyRep r =
      r.1 + (N + ρ + 1) * depthTwoX N U r.1 := by
  have hrlt : r.1 < N + ρ + 1 :=
    lt_of_lt_of_eq r.2 (depthTwoNS_mult N ρ U hm)
  have hrfin : (⟨r.1, lt_of_lt_of_eq hrlt (depthTwoNS_mult N ρ U hm).symm⟩ :
      Fin (depthTwoNS N ρ U hm).mult) = r := Fin.ext rfl
  rw [← hrfin]
  exact depthTwoNS_aperyRep_of_lt N ρ U hm hrlt

lemma depthTwoNS_aperyRep_le (N ρ : ℕ) (U : Finset ℕ) (hm : 2 ≤ N + ρ + 1)
    (hN : 0 < N) (hNU : N ∉ U) (r : Fin (depthTwoNS N ρ U hm).mult) :
    (depthTwoNS N ρ U hm).aperyRep r ≤ 2 * (N + ρ + 1) + N := by
  have hrlt : r.1 < N + ρ + 1 :=
    lt_of_lt_of_eq r.2 (depthTwoNS_mult N ρ U hm)
  rw [depthTwoNS_aperyRep_of_lt N ρ U hm hrlt]
  by_cases hr0 : r.1 = 0
  · simp [hr0]
  by_cases hr : r.1 ∈ U ∨ N < r.1
  · simp [depthTwoX, hr0, hr]
    omega
  · simp [depthTwoX, hr0, hr]
    have hrN : r.1 ≤ N := by omega
    omega

/-- The conductor of the constructed semigroup is `2m - ρ`. -/
theorem depthTwoNS_conductor (N ρ : ℕ) (U : Finset ℕ) (hm : 2 ≤ N + ρ + 1)
    (hN : 0 < N) (hNU : N ∉ U) :
    (depthTwoNS N ρ U hm).conductor = 2 * (N + ρ + 1) - ρ := by
  let S := depthTwoNS N ρ U hm
  have hmax : S.apery.max' S.apery_nonempty = 2 * (N + ρ + 1) + N := by
    apply le_antisymm
    · apply Finset.max'_le
      intro x hx
      let r : Fin S.mult := ⟨x % S.mult, Nat.mod_lt x S.mult_pos⟩
      have hrep : S.aperyRep r = x := (S.eq_aperyRep_of_mem_apery hx).symm
      rw [← hrep]
      exact depthTwoNS_aperyRep_le N ρ U hm hN hNU r
    · let r : Fin S.mult := ⟨N, by rw [depthTwoNS_mult]; omega⟩
      have hrep : S.aperyRep r = 2 * (N + ρ + 1) + N := by
        have hr : N < N + ρ + 1 := by omega
        rw [depthTwoNS_aperyRep_of_lt N ρ U hm hr]
        simp [r, depthTwoX, show N ≠ 0 by omega, hNU]
        ring
      rw [← hrep]
      exact Finset.le_max' S.apery _ (S.aperyRep_apery r |> S.mem_apery.mpr)
  have hm' : S.mult = N + ρ + 1 := depthTwoNS_mult N ρ U hm
  have hmax' := S.apery_max
  rw [hmax, hm'] at hmax'
  have hc : S.conductor = N + (N + ρ + 1) + 1 := by
    unfold NS.conductor
    omega
  rw [hc]
  omega

lemma mem_depthTwoNS_iff (N ρ : ℕ) (U : Finset ℕ)
    (hm : 2 ≤ N + ρ + 1) (n : ℕ) :
    n ∈ depthTwoNS N ρ U hm ↔
      n % (N + ρ + 1) + (N + ρ + 1) * depthTwoX N U (n % (N + ρ + 1)) ≤ n := by
  change Xget (N + ρ + 1) (kunzList N ρ U) (n % (N + ρ + 1)) ≤ n ↔ _
  rw [Xget_kunzList N ρ U (Nat.mod_lt n (by omega))]

lemma mem_mult_add_depthTwoNS_iff (N ρ : ℕ) (U : Finset ℕ)
    (hm : 2 ≤ N + ρ + 1) {t : ℕ} (ht : t < N + ρ + 1) :
    (N + ρ + 1) + t ∈ depthTwoNS N ρ U hm ↔
      t = 0 ∨ depthTwoX N U t = 1 := by
  rw [mem_depthTwoNS_iff]
  have hmpos : 0 < N + ρ + 1 := by omega
  rw [Nat.add_mod_left, Nat.mod_eq_of_lt ht]
  by_cases ht0 : t = 0
  · simp [ht0]
  have hx := depthTwoX_eq_one_or_two (N := N) U ht0
  simp only [ht0, false_or]
  constructor
  · intro h
    rcases hx with hx1 | hx2
    · exact hx1
    · rw [hx2] at h
      omega
  · intro hx1
    rw [hx1]
    simp only [mul_one]
    omega

theorem depthTwoNS_q (N ρ : ℕ) (U : Finset ℕ) (hm : 2 ≤ N + ρ + 1)
    (hN : 0 < N) (hNU : N ∉ U) : (depthTwoNS N ρ U hm).q = 2 := by
  let S := depthTwoNS N ρ U hm
  have hc := depthTwoNS_conductor N ρ U hm hN hNU
  have hm' := depthTwoNS_mult N ρ U hm
  unfold NS.q
  rw [hc, hm']
  have hsub : 2 * (N + ρ + 1) - ρ + (N + ρ + 1) - 1 =
      2 * (N + ρ + 1) + N := by omega
  rw [hsub]
  apply Nat.div_eq_of_lt_le
  · omega
  · omega

theorem depthTwoNS_rho (N ρ : ℕ) (U : Finset ℕ) (hm : 2 ≤ N + ρ + 1)
    (hN : 0 < N) (hNU : N ∉ U) : (depthTwoNS N ρ U hm).rho = ρ := by
  unfold NS.rho
  rw [depthTwoNS_q N ρ U hm hN hNU, depthTwoNS_mult,
    depthTwoNS_conductor N ρ U hm hN hNU]
  omega

end Paper16
