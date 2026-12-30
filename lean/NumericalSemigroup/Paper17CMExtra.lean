import NumericalSemigroup.Paper17CMFamily
import NumericalSemigroup.Paper17Cone

/-!
# Paper 17: completing the Cohen--Macaulay family `S_d`

This module bridges the family's list-based order `cmOrd` with the project
`ord`, proves `thm:cmfamilycm` via the general tangent-cone criterion, and
deduces `cor:cmrefute`.
-/

open scoped BigOperators
open NumericalSemigroup
open NumericalSemigroup.Paper17
open NumericalSemigroup.Section5
open NumericalSemigroup.Paper17CMFamily

namespace NumericalSemigroup
namespace Paper17CMExtra

noncomputable section

attribute [local instance] Classical.propDecidable

/-- The exact-sum characterization and list factorizations of primitives agree. -/
lemma mem_sumExact_primitives_iff_list (S : NS) (s k : ℕ) :
    s ∈ sumExact S.primitives k ↔ ∃ l : List ℕ, l.length = k ∧ Factorizes S s l := by
  classical
  constructor
  · intro h
    induction k generalizing s with
    | zero =>
        rw [mem_sumExact_zero] at h
        subst s
        refine ⟨[], by simp, ?_⟩
        simp [Factorizes]
    | succ k ih =>
        rw [mem_sumExact_succ] at h
        rcases h with ⟨x, hx, a, ha, rfl⟩
        rcases ih x hx with ⟨l, hlen, hfac⟩
        refine ⟨l ++ [a], by simp [hlen], ?_⟩
        constructor
        · intro b hb
          rcases List.mem_append.mp hb with hb | hb
          · exact hfac.1 b hb
          · have hba : b = a := by simpa using hb
            subst hba
            exact (S.mem_primitives).mp ha
        · simp [hfac.2]
  · rintro ⟨l, hk, hfac⟩
    subst hk
    induction l generalizing s with
    | nil =>
        have hs0 : s = 0 := by simpa using hfac.2.symm
        subst hs0
        exact mem_sumExact_zero.mpr rfl
    | cons a t ih =>
        have hat : a + t.sum = s := hfac.2
        have htprim : ∀ b ∈ t, S.IsPrimitive b := by
          intro b hb
          exact hfac.1 b (by simp [hb])
        have htfac : Factorizes S t.sum t := ⟨htprim, rfl⟩
        have ht : t.sum ∈ sumExact S.primitives t.length := ih t.sum htfac
        have haP : a ∈ S.primitives := (S.mem_primitives).mpr (hfac.1 a (by simp))
        have ha1 : a ∈ sumExact S.primitives 1 := by
          rw [mem_sumExact_one]
          exact haP
        have hadd : t.sum + a ∈ sumExact S.primitives (t.length + 1) :=
          sumExact_add_mem ht ha1
        have hsum : t.sum + a = s := by omega
        simpa [hsum] using hadd

/-- The family order `cmOrd` is the project order `ord`. -/
lemma cmOrd_eq_ord (S : NS) (s : ℕ) : cmOrd S s = ord S s := by
  classical
  by_cases hs : s ∈ S
  · apply le_antisymm
    · have hfac := cmOrd_spec hs
      rcases (mem_sumExact_primitives_iff_list S s (cmOrd S s)).mp hfac with ⟨l, hlen, hf⟩
      have hle := length_le_ord S hf
      rwa [hlen] at hle
    · by_cases hpos : 0 < ord S s
      · rcases ord_pos_exists_factorization S hpos with ⟨l, hlen, hf⟩
        have hsum : s ∈ sumExact S.primitives l.length :=
          (mem_sumExact_primitives_iff_list S s l.length).mpr ⟨l, rfl, hf⟩
        have hsum' : s ∈ sumExact S.primitives (ord S s) := by
          rwa [← hlen]
        exact cm_le_ord_of_factorization hsum'
      · have hzero : ord S s = 0 := Nat.eq_zero_of_not_pos hpos
        rw [hzero]
        exact Nat.zero_le _
  · rw [ord_eq_zero_of_not_mem S hs, cmOrd_of_not_mem hs]

/-- **`thm:cmfamilycm` (Cohen--Macaulay part)**: the tangent cone of `S_d` is CM. -/
theorem cmFamily_isCM (d : ℕ) (hd : 2 ≤ d) :
    Paper17.IsCMTangent (cmFamily d hd) := by
  classical
  rw [Paper17.thm_cmcriterion]
  intro w hw k
  set S := cmFamily d hd
  have hm : S.mult = 14 := cmFamily_mult hd
  have hwS : w ∈ S := ((S.mem_apery).mp hw).1
  have hmul : k * S.mult = k * 14 := by rw [hm]
  have hmem : w + k * 14 ∈ S := by
    rw [← hmul]
    exact S.add_mem hwS (by
      have := S.mul_mult_mem k
      simpa [Nat.mul_comm] using this)
  have hF1 : (cmOrd S w : ℤ) = cmF d w := cmOrd_eq_cmF hd hwS
  have hF2 : (cmOrd S (w + k * 14) : ℤ) = cmF d (w + k * 14) :=
    cmOrd_eq_cmF hd hmem
  have hInt : (cmOrd S (w + k * 14) : ℤ) = (cmOrd S w : ℤ) + (k : ℤ) := by
    rw [hF2, hF1, cmF_add_mul_fourteen]
  have hNat : cmOrd S (w + k * 14) = cmOrd S w + k := by
    exact_mod_cast hInt
  rw [hmul]
  rw [← cmOrd_eq_ord S (w + k * 14), ← cmOrd_eq_ord S w, hNat]

/-- **`cor:cmrefute`**: the semigroup `S_2 = <14,36,37> ∪ [98,∞)` is a
Cohen--Macaulay counterexample to `CM ⇒ W_0 ≥ 0`. -/
theorem cor_cmrefute :
    ∃ S : NS, Paper17.IsCMTangent S ∧ S.W0 < 0 ∧ S.W0 = -1 ∧ S.W = 63 := by
  refine ⟨cmFamily 2 (by norm_num), cmFamily_isCM 2 (by norm_num), ?_⟩
  have hW := cmFamily_W0_W (d := 2) (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [hW.1]; norm_num
  · exact hW.1
  · rw [hW.2]; norm_num

/-- The actual `h`-increments of the family are the four order counts. -/
lemma cmFamily_hIncrement (d : ℕ) (hd : 2 ≤ d) (i : ℕ) :
    Paper17.hIncrement (cmFamily d hd) i =
      ((Finset.range 14).filter (fun r => cmBaseOrder r = i)).card := by
  classical
  unfold Paper17.hIncrement
  rw [AperyCertificate.apery_eq_image (cmFamily_aperyTable hd)]
  have hrange : Finset.range (cmFamily d hd).mult = Finset.range 14 := by
    rw [cmFamily_mult hd]
  rw [hrange, Finset.filter_image]
  have hinj : Set.InjOn (cmW d) ↑(Finset.range 14) := by
    intro a ha b hb hab
    exact AperyCertificate.table_injOn (cmFamily_aperyTable hd)
      (show a ∈ Set.Iio (cmFamily d hd).mult from by
        rw [cmFamily_mult hd]; simpa using ha)
      (show b ∈ Set.Iio (cmFamily d hd).mult from by
        rw [cmFamily_mult hd]; simpa using hb) hab
  rw [Finset.card_image_of_injOn]
  · congr 1
    ext r
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hr, hord⟩
      exact ⟨hr, by
        rw [← cmOrd_eq_ord, cmOrd_aperyTable hd hr] at hord
        exact_mod_cast hord⟩
    · rintro ⟨hr, hbase⟩
      refine ⟨hr, ?_⟩
      rw [← cmOrd_eq_ord, cmOrd_aperyTable hd hr]
      exact_mod_cast hbase
  · intro a ha b hb hab
    exact hinj (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hab

/-- **`thm:cmfamilycm`**: the tangent cone of `S_d` is Cohen--Macaulay with
`h`-vector `(1,6,3,4)`. -/
theorem thm_cmfamilycm (d : ℕ) (hd : 2 ≤ d) :
    Paper17.IsCMTangent (cmFamily d hd) ∧
    cmHVector = [1, 6, 3, 4] ∧
    Paper17.hIncrement (cmFamily d hd) 0 = 1 ∧
    Paper17.hIncrement (cmFamily d hd) 1 = 6 ∧
    Paper17.hIncrement (cmFamily d hd) 2 = 3 ∧
    Paper17.hIncrement (cmFamily d hd) 3 = 4 := by
  have hlist := cmHVector_eq
  have h0 := cmFamily_hIncrement d hd 0
  have h1 := cmFamily_hIncrement d hd 1
  have h2 := cmFamily_hIncrement d hd 2
  have h3 := cmFamily_hIncrement d hd 3
  have hvec : cmHVector = [Paper17.hIncrement (cmFamily d hd) 0,
      Paper17.hIncrement (cmFamily d hd) 1,
      Paper17.hIncrement (cmFamily d hd) 2,
      Paper17.hIncrement (cmFamily d hd) 3] := by
    unfold cmHVector
    rw [← h0, ← h1, ← h2, ← h3]
  rw [hvec] at hlist
  simp only [List.cons.injEq, and_true] at hlist
  rcases hlist with ⟨e0, e1, e2, e3⟩
  exact ⟨cmFamily_isCM d hd, cmHVector_eq, e0, e1, e2, e3⟩

/-- **`lem:cmregular`**: in the constant-term-free graded model, injectivity
of multiplication by `x_m` on every graded piece is the regular-element
criterion. -/
theorem lem_cmregular (S : NS)
    (hreg : ∀ d : ℕ, Function.Injective (Paper17.xmMap S d)) :
    Paper17.IsCMTangent S :=
  hreg

end

end Paper17CMExtra
end NumericalSemigroup
