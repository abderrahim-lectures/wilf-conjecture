import NumericalSemigroup.Paper6Constraints

/-!
# Paper 6, Section 6: `lem:sc` (scaling inequality)

This file proves Lemma `lem:sc` at arbitrary depth, in the generalized form
assuming only `1 ≤ r` (the second part of the paper is the case `r = 1`,
`h = 0`).
-/

open scoped BigOperators
open NumericalSemigroup Section5 Depth5Gen Depth5Bands
open NumericalSemigroup.GeneralProfileBands
open NumericalSemigroup.Paper6Constraints

namespace NumericalSemigroup.Paper6Constraints

noncomputable section

/-- Every element of `B = Pleft \ {m}` is at least `m+1`. -/
lemma Bset_ge_succ {S : NS} {x : ℕ} (hx : x ∈ Bset S) : S.mult + 1 ≤ x := by
  simp only [Bset, Finset.mem_erase] at hx
  have hge : S.mult ≤ x := Pleft_ge_mult S x hx.2
  omega

/-- A sum of `h` elements each at least `m` is at least `h * m`. -/
lemma symSum_ge_card_mul_add {m : ℕ} :
    ∀ {h : ℕ} (Q : Sym ℕ h), (∀ a ∈ Q, m ≤ a) → h * m ≤ symSum Q := by
  intro h
  induction h with
  | zero =>
      intro Q _
      simp [symSum]
  | succ n ih =>
      intro Q hQ
      obtain ⟨a, Q', rfl⟩ := Q.exists_eq_cons_of_succ
      have ha : m ≤ a := hQ a (by simp)
      have hQ' : ∀ b ∈ Q', m ≤ b := by
        intro b hb
        exact hQ b (by simp [hb])
      have hrec := ih Q' hQ'
      unfold symSum at hrec ⊢
      rw [Sym.coe_cons, Multiset.sum_cons]
      rw [Nat.succ_mul]
      omega

/-- For an Apéry element of level `j ≤ q`, `x + ρ < (q+1) m`. -/
lemma Xlevel_add_rho_lt {S : NS} {j x : ℕ} (hx : x ∈ S.Xlevel j) (hjq : j ≤ S.q) :
    (x : ℤ) + (S.rho : ℤ) < ((S.q + 1 : ℕ) : ℤ) * (S.mult : ℤ) := by
  have hup := Xlevel_lt_upper hx
  have hmul : (j + 1) * S.mult ≤ (S.q + 1) * S.mult :=
    Nat.mul_le_mul_right S.mult (by omega)
  have hsub : (j + 1) * S.mult - S.rho ≤ (S.q + 1) * S.mult - S.rho :=
    Nat.sub_le_sub_right hmul S.rho
  have hlt : x < (S.q + 1) * S.mult - S.rho := lt_of_lt_of_le hup hsub
  have hρle : S.rho ≤ (S.q + 1) * S.mult := by
    have h1 : S.mult ≤ (S.q + 1) * S.mult := by
      have := Nat.mul_le_mul_right S.mult (show 1 ≤ S.q + 1 by omega)
      simpa using this
    have hρ := S.rho_lt_mult
    exact le_trans (le_of_lt hρ) h1
  have h1 : x + S.rho < ((S.q + 1) * S.mult - S.rho) + S.rho :=
    Nat.add_lt_add_right hlt _
  rw [Nat.sub_add_cancel hρle] at h1
  exact_mod_cast h1

/-- Strata of different exact lengths are disjoint. -/
lemma stratumA_disjoint_exact_length {S : NS} {j t r s : ℕ} (hrs : r < s) :
    Disjoint (stratumA S j r) (stratumA S t s) := by
  rw [Finset.disjoint_left]
  intro x hxr hxs
  rcases mem_gStratum.mp hxr with ⟨-, hxexact, -⟩
  rcases mem_gStratum.mp hxs with ⟨-, -, hs0 | hshort⟩
  · omega
  · apply hshort
    rw [mem_sumLe]
    exact ⟨r, by omega, hxexact⟩

/-- Paper 6, Lemma `lem:sc` (scaling), generalized first part with `1 ≤ r`. -/
theorem lem_sc_part (S : NS) {r u k h : ℕ}
    (hr : 1 ≤ r) (hru : r ≤ u) (huq : u ≤ S.q)
    (hk : 1 ≤ k) (hsq : k * r + h ≤ S.q)
    (hbig : S.q < k * u + h - k + 1) :
    betaA S u r + gT S (k * r + h) ≤ BandCount S (k * r + h) := by
  classical
  have hu1 : 1 ≤ u := le_trans hr hru
  have hq : 2 ≤ S.q := by
    by_contra hlt
    have hqpos := S.q_pos
    have hqeq : S.q = 1 := by omega
    have hu_eq : u = 1 := by omega
    have hbig' : 1 < k * 1 + h - k + 1 := by
      simpa [hqeq, hu_eq] using hbig
    simp only [mul_one] at hbig'
    have hh1 : 1 ≤ h := by omega
    have hkr1 : 1 ≤ k * r := le_trans hr (Nat.le_mul_of_pos_left r (by omega))
    omega
  have hs : 1 ≤ k * r + h := by
    have hrk : 1 ≤ k * r := by
      have h1 : r ≤ k * r := Nat.le_mul_of_pos_left r (by omega)
      omega
    omega
  let s : ℕ := k * r + h
  let A : Finset ℕ := stratumA S u r
  let Tset : Finset ℕ := (Finset.Icc s S.q).biUnion (fun j => stratumA S j s)
  have hcardT : Tset.card = gT S s := by
    change ((Finset.Icc s S.q).biUnion (fun j => stratumA S j s)).card = gT S s
    rw [Finset.card_biUnion (by
      intro i hi j hj hij
      exact gStratum_disjoint_level hij)]
    rfl
  by_cases hAempty : A = ∅
  · have hbeta : betaA S u r = 0 := by
      change A.card = 0
      rw [hAempty]
      simp
    rw [hbeta, zero_add]
    dsimp [s] at hcardT ⊢
    exact gT_le_BandCount S hq hs
  · -- main case
    have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAempty
    have hsr : r < s := by
      dsimp [s]
      by_cases hk1 : k = 1
      · subst hk1
        have hh1 : 1 ≤ h := by
          by_contra h0
          have hh0 : h = 0 := by omega
          subst hh0
          simp at hbig
          omega
        omega
      · have hk2 : 2 ≤ k := by omega
        have h2r : 2 * r ≤ k * r := Nat.mul_le_mul_right r hk2
        omega
    have hdisjDom : Disjoint A Tset := by
      rw [Finset.disjoint_left]
      intro x hxA hxT
      rw [Finset.mem_biUnion] at hxT
      rcases hxT with ⟨j, hj, hxj⟩
      exact (Finset.disjoint_left.mp
        (stratumA_disjoint_exact_length (S := S) (j := u) (t := j)
          (r := r) (s := s) hsr)) hxA hxj
    have hTsub : ∀ w ∈ Tset, w ∈ sumExact (Bset S) s := by
      intro w hw
      rw [Finset.mem_biUnion] at hw
      rcases hw with ⟨j, -, hwj⟩
      exact stratumA_mem_sumExact_Bset hs hwj
    -- nonemptiness of `B`
    have hBne : (Bset S).Nonempty := by
      rcases hAne with ⟨z, hz⟩
      have hzsum := stratumA_mem_sumExact_Bset hr hz
      rcases exists_sym_rep hzsum with ⟨μ, hμ, -⟩
      have hμcard : (μ : Multiset ℕ).card = r := Sym.card_coe
      have hpos : 0 < (μ : Multiset ℕ).card := by omega
      rcases Multiset.card_pos_iff_exists_mem.mp hpos with ⟨a, ha⟩
      exact ⟨a, (Finset.mem_sym_iff.mp hμ) a ha⟩
    -- default multisets
    have hdefRex : ∃ μ : Sym ℕ r, True := by
      rcases hBne.sym r with ⟨μ, -⟩
      exact ⟨μ, trivial⟩
    let defaultR : Sym ℕ r := Classical.choose hdefRex
    have hdefSex : ∃ μ : Sym ℕ s, True := by
      rcases hBne.sym s with ⟨μ, -⟩
      exact ⟨μ, trivial⟩
    let defaultS : Sym ℕ s := Classical.choose hdefSex
    -- chosen `h`-multiset `Q`
    have hQex : ∃ μ : Sym ℕ h, μ ∈ (Bset S).sym h := by
      rcases hBne.sym h with ⟨μ, hμ⟩
      exact ⟨μ, hμ⟩
    let Q : Sym ℕ h := Classical.choose hQex
    have hQmem : Q ∈ (Bset S).sym h := Classical.choose_spec hQex
    have hQsum : ∀ a ∈ Q, S.mult + 1 ≤ a := by
      intro a ha
      exact Bset_ge_succ ((Finset.mem_sym_iff.mp hQmem) a ha)
    have hQlower : (h : ℤ) * ((S.mult : ℤ) + 1) ≤ (symSum Q : ℤ) := by
      have := symSum_ge_card_mul_add Q hQsum
      exact_mod_cast this
    -- choice of representing multiset for `z ∈ A`
    let μOf : ℕ → Sym ℕ r := fun z =>
      if hz : z ∈ A then
        Classical.choose (exists_sym_rep (stratumA_mem_sumExact_Bset hr hz))
      else defaultR
    have hμOf_mem : ∀ z ∈ A, μOf z ∈ (Bset S).sym r := by
      intro z hz
      simp only [μOf, dif_pos hz]
      exact (Classical.choose_spec (exists_sym_rep
        (stratumA_mem_sumExact_Bset hr hz))).1
    have hμOf_sum : ∀ z ∈ A, symSum (μOf z) = z := by
      intro z hz
      simp only [μOf, dif_pos hz]
      exact (Classical.choose_spec (exists_sym_rep
        (stratumA_mem_sumExact_Bset hr hz))).2
    -- multiset `k • μ + Q` and its symmetric-power wrapper
    let Mfun : ℕ → Multiset ℕ := fun z =>
      k • (μOf z : Multiset ℕ) + (Q : Multiset ℕ)
    have hMcard : ∀ z, (Mfun z).card = s := by
      intro z
      dsimp [Mfun, s]
      rw [Multiset.card_add, Multiset.card_nsmul]
      simp [Sym.card_coe]
    let FA : ℕ → Sym ℕ s := fun z => ⟨Mfun z, hMcard z⟩
    have hFA_mem : ∀ z ∈ A, FA z ∈ (Bset S).sym s := by
      intro z hz
      rw [Finset.mem_sym_iff]
      intro a ha
      have ha' : a ∈ Mfun z := by simpa [FA] using ha
      rw [Multiset.mem_add] at ha'
      rcases ha' with ha' | ha'
      · rw [Multiset.mem_nsmul] at ha'
        exact (Finset.mem_sym_iff.mp (hμOf_mem z hz)) a ha'.2
      · exact (Finset.mem_sym_iff.mp hQmem) a ha'
    have hFA_sum : ∀ z ∈ A, symSum (FA z) = k * z + symSum Q := by
      intro z hz
      have h1 : symSum (μOf z) = z := hμOf_sum z hz
      change (Mfun z).sum = k * z + (Q : Multiset ℕ).sum
      dsimp [Mfun]
      rw [Multiset.sum_add, Multiset.sum_nsmul]
      change k • (symSum (μOf z)) + (Q : Multiset ℕ).sum =
        k * z + (Q : Multiset ℕ).sum
      rw [h1, nsmul_eq_mul]
      simp
    -- choice of representing multiset for `w ∈ Tset`
    let FT : ℕ → Sym ℕ s := fun w =>
      if hw : w ∈ Tset then
        Classical.choose (exists_sym_rep (hTsub w hw))
      else defaultS
    have hFT_mem : ∀ w ∈ Tset, FT w ∈ (Bset S).sym s := by
      intro w hw
      simp only [FT, dif_pos hw]
      exact (Classical.choose_spec (exists_sym_rep (hTsub w hw))).1
    have hFT_sum : ∀ w ∈ Tset, symSum (FT w) = w := by
      intro w hw
      simp only [FT, dif_pos hw]
      exact (Classical.choose_spec (exists_sym_rep (hTsub w hw))).2
    -- combined map on `A ∪ Tset`
    let F : ℕ → Sym ℕ s := fun x =>
      if hx : x ∈ A then FA x
      else if hxT : x ∈ Tset then FT x
      else defaultS
    have hF_A : ∀ x ∈ A, F x = FA x := by
      intro x hx
      simp only [F, dif_pos hx]
    have hF_T : ∀ x ∈ Tset, F x = FT x := by
      intro x hx
      have hxnotA : x ∉ A := fun hxA => (Finset.disjoint_left.mp hdisjDom hxA) hx
      simp only [F, dif_neg hxnotA, dif_pos hx]
    -- integer lower bound for the image of an `A`-element
    have hbigz : ((S.q : ℤ)) + 1 ≤
        (k : ℤ) * (u : ℤ) + (h : ℤ) - (k : ℤ) + 1 := by
      have hk_le : k ≤ k * u + h := by
        have h1 : k * 1 ≤ k * u := Nat.mul_le_mul_left k hu1
        have h2 : k ≤ k * u := by simpa using h1
        omega
      have hsubcast : ((k * u + h - k + 1 : ℕ) : ℤ) =
          (k : ℤ) * (u : ℤ) + (h : ℤ) - (k : ℤ) + 1 := by
        rw [Nat.cast_add, Nat.cast_sub hk_le]
        push_cast
        ring
      have h1 : ((S.q : ℤ)) < ((k * u + h - k + 1 : ℕ) : ℤ) := by
        exact_mod_cast hbig
      rw [hsubcast] at h1
      omega
    have hAbound : ∀ z ∈ A, ((S.q : ℤ) + 1) * (S.mult : ℤ) ≤
        (k : ℤ) * (z : ℤ) + (symSum Q : ℤ) + (S.rho : ℤ) := by
      intro z hz
      have hzlev := (inLevel_iff_add (S := S) hu1).1 (stratumA_inLevel hz)
      have hzlow : (u : ℤ) * (S.mult : ℤ) ≤ (z : ℤ) + (S.rho : ℤ) := by
        exact_mod_cast hzlev.1
      have hm0 : (0 : ℤ) ≤ (S.mult : ℤ) := by exact_mod_cast Nat.zero_le _
      have hk0 : (0 : ℤ) ≤ (k : ℤ) := by exact_mod_cast Nat.zero_le k
      have hk1z : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
      have hρle : (S.rho : ℤ) ≤ (S.mult : ℤ) - 1 := by
        have := S.rho_lt_mult
        omega
      nlinarith only [hzlow, hQlower, hbigz, hk0, hk1z, hm0, hρle]
    -- injectivity of `F` on `A ∪ Tset`
    have hFinj : Set.InjOn F ↑(A ∪ Tset) := by
      intro x hx y hy hxy
      change x ∈ A ∪ Tset at hx
      change y ∈ A ∪ Tset at hy
      rw [Finset.mem_union] at hx hy
      rcases hx with hxA | hxT
      · rcases hy with hyA | hyT
        · -- both in `A`
          rw [hF_A x hxA, hF_A y hyA] at hxy
          have hsumeq : symSum (FA x) = symSum (FA y) := by rw [hxy]
          rw [hFA_sum x hxA, hFA_sum y hyA] at hsumeq
          have hcancel : k * x = k * y := by omega
          exact Nat.mul_left_cancel (by omega : 0 < k) hcancel
        · -- x in `A`, y in `Tset`
          exfalso
          rw [hF_A x hxA, hF_T y hyT] at hxy
          have hsumeq : symSum (FA x) = symSum (FT y) := by rw [hxy]
          rw [hFA_sum x hxA, hFT_sum y hyT] at hsumeq
          -- `y = k*x + symSum Q`
          have hy_eq : y = k * x + symSum Q := hsumeq.symm
          rw [Finset.mem_biUnion] at hyT
          rcases hyT with ⟨j, hj, hyj⟩
          rcases Finset.mem_Icc.mp hj with ⟨hjs, hjq⟩
          have hyX : y ∈ S.Xlevel j := stratumA_subset_Xlevel hyj
          have hyup : (y : ℤ) + (S.rho : ℤ) <
              ((S.q + 1 : ℕ) : ℤ) * (S.mult : ℤ) :=
            Xlevel_add_rho_lt hyX hjq
          push_cast at hyup
          have hlow := hAbound x hxA
          have hyz : (y : ℤ) = (k : ℤ) * (x : ℤ) + (symSum Q : ℤ) := by
            rw [hy_eq]; push_cast; rfl
          linarith
      · rcases hy with hyA | hyT
        · -- x in `Tset`, y in `A`
          exfalso
          rw [hF_T x hxT, hF_A y hyA] at hxy
          have hsumeq : symSum (FT x) = symSum (FA y) := by rw [hxy]
          rw [hFT_sum x hxT, hFA_sum y hyA] at hsumeq
          have hx_eq : x = k * y + symSum Q := hsumeq
          rw [Finset.mem_biUnion] at hxT
          rcases hxT with ⟨j, hj, hxj⟩
          rcases Finset.mem_Icc.mp hj with ⟨hjs, hjq⟩
          have hxX : x ∈ S.Xlevel j := stratumA_subset_Xlevel hxj
          have hxup : (x : ℤ) + (S.rho : ℤ) <
              ((S.q + 1 : ℕ) : ℤ) * (S.mult : ℤ) :=
            Xlevel_add_rho_lt hxX hjq
          push_cast at hxup
          have hlow := hAbound y hyA
          have hxz : (x : ℤ) = (k : ℤ) * (y : ℤ) + (symSum Q : ℤ) := by
            rw [hx_eq]; push_cast; rfl
          linarith
        · -- both in `Tset`
          rw [hF_T x hxT, hF_T y hyT] at hxy
          have hsumeq : symSum (FT x) = symSum (FT y) := by rw [hxy]
          rw [hFT_sum x hxT, hFT_sum y hyT] at hsumeq
          exact hsumeq
    have hFmem : Set.MapsTo F ↑(A ∪ Tset) ↑((Bset S).sym s) := by
      intro x hx
      change x ∈ A ∪ Tset at hx
      rw [Finset.mem_union] at hx
      rcases hx with hxA | hxT
      · rw [hF_A x hxA]
        exact hFA_mem x hxA
      · rw [hF_T x hxT]
        exact hFT_mem x hxT
    have hcard_le : (A ∪ Tset).card ≤ ((Bset S).sym s).card :=
      Finset.card_le_card_of_injOn F hFmem hFinj
    have hcard_union : (A ∪ Tset).card = A.card + Tset.card :=
      Finset.card_union_of_disjoint hdisjDom
    have hcard_sym : ((Bset S).sym s).card = BandCount S s :=
      card_sym_Bset (S := S) hq s
    have hfinal : A.card + Tset.card ≤ BandCount S s := by
      rw [← hcard_union, ← hcard_sym]
      exact hcard_le
    change A.card + gT S s ≤ BandCount S s
    rw [← hcardT]
    exact hfinal

/-- Paper 6, Lemma `lem:sc` (scaling inequality). -/
theorem lem_sc (S : NS) {r u k h : ℕ}
    (hr : 2 ≤ r) (hru : r ≤ u) (huq : u ≤ S.q)
    (hk : 1 ≤ k) (hsq : k * r + h ≤ S.q)
    (hbig : S.q < k * u + h - k + 1) :
    (betaA S u r + gT S (k * r + h) ≤ BandCount S (k * r + h)) ∧
    (∀ u' k', 1 ≤ k' → k' ≤ S.q → 1 ≤ u' → u' ≤ S.q →
      S.q < k' * u' - k' + 1 → 0 < betaA S u' 1 →
        betaA S u' 1 + gT S k' ≤ BandCount S k') := by
  constructor
  · exact lem_sc_part S (by omega) hru huq hk hsq hbig
  · intro u' k' hk'1 hk'q hu'1 hu'q hbig' hγ
    have hpart := lem_sc_part S (r := 1) (u := u') (k := k') (h := 0)
      (by norm_num) hu'1 hu'q hk'1 (by simpa using hk'q) (by simpa using hbig')
    simpa using hpart

end

end NumericalSemigroup.Paper6Constraints
