import NumericalSemigroup.Paper32FamiliesMain

namespace NumericalSemigroup
namespace Paper32Families

open Classical

set_option linter.unusedVariables false

/-! ## Coprime cancellation of modular multiplication -/

lemma mul_mod_inj_of_coprime {m n a b : ℕ} (hcop : m.Coprime n)
    (ha : a < m) (hb : b < m)
    (h : (a * n) % m = (b * n) % m) : a = b := by
  rcases le_total a b with hle | hle
  · have h1 : a * n ≡ b * n [MOD m] := h
    have h2 : m ∣ (b * n) - (a * n) :=
      (Nat.modEq_iff_dvd' (Nat.mul_le_mul_right n hle)).mp h1
    rw [← Nat.sub_mul] at h2
    have hdiv : m ∣ b - a := hcop.dvd_of_dvd_mul_right h2
    by_contra hne
    have hpos : 0 < b - a := by omega
    have := Nat.le_of_dvd hpos hdiv
    omega
  · have h1 : b * n ≡ a * n [MOD m] := h.symm
    have h2 : m ∣ (a * n) - (b * n) :=
      (Nat.modEq_iff_dvd' (Nat.mul_le_mul_right n hle)).mp h1
    rw [← Nat.sub_mul] at h2
    have hdiv : m ∣ a - b := hcop.dvd_of_dvd_mul_right h2
    by_contra hne
    have hpos : 0 < a - b := by omega
    have := Nat.le_of_dvd hpos hdiv
    omega

/-! ## Special semigroups of embedding dimension two are symmetric -/

lemma isSymmetric_of_embeddingDim_two_special (S : NS) (hρ : S.rho = 0)
    (he : S.embeddingDim = 2) : IsSymmetric S := by
  have hm2 : 2 ≤ S.mult := S.mult_ge_two
  have hcard : S.primitives.card = 2 := he
  obtain ⟨a, b, hab, hpr⟩ := Finset.card_eq_two.mp hcard
  have hm_mem : S.mult ∈ S.primitives := S.mult_mem_primitives
  rw [hpr] at hm_mem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm_mem
  obtain ⟨n, hn_ne, hpr'⟩ : ∃ n, n ≠ S.mult ∧ S.primitives = {S.mult, n} := by
    rcases hm_mem with hma | hmb
    · refine ⟨b, ?_, ?_⟩
      · intro hbn
        apply hab
        rw [← hma, hbn]
      · rw [hpr, hma]
    · refine ⟨a, ?_, ?_⟩
      · intro han
        apply hab
        rw [← hmb, han]
      · rw [hpr, hmb, Finset.pair_comm]
  have hnprim : S.IsPrimitive n := by
    have : n ∈ S.primitives := by rw [hpr']; simp
    exact (S.mem_primitives).1 this
  have hnS : n ∈ S := hnprim.1
  have hnpos : 0 < n := hnprim.2.1
  have hmn : S.mult ≤ n := S.mult_le hnS hnpos
  have hn_gt : S.mult < n := lt_of_le_of_ne hmn (Ne.symm hn_ne)
  -- every element of S is a nonnegative combination of m and n
  have hrepr : ∀ x, x ∈ S → ∃ aa bb : ℕ, x = aa * S.mult + bb * n := by
    intro x
    induction x using Nat.strong_induction_on with
    | ind x ih =>
      intro hxS
      by_cases hx0 : x = 0
      · subst x; exact ⟨0, 0, by ring⟩
      · have hxpos : 0 < x := Nat.pos_of_ne_zero hx0
        by_cases hprim : S.IsPrimitive x
        · have hxmem : x ∈ S.primitives := (S.mem_primitives).2 hprim
          rw [hpr'] at hxmem
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxmem
          rcases hxmem with rfl | rfl
          · exact ⟨1, 0, by ring⟩
          · exact ⟨0, 1, by ring⟩
        · have hdecomp : ∃ y z : ℕ, y ∈ S ∧ z ∈ S ∧ 0 < y ∧ 0 < z ∧ x = y + z := by
            by_contra hno
            have hprim' : S.IsPrimitive x := by
              refine ⟨hxS, hxpos, ?_⟩
              intro y z hy hz hypos hzpos hxyz
              exact hno ⟨y, z, hy, hz, hypos, hzpos, hxyz⟩
            exact hprim hprim'
          obtain ⟨y, z, hyS, hzS, hypos, hzpos, hxyz⟩ := hdecomp
          have hyx : y < x := by omega
          have hzx : z < x := by omega
          obtain ⟨ay, byy, hyrep⟩ := ih y hyx hyS
          obtain ⟨az, bz, hzrep⟩ := ih z hzx hzS
          refine ⟨ay + az, byy + bz, ?_⟩
          rw [hxyz, hyrep, hzrep]
          ring
  -- gcd m n = 1
  have hcop : S.mult.Coprime n := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    set d := Nat.gcd S.mult n with hddef
    have hd1 : 1 ≤ d := Nat.gcd_pos_of_pos_left n S.mult_pos
    have hd2 : 2 ≤ d := by omega
    let N := S.conductor * d + 1
    have hNmem : N ∈ S := by
      apply S.mem_of_conductor_le
      have hcon : S.conductor ≤ S.conductor * d := by
        have := Nat.mul_le_mul_left S.conductor hd1
        simpa using this
      omega
    obtain ⟨aa, bb, hNrep⟩ := hrepr N hNmem
    have hdm : d ∣ S.mult := Nat.gcd_dvd_left S.mult n
    have hdn : d ∣ n := Nat.gcd_dvd_right S.mult n
    have hdvdN : d ∣ N := by
      rw [hNrep]
      exact dvd_add (dvd_mul_of_dvd_right hdm aa) (dvd_mul_of_dvd_right hdn bb)
    have hdvdprod : d ∣ S.conductor * d := ⟨S.conductor, by ring⟩
    have hdvd1 : d ∣ 1 := (Nat.dvd_add_iff_right hdvdprod).mpr hdvdN
    have hle := Nat.le_of_dvd (by decide : 0 < 1) hdvd1
    omega
  -- multiples of n in S
  have hn_mul_mem : ∀ c : ℕ, c * n ∈ S := by
    intro c
    induction c with
    | zero => rw [Nat.zero_mul]; show 0 ∈ S.carrier; exact S.zero_mem
    | succ c ih =>
        rw [Nat.succ_mul]
        exact S.add_mem ih hnS
  -- c * n is an Apéry element when 1 <= c < m
  have hcn_apery : ∀ c : ℕ, 1 ≤ c → c ≤ S.mult - 1 → c * n ∈ S.apery := by
    intro c hc1 hc2
    refine (S.mem_apery).2 ⟨hn_mul_mem c, Or.inr ?_⟩
    intro hsubS
    obtain ⟨aa, bb, hrep⟩ := hrepr (c * n - S.mult) hsubS
    have hcge : S.mult ≤ c * n := by
      calc S.mult = S.mult * 1 := by rw [Nat.mul_one]
        _ ≤ S.mult * c := Nat.mul_le_mul_left S.mult hc1
        _ = c * S.mult := Nat.mul_comm _ _
        _ ≤ c * n := Nat.mul_le_mul_left c (le_of_lt hn_gt)
    have heq : c * n = (aa + 1) * S.mult + bb * n := by
      have hcm : c * n - S.mult + S.mult = c * n := Nat.sub_add_cancel hcge
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have hb_lt : bb < c := by
      by_contra hnot
      have hbc : c ≤ bb := by omega
      have hle : c * n ≤ bb * n := Nat.mul_le_mul_right n hbc
      have hpos : 0 < (aa + 1) * S.mult := Nat.mul_pos (by omega) S.mult_pos
      omega
    have hdiff : (c - bb) * n = (aa + 1) * S.mult := by
      have hlebn : bb * n ≤ c * n := Nat.mul_le_mul_right n (le_of_lt hb_lt)
      rw [Nat.sub_mul]
      omega
    have hdvd : S.mult ∣ (c - bb) * n := ⟨aa + 1, by rw [hdiff, Nat.mul_comm]⟩
    have hdvd' : S.mult ∣ c - bb := hcop.dvd_of_dvd_mul_right hdvd
    have hpos : 0 < c - bb := by omega
    have := Nat.le_of_dvd hpos hdvd'
    omega
  -- multiplication-by-n permutes residues 1..m-1
  let f : ℕ → ℕ := fun c => (c * n) % S.mult
  let J : Finset ℕ := Finset.Icc 1 (S.mult - 1)
  have hJcard : J.card = S.mult - 1 := by
    dsimp [J]
    rw [Nat.card_Icc]
    omega
  have hfinj : Set.InjOn f ↑J := by
    intro c1 hc1 c2 hc2 hf
    have hc1I : c1 ∈ Finset.Icc 1 (S.mult - 1) := by simpa [J] using hc1
    have hc2I : c2 ∈ Finset.Icc 1 (S.mult - 1) := by simpa [J] using hc2
    rw [Finset.mem_Icc] at hc1I hc2I
    have h1lt : c1 < S.mult := by omega
    have h2lt : c2 < S.mult := by omega
    exact mul_mod_inj_of_coprime hcop h1lt h2lt hf
  have himgsub : J.image f ⊆ J := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨c, hc, rfl⟩ := hx
    have hcI : c ∈ Finset.Icc 1 (S.mult - 1) := by simpa [J] using hc
    rw [Finset.mem_Icc] at hcI
    have hc1 : 1 ≤ c := hcI.1
    have hc2 : c ≤ S.mult - 1 := hcI.2
    have hfne : f c ≠ 0 := by
      intro hz
      have hmod : (c * n) % S.mult = 0 := hz
      have hdvd : S.mult ∣ c * n := Nat.dvd_of_mod_eq_zero hmod
      have hdvd' : S.mult ∣ c := hcop.dvd_of_dvd_mul_right hdvd
      have := Nat.le_of_dvd (by omega : 0 < c) hdvd'
      omega
    have hflt : f c < S.mult := Nat.mod_lt _ S.mult_pos
    have hfpos : 1 ≤ f c := by omega
    simpa [J] using (show f c ∈ Finset.Icc 1 (S.mult - 1) from by
      rw [Finset.mem_Icc]; omega)
  have himgcard : (J.image f).card = J.card := Finset.card_image_of_injOn hfinj
  have hImgEq : J.image f = J :=
    Finset.eq_of_subset_of_card_le himgsub (by exact le_of_eq himgcard.symm)
  have hsurj : ∀ i, 1 ≤ i → i ≤ S.mult - 1 → ∃ c ∈ J, f c = i := by
    intro i hi1 hi2
    have hiJ : i ∈ J := by
      dsimp [J]; rw [Finset.mem_Icc]; exact ⟨hi1, hi2⟩
    rw [← hImgEq] at hiJ
    obtain ⟨c, hcJ, hfc⟩ := Finset.mem_image.mp hiJ
    exact ⟨c, hcJ, hfc⟩
  -- choice of c_i
  let cfun : ℕ → ℕ := fun i =>
    if h : 1 ≤ i ∧ i ≤ S.mult - 1 then Classical.choose (hsurj i h.1 h.2) else 0
  have cfun_memJ : ∀ i, 1 ≤ i → i ≤ S.mult - 1 → cfun i ∈ J := by
    intro i hi1 hi2
    dsimp [cfun]
    rw [dif_pos ⟨hi1, hi2⟩]
    exact (Classical.choose_spec (hsurj i hi1 hi2)).1
  have cfun_mod : ∀ i, 1 ≤ i → i ≤ S.mult - 1 → (cfun i * n) % S.mult = i := by
    intro i hi1 hi2
    dsimp [cfun]
    rw [dif_pos ⟨hi1, hi2⟩]
    exact (Classical.choose_spec (hsurj i hi1 hi2)).2
  -- Apéry value at residue i is cfun i * n
  have hape_cfun : ∀ i, 1 ≤ i → i ≤ S.mult - 1 →
      ape S i = cfun i * n := by
    intro i hi1 hi2
    have hcJ := cfun_memJ i hi1 hi2
    have hcI : cfun i ∈ Finset.Icc 1 (S.mult - 1) := by simpa [J] using hcJ
    rw [Finset.mem_Icc] at hcI
    have hcnap := hcn_apery (cfun i) hcI.1 hcI.2
    have him : i < S.mult := by omega
    have hmod := cfun_mod i hi1 hi2
    have hrep : cfun i * n = S.aperyRep ⟨i, him⟩ := by
      have h1 := S.eq_aperyRep_of_mem_apery hcnap
      have hidx : (⟨(cfun i * n) % S.mult, Nat.mod_lt _ S.mult_pos⟩ : Fin S.mult) =
          ⟨i, him⟩ := Fin.ext hmod
      rw [hidx] at h1
      exact h1
    rw [ape_eq him]
    exact hrep.symm
  -- the full residue set of c_i is 1..m-1
  have hcfun_inj : Set.InjOn cfun (Finset.Icc 1 (S.mult - 1) : Finset ℕ) := by
    intro i hi j hj hij
    have hiI : i ∈ Finset.Icc 1 (S.mult - 1) := hi
    have hjI : j ∈ Finset.Icc 1 (S.mult - 1) := hj
    rw [Finset.mem_Icc] at hiI hjI
    have hi1 := hiI.1
    have hi2 := hiI.2
    have hj1 := hjI.1
    have hj2 := hjI.2
    have h1 := cfun_mod i hi1 hi2
    have h2 := cfun_mod j hj1 hj2
    rw [← hij] at h2
    exact h1.symm.trans h2
  have hcimgcard : ((Finset.Icc 1 (S.mult - 1)).image cfun).card =
      (Finset.Icc 1 (S.mult - 1)).card :=
    Finset.card_image_of_injOn hcfun_inj
  have hcimgsub : (Finset.Icc 1 (S.mult - 1)).image cfun ⊆ J := by
    intro c hc
    rw [Finset.mem_image] at hc
    obtain ⟨i, hiI, rfl⟩ := hc
    rw [Finset.mem_Icc] at hiI
    exact cfun_memJ i hiI.1 hiI.2
  have hcimgEq : (Finset.Icc 1 (S.mult - 1)).image cfun = J := by
    apply Finset.eq_of_subset_of_card_le hcimgsub
    rw [hcimgcard]
  have hm1_in_img : S.mult - 1 ∈ (Finset.Icc 1 (S.mult - 1)).image cfun := by
    rw [hcimgEq]
    dsimp [J]; rw [Finset.mem_Icc]; omega
  obtain ⟨i0, hi0I, hi0eq⟩ := Finset.mem_image.mp hm1_in_img
  have hi0b := Finset.mem_Icc.mp hi0I
  have hi0_1 : 1 ≤ i0 := hi0b.1
  have hi0_2 : i0 ≤ S.mult - 1 := hi0b.2
  have hi0lt : i0 < S.mult := by omega
  -- largest Apéry value is (m-1) n
  have hape_last := special_ape_last S hρ
  have hape_last_ge : (S.mult - 1) * n ≤ S.frob + S.mult := by
    have h := S.apery_le_frob_add_mult (ape_mem_apery hi0lt)
    have hcf := hape_cfun i0 hi0_1 hi0_2
    rw [hi0eq] at hcf
    rw [hcf] at h
    exact h
  have hape_last_le : S.frob + S.mult ≤ (S.mult - 1) * n := by
    have := hape_cfun (S.mult - 1) (by omega) (by omega)
    rw [hape_last] at this
    have hcJ := cfun_memJ (S.mult - 1) (by omega) (by omega)
    have hcI : cfun (S.mult - 1) ∈ Finset.Icc 1 (S.mult - 1) := by simpa [J] using hcJ
    rw [Finset.mem_Icc] at hcI
    have hmul : cfun (S.mult - 1) * n ≤ (S.mult - 1) * n :=
      Nat.mul_le_mul_right n hcI.2
    rw [this]
    exact hmul
  have htop_eq : S.frob + S.mult = (S.mult - 1) * n := le_antisymm hape_last_le hape_last_ge
  -- c_{m-1} = m-1
  have hctop : cfun (S.mult - 1) = S.mult - 1 := by
    have h := hape_cfun (S.mult - 1) (by omega) (by omega)
    rw [hape_last, htop_eq] at h
    exact (Nat.eq_of_mul_eq_mul_right (by omega : 0 < n) h).symm
  -- symmetry criterion via c_i + c_j = m-1
  have hcrit : ∀ i, 1 ≤ i → i ≤ S.mult - 2 →
      kw S i + kw S (S.mult - 1 - i) = S.q := by
    intro i hi1 hi2
    have him : i < S.mult := by omega
    have hjm : S.mult - 1 - i < S.mult := by omega
    have hj1 : 1 ≤ S.mult - 1 - i := by omega
    have hj2 : S.mult - 1 - i ≤ S.mult - 1 := by omega
    have hij : i + (S.mult - 1 - i) = S.mult - 1 := by omega
    have hciJ := cfun_memJ i hi1 (by omega)
    have hcjJ := cfun_memJ (S.mult - 1 - i) hj1 hj2
    have hciI : cfun i ∈ Finset.Icc 1 (S.mult - 1) := by simpa [J] using hciJ
    have hcjI : cfun (S.mult - 1 - i) ∈ Finset.Icc 1 (S.mult - 1) := by simpa [J] using hcjJ
    rw [Finset.mem_Icc] at hciI hcjI
    have hape_sum : ape S i + ape S (S.mult - 1 - i) = ape S (S.mult - 1) := by
      have hsum_mod : ((cfun i + cfun (S.mult - 1 - i)) * n) % S.mult = S.mult - 1 := by
        rw [Nat.add_mul, Nat.add_mod, cfun_mod i hi1 (by omega),
          cfun_mod (S.mult - 1 - i) hj1 hj2]
        have hsumij : i + (S.mult - 1 - i) = S.mult - 1 := by omega
        rw [hsumij]
        exact Nat.mod_eq_of_lt (by omega)
      have hmodtop : ((S.mult - 1) * n) % S.mult = S.mult - 1 := by
        have h := cfun_mod (S.mult - 1) (by omega) (by omega)
        rw [hctop] at h
        exact h
      let r := (cfun i + cfun (S.mult - 1 - i)) % S.mult
      have hrlt : r < S.mult := Nat.mod_lt _ S.mult_pos
      have hrmod : (r * n) % S.mult = S.mult - 1 := by
        have h1 : ((cfun i + cfun (S.mult - 1 - i)) * n) % S.mult = (r * n) % S.mult := by
          dsimp [r]
          have hEq : (cfun i + cfun (S.mult - 1 - i)) * n =
              ((cfun i + cfun (S.mult - 1 - i)) % S.mult) * n +
              S.mult * (((cfun i + cfun (S.mult - 1 - i)) / S.mult) * n) := by
            have h := Nat.mod_add_div (cfun i + cfun (S.mult - 1 - i)) S.mult
            calc (cfun i + cfun (S.mult - 1 - i)) * n =
                ((cfun i + cfun (S.mult - 1 - i)) % S.mult +
                  S.mult * ((cfun i + cfun (S.mult - 1 - i)) / S.mult)) * n := by rw [h]
              _ = _ := by ring
          rw [hEq, Nat.mul_comm S.mult
            (((cfun i + cfun (S.mult - 1 - i)) / S.mult) * n),
            Nat.add_mul_mod_self_right]
        rw [← h1, hsum_mod]
      have hr_eq : r = S.mult - 1 :=
        mul_mod_inj_of_coprime hcop hrlt (by omega) (hrmod.trans hmodtop.symm)
      have hsum_eq : cfun i + cfun (S.mult - 1 - i) = S.mult - 1 := by
        by_cases hltm : cfun i + cfun (S.mult - 1 - i) < S.mult
        · have hrm : r = cfun i + cfun (S.mult - 1 - i) := by
            dsimp [r]; exact Nat.mod_eq_of_lt hltm
          omega
        · have hle : S.mult ≤ cfun i + cfun (S.mult - 1 - i) := le_of_not_gt hltm
          have hrm : r = cfun i + cfun (S.mult - 1 - i) - S.mult := by
            dsimp [r]
            rw [Nat.mod_eq_sub_mod hle]
            exact Nat.mod_eq_of_lt (by omega)
          omega
      rw [hape_cfun i hi1 (by omega), hape_cfun (S.mult - 1 - i) hj1 hj2,
        hape_cfun (S.mult - 1) (by omega) (by omega), hctop]
      rw [← Nat.add_mul, hsum_eq]
    exact (ape_add_eq_ape_last_iff S hρ him hjm hij).1 hape_sum
  exact (lem_sym_criterion S hρ).2 hcrit



end Paper32Families
end NumericalSemigroup
