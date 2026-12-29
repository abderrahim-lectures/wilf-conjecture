import NumericalSemigroup.Paper16M4DepthTwoMobius

open NumericalSemigroup

namespace Paper16

/-- The left part of a depth-two dictionary semigroup. -/
def depthTwoLeft (N ρ : ℕ) (U : Finset ℕ) : Finset ℕ :=
  insert 0 (insert (N + ρ + 1) (U.image (fun u => (N + ρ + 1) + u)))

lemma mem_mult_add_of_mem_U {N ρ u : ℕ} (U : Finset ℕ)
    (hm : 2 ≤ N + ρ + 1) (hu : u ∈ U) (huN : u ≤ N) (hu0 : u ≠ 0) :
    (N + ρ + 1) + u ∈ depthTwoNS N ρ U hm := by
  apply (mem_mult_add_depthTwoNS_iff N ρ U hm (by omega)).mpr
  exact Or.inr ((depthTwoX_one_iff_mem U hu0 huN).mpr hu)

lemma depthTwo_not_primitive_of_decomp {N ρ x y z : ℕ} (U : Finset ℕ)
    (hm : 2 ≤ N + ρ + 1)
    (hy : y ∈ depthTwoNS N ρ U hm) (hz : z ∈ depthTwoNS N ρ U hm)
    (hy0 : 0 < y) (hz0 : 0 < z) (hxyz : x = y + z) :
    ¬(depthTwoNS N ρ U hm).IsPrimitive x := by
  intro hx
  exact hx.2.2 y z hy hz hy0 hz0 hxyz

lemma depthTwo_mem_left (N ρ : ℕ) (U : Finset ℕ) (hm : 2 ≤ N + ρ + 1)
    (hN : 0 < N) (hNU : N ∉ U) (hU : U ⊆ Finset.Icc 1 (N - 1)) :
    (depthTwoNS N ρ U hm).L = depthTwoLeft N ρ U := by
  let S := depthTwoNS N ρ U hm
  have hc := depthTwoNS_conductor N ρ U hm hN hNU
  have hmpos : 0 < N + ρ + 1 := by omega
  ext x
  rw [NS.mem_L]
  simp only [depthTwoLeft, Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro ⟨hxS, hxc⟩
    rw [hc] at hxc
    by_cases hxm : x < N + ρ + 1
    · have hx0 : x = 0 := by
        by_contra hx0
        have hle := S.mult_le hxS (by omega)
        rw [depthTwoNS_mult] at hle
        omega
      exact Or.inl hx0
    · have hxm' : N + ρ + 1 ≤ x := by omega
      let r := x - (N + ρ + 1)
      have hxr : x = (N + ρ + 1) + r := by dsimp [r]; omega
      have hrN : r ≤ N := by dsimp [r]; omega
      have hrlt : r < N + ρ + 1 := by dsimp [r]; omega
      have hxmem : (N + ρ + 1) + r ∈ S := by rwa [← hxr]
      rcases (mem_mult_add_depthTwoNS_iff N ρ U hm hrlt).mp hxmem with hr0 | hx1
      · right; left; dsimp [r] at hr0; omega
      · have hrU : r ∈ U := by
          by_cases hr0 : r = 0
          · rw [hr0] at hx1
            rw [depthTwoX_zero] at hx1
            norm_num at hx1
          · exact (depthTwoX_one_iff_mem U hr0 hrN).mp hx1
        right; right
        exact ⟨r, hrU, hxr.symm⟩
  · intro hx
    rcases hx with rfl | rfl | ⟨u, hu, rfl⟩
    · exact ⟨S.zero_mem, by rw [hc]; omega⟩
    · have hmS : (N + ρ + 1) ∈ S := by
        have h := S.mult_mem
        rwa [depthTwoNS_mult] at h
      exact ⟨hmS, by rw [hc]; omega⟩
    · have huN : u ≤ N := by have hh := hU hu; simp only [Finset.mem_Icc] at hh; omega
      have hu0 : u ≠ 0 := by have hh := hU hu; simp only [Finset.mem_Icc] at hh; omega
      exact ⟨mem_mult_add_of_mem_U U hm hu huN hu0, by rw [hc]; omega⟩

lemma depthTwo_L_card (N ρ : ℕ) (U : Finset ℕ) (hm : 2 ≤ N + ρ + 1)
    (hN : 0 < N) (hNU : N ∉ U) (hU : U ⊆ Finset.Icc 1 (N - 1)) :
    (depthTwoNS N ρ U hm).L.card = U.card + 2 := by
  rw [depthTwo_mem_left N ρ U hm hN hNU hU]
  have hmpos : 0 < N + ρ + 1 := by omega
  have hUpos : ∀ u ∈ U, 0 < u := by
    intro u hu
    have hh := hU hu
    simp only [Finset.mem_Icc] at hh
    omega
  have h0img : 0 ∉ U.image (fun u => (N + ρ + 1) + u) := by
    simp only [Finset.mem_image]
    rintro ⟨u, hu, h⟩
    have := hUpos u hu
    omega
  have hmimg : (N + ρ + 1) ∉ U.image (fun u => (N + ρ + 1) + u) := by
    simp only [Finset.mem_image]
    rintro ⟨u, hu, h⟩
    have := hUpos u hu
    omega
  have h0 : 0 ∉ insert (N + ρ + 1) (U.image (fun u => (N + ρ + 1) + u)) := by
    simp [h0img, hmpos]
  have himgcard : (U.image (fun u => (N + ρ + 1) + u)).card = U.card := by
    apply Finset.card_image_of_injective
    intro a b h
    exact Nat.add_left_cancel h
  unfold depthTwoLeft
  rw [Finset.card_insert_of_notMem h0, Finset.card_insert_of_notMem hmimg, himgcard]

lemma depthTwo_Pleft_eq (N ρ : ℕ) (U : Finset ℕ) (hm : 2 ≤ N + ρ + 1)
    (hN : 0 < N) (hNU : N ∉ U) :
    (depthTwoNS N ρ U hm).Pleft = (depthTwoNS N ρ U hm).L.erase 0 := by
  let S := depthTwoNS N ρ U hm
  have hc := depthTwoNS_conductor N ρ U hm hN hNU
  ext x
  simp only [NS.mem_Pleft, NS.mem_L, Finset.mem_erase]
  constructor
  · rintro ⟨hxp, hxc⟩
    have hxp' := (S.mem_primitives).mp hxp
    have hxne : x ≠ 0 := Nat.ne_of_gt hxp'.2.1
    exact ⟨hxne, hxp'.1, hxc⟩
  · rintro ⟨hx0, hxS, hxc⟩
    refine ⟨(S.mem_primitives).mpr ⟨hxS, by omega, ?_⟩, hxc⟩
    intro y z hy hz hypos hzpos
    have hym := S.mult_le hy hypos
    have hzm := S.mult_le hz hzpos
    rw [depthTwoNS_mult] at hym hzm
    rw [hc] at hxc
    omega

lemma depthTwo_Pleft_card (N ρ : ℕ) (U : Finset ℕ) (hm : 2 ≤ N + ρ + 1)
    (hN : 0 < N) (hNU : N ∉ U) (hU : U ⊆ Finset.Icc 1 (N - 1)) :
    (depthTwoNS N ρ U hm).Pleft.card = U.card + 1 := by
  let S := depthTwoNS N ρ U hm
  rw [depthTwo_Pleft_eq N ρ U hm hN hNU, Finset.card_erase_of_mem]
  · rw [depthTwo_L_card N ρ U hm hN hNU hU]
    omega
  · exact NS.mem_L.mpr ⟨S.zero_mem, S.conductor_pos⟩

/-- Residues of nontrivial decompositions in the top interval. -/
def depthTwoTopIndices (N : ℕ) (U : Finset ℕ) : Finset ℕ :=
  insert 0 (U ∪ (V N U ∩ sumset U))

lemma depthTwo_Dq (N ρ : ℕ) (U : Finset ℕ) (hm : 2 ≤ N + ρ + 1)
    (hN : 0 < N) (hNU : N ∉ U) (hU : U ⊆ Finset.Icc 1 (N - 1)) :
    (depthTwoNS N ρ U hm).Dq =
      (depthTwoTopIndices N U).image (fun i => 2 * (N + ρ + 1) + i) := by
  let S := depthTwoNS N ρ U hm
  have hc := depthTwoNS_conductor N ρ U hm hN hNU
  have hmpos : 0 < N + ρ + 1 := by omega
  ext x
  rw [NS.mem_Dq, (S.inLevel_q_iff)]
  simp only [depthTwoTopIndices, Finset.mem_image, Finset.mem_insert, Finset.mem_union]
  constructor
  · rintro ⟨hxS, hlev, hxprim⟩
    rcases hlev with ⟨hcx, hxcm⟩
    have hxpos : 0 < x := lt_of_lt_of_le S.conductor_pos hcx
    have hx2m : 2 * (N + ρ + 1) ≤ x := by
      by_contra hlt
      apply (show ¬ S.IsPrimitive x from fun hp => hxprim ((S.mem_primitives).mpr hp))
      refine ⟨hxS, hxpos, ?_⟩
      intro y z hy hz hypos hzpos
      have hym := S.mult_le hy hypos
      have hzm := S.mult_le hz hzpos
      rw [depthTwoNS_mult] at hym hzm
      omega
    let i := x - 2 * (N + ρ + 1)
    have hxi : x = 2 * (N + ρ + 1) + i := by dsimp [i]; omega
    have hiN : i ≤ N := by
      dsimp [i]
      rw [hc, depthTwoNS_mult] at hxcm
      omega
    have hdecomp : ∃ y z : ℕ, y ∈ S ∧ z ∈ S ∧ 0 < y ∧ 0 < z ∧ x = y + z := by
      have hn : ¬∀ y z : ℕ, y ∈ S → z ∈ S → 0 < y → 0 < z → x ≠ y + z := by
        intro hall
        exact hxprim ((S.mem_primitives).mpr ⟨hxS, hxpos, hall⟩)
      push_neg at hn
      exact hn
    rcases hdecomp with ⟨y, z, hy, hz, hypos, hzpos, hxyz⟩
    have hym := S.mult_le hy hypos
    have hzm := S.mult_le hz hzpos
    rw [depthTwoNS_mult] at hym hzm
    have hy2 : y < 2 * (N + ρ + 1) := by
      rw [hc, depthTwoNS_mult] at hxcm
      omega
    have hz2 : z < 2 * (N + ρ + 1) := by
      rw [hc, depthTwoNS_mult] at hxcm
      omega
    let u := y - (N + ρ + 1)
    let v := z - (N + ρ + 1)
    have hyu : y = (N + ρ + 1) + u := by dsimp [u]; omega
    have hzv : z = (N + ρ + 1) + v := by dsimp [v]; omega
    have huv : u + v = i := by dsimp [u, v, i] at *; omega
    by_cases hiU : i ∈ U
    · exact ⟨i, Or.inr (Or.inl hiU), hxi.symm⟩
    by_cases hi0 : i = 0
    · exact ⟨i, Or.inl hi0, hxi.symm⟩
    have hu0 : u ≠ 0 := by
      intro hu0
      have hzi : z = (N + ρ + 1) + i := by omega
      have hxi1 : depthTwoX N U i = 1 := by
        rcases (mem_mult_add_depthTwoNS_iff N ρ U hm (by omega)).mp (hzi ▸ hz) with hi0' | hxi1
        · exact (hi0 hi0').elim
        · exact hxi1
      exact hiU ((depthTwoX_one_iff_mem U hi0 hiN).mp hxi1)
    have hv0 : v ≠ 0 := by
      intro hv0
      have hyi : y = (N + ρ + 1) + i := by omega
      have hxi1 : depthTwoX N U i = 1 := by
        rcases (mem_mult_add_depthTwoNS_iff N ρ U hm (by omega)).mp (hyi ▸ hy) with hi0' | hxi1
        · exact (hi0 hi0').elim
        · exact hxi1
      exact hiU ((depthTwoX_one_iff_mem U hi0 hiN).mp hxi1)
    have huN : u ≤ N := by omega
    have hvN : v ≤ N := by omega
    have huU : u ∈ U := by
      apply (depthTwoX_one_iff_mem U hu0 huN).mp
      rcases (mem_mult_add_depthTwoNS_iff N ρ U hm (by omega)).mp (hyu ▸ hy) with hu0' | hxu
      · exact (hu0 hu0').elim
      · exact hxu
    have hvU : v ∈ U := by
      apply (depthTwoX_one_iff_mem U hv0 hvN).mp
      rcases (mem_mult_add_depthTwoNS_iff N ρ U hm (by omega)).mp (hzv ▸ hz) with hv0' | hxv
      · exact (hv0 hv0').elim
      · exact hxv
    have hiV : i ∈ V N U := Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hiN⟩, hiU⟩
    have hisum : i ∈ sumset U := mem_sumset.mpr ⟨u, huU, v, hvU, huv⟩
    exact ⟨i, Or.inr (Or.inr (Finset.mem_inter.mpr ⟨hiV, hisum⟩)), hxi.symm⟩
  · rintro ⟨i, hi, rfl⟩
    have hiN : i ≤ N := by
      rcases hi with rfl | hiU | hiA
      · omega
      · have hh := hU hiU; simp only [Finset.mem_Icc] at hh; omega
      · exact (Finset.mem_Icc.mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hiA).1).1).2
    have hcx : 2 * (N + ρ + 1) - ρ ≤ 2 * (N + ρ + 1) + i := by omega
    have hxcm : 2 * (N + ρ + 1) + i < 2 * (N + ρ + 1) - ρ + (N + ρ + 1) := by omega
    refine ⟨?_, ?_, ?_⟩
    · -- membership in S
      rcases hi with hi0 | hiU | hiA
      · have hmS : (N + ρ + 1) ∈ S := by have h := S.mult_mem; rwa [depthTwoNS_mult] at h
        have hadd := S.add_mem hmS hmS
        have heq : (N + ρ + 1) + (N + ρ + 1) = 2 * (N + ρ + 1) + i := by omega
        rw [← heq]; exact hadd
      · have hmS : (N + ρ + 1) ∈ S := by have h := S.mult_mem; rwa [depthTwoNS_mult] at h
        have hiN : i ≤ N := by have hh := hU hiU; simp only [Finset.mem_Icc] at hh; omega
        have hi0 : i ≠ 0 := by have hh := hU hiU; simp only [Finset.mem_Icc] at hh; omega
        have hiS := mem_mult_add_of_mem_U U hm hiU hiN hi0
        have hadd := S.add_mem hmS hiS
        have heq : (N + ρ + 1) + ((N + ρ + 1) + i) = 2 * (N + ρ + 1) + i := by omega
        rw [← heq]; exact hadd
      · rcases mem_sumset.mp (Finset.mem_inter.mp hiA).2 with ⟨u, huU, v, hvU, huv⟩
        have huN : u ≤ N := by have hh := hU huU; simp only [Finset.mem_Icc] at hh; omega
        have hvN : v ≤ N := by have hh := hU hvU; simp only [Finset.mem_Icc] at hh; omega
        have hu0 : u ≠ 0 := by have hh := hU huU; simp only [Finset.mem_Icc] at hh; omega
        have hv0 : v ≠ 0 := by have hh := hU hvU; simp only [Finset.mem_Icc] at hh; omega
        have huS := mem_mult_add_of_mem_U U hm huU huN hu0
        have hvS := mem_mult_add_of_mem_U U hm hvU hvN hv0
        have hadd := S.add_mem huS hvS
        have heq : (N + ρ + 1) + u + ((N + ρ + 1) + v) = 2 * (N + ρ + 1) + i := by omega
        rw [← heq]
        exact hadd
    · -- level membership
      have hcx' : S.conductor ≤ 2 * (N + ρ + 1) + i := by rwa [hc]
      have hxcm' : 2 * (N + ρ + 1) + i < S.conductor + S.mult := by
        rw [hc, depthTwoNS_mult]
        exact hxcm
      exact ⟨hcx', hxcm'⟩
    · -- non-primitivity
      intro hmemP
      have hprim := (S.mem_primitives).mp hmemP
      rcases hi with hi0 | hiU | hiA
      · have heq : 2 * (N + ρ + 1) + i = S.mult + S.mult := by
          rw [depthTwoNS_mult]; omega
        exact depthTwo_not_primitive_of_decomp U hm S.mult_mem S.mult_mem
          S.mult_pos S.mult_pos heq hprim
      · have hmS : (N + ρ + 1) ∈ S := by have h := S.mult_mem; rwa [depthTwoNS_mult] at h
        have hiN : i ≤ N := by have hh := hU hiU; simp only [Finset.mem_Icc] at hh; omega
        have hi0 : i ≠ 0 := by have hh := hU hiU; simp only [Finset.mem_Icc] at hh; omega
        have hiS := mem_mult_add_of_mem_U U hm hiU hiN hi0
        have hsum : 2 * (N + ρ + 1) + i = (N + ρ + 1) + ((N + ρ + 1) + i) := by
          omega
        exact depthTwo_not_primitive_of_decomp U hm hmS hiS (by omega) (by omega) hsum hprim
      · rcases mem_sumset.mp (Finset.mem_inter.mp hiA).2 with ⟨u, huU, v, hvU, huv⟩
        have huN : u ≤ N := by have hh := hU huU; simp only [Finset.mem_Icc] at hh; omega
        have hvN : v ≤ N := by have hh := hU hvU; simp only [Finset.mem_Icc] at hh; omega
        have hu0 : u ≠ 0 := by have hh := hU huU; simp only [Finset.mem_Icc] at hh; omega
        have hv0 : v ≠ 0 := by have hh := hU hvU; simp only [Finset.mem_Icc] at hh; omega
        have huS := mem_mult_add_of_mem_U U hm huU huN hu0
        have hvS := mem_mult_add_of_mem_U U hm hvU hvN hv0
        have hsum : 2 * (N + ρ + 1) + i =
            ((N + ρ + 1) + u) + ((N + ρ + 1) + v) := by omega
        exact depthTwo_not_primitive_of_decomp U hm huS hvS (by omega) (by omega) hsum hprim

lemma depthTwo_dq (N ρ : ℕ) (U : Finset ℕ) (hm : 2 ≤ N + ρ + 1)
    (hN : 0 < N) (hNU : N ∉ U) (hU : U ⊆ Finset.Icc 1 (N - 1)) :
    (depthTwoNS N ρ U hm).dq = U.card + alphaCount N U + 1 := by
  let S := depthTwoNS N ρ U hm
  change S.dq = U.card + alphaCount N U + 1
  have hDq := depthTwo_Dq N ρ U hm hN hNU hU
  change S.Dq = _ at hDq
  change S.Dq.card = U.card + alphaCount N U + 1
  rw [hDq]
  have himgcard : ((depthTwoTopIndices N U).image (fun i => 2 * (N + ρ + 1) + i)).card =
      (depthTwoTopIndices N U).card := by
    apply Finset.card_image_of_injective
    intro a b h
    change 2 * (N + ρ + 1) + a = 2 * (N + ρ + 1) + b at h
    omega
  rw [himgcard]
  have h0U : 0 ∉ U := by
    intro h0
    have hh := hU h0
    simp at hh
  have h0A : 0 ∉ V N U ∩ sumset U := by
    simp [V]
  have hdis : Disjoint U (V N U ∩ sumset U) := by
    rw [Finset.disjoint_left]
    intro i hiU hiA
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hiA).1).2 hiU
  unfold depthTwoTopIndices alphaCount
  rw [Finset.card_insert_of_notMem (by simp [h0U, h0A]), Finset.card_union_of_disjoint hdis]

/-- **Semantic `W₀` formula for every depth-two dictionary semigroup.** -/
theorem depthTwo_W0 (N ρ : ℕ) (U : Finset ℕ) (hm : 2 ≤ N + ρ + 1)
    (hN : 0 < N) (hNU : N ∉ U) (hU : U ⊆ Finset.Icc 1 (N - 1)) :
    (depthTwoNS N ρ U hm).W0 = w0Formula N ρ U := by
  unfold NS.W0 w0Formula
  rw [depthTwo_Pleft_card N ρ U hm hN hNU hU,
    depthTwo_L_card N ρ U hm hN hNU hU, depthTwo_dq N ρ U hm hN hNU hU,
    depthTwoNS_q N ρ U hm hN hNU, depthTwoNS_rho N ρ U hm hN hNU]
  push_cast
  ring

end Paper16
