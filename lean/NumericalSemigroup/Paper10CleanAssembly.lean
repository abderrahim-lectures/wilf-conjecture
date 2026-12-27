import NumericalSemigroup.Paper10Bridge
import NumericalSemigroup.Paper10CleanStrata
import NumericalSemigroup.Paper10CleanInv
import NumericalSemigroup.Paper10CleanK2

/-!
# Paper 10: assembly of the clean-allocation results

From the clean-allocation conditions (A)--(D) we construct the
`CleanInvariantData` package of `Paper10CleanInv`, prove the sharp top-level
description `X_q \ P = (r+1)X_1`, and derive `prop:cleaninv`, `prop:cleanK1`
and `prop:cleanK2` for `allocNS r m rho Δ`.
-/

open scoped BigOperators

namespace NumericalSemigroup
namespace Paper10

/-- The one-fold multiset sumset is `Δ` itself. -/
lemma sumSetN_one_eq (Δ : Finset ℕ) : Paper9.sumSetN Δ 1 = Δ := by
  classical
  ext x
  rw [Paper9.mem_sumSetN_iff]
  constructor
  · rintro ⟨u, hu, hcard, rfl⟩
    rcases Multiset.card_eq_one.mp hcard with ⟨a, rfl⟩
    simpa using hu a (by simp)
  · intro hx
    refine ⟨{x}, ?_, by simp, by simp⟩
    intro a ha
    have hax : a = x := by simpa using ha
    rw [hax]
    exact hx

/-- The explicit stratum `s m + s Δ` has the cardinality of `s Δ`. -/
lemma cleanStratum_card (s m : ℕ) (Δ : Finset ℕ) :
    (cleanStratum s m Δ).card = (Paper9.sumSetN Δ s).card := by
  unfold cleanStratum
  rw [Finset.card_image_of_injOn]
  intro a ha b hb hab
  change s * m + a = s * m + b at hab
  omega

/-- A generator of `cleanGens m Δ` lies in any clean-allocation semigroup. -/
lemma cleanGens_mem_allocNS {r m rho : ℕ} {Δ : Finset ℕ}
    (h : CleanAlloc r m rho Δ) {g : ℕ} (hg : g ∈ cleanGens m Δ) :
    g ∈ allocNS r m rho Δ h :=
  mem_allocNS.mpr (Or.inl (GenMonoid.of_mem hg))

/-- `m ≤ 2 r m` for `r ≥ 1`. -/
lemma le_two_mul_mul {r m : ℕ} (hr : 1 ≤ r) : m ≤ 2 * r * m := by
  have h1 : 1 ≤ 2 * r := by omega
  calc m = 1 * m := by ring
    _ ≤ (2 * r) * m := Nat.mul_le_mul_right m h1

/-- `2 m ≤ 2 r m` for `r ≥ 1`. -/
lemma two_mul_le_two_mul_mul {r m : ℕ} (hr : 1 ≤ r) : 2 * m ≤ 2 * r * m :=
  Nat.mul_le_mul_right m (by omega : 2 ≤ 2 * r)

/-- For a clean allocation, `P ∩ L = {m} ∪ (m + Δ)`. -/
lemma alloc_Pleft_eq_cleanGens {r m rho : ℕ} {Δ : Finset ℕ}
    (h : CleanAlloc r m rho Δ) :
    (allocNS r m rho Δ h).Pleft = cleanGens m Δ := by
  classical
  let S := allocNS r m rho Δ h
  obtain ⟨hmult, hcond, hq, hrho, hodd, heven, htop⟩ :=
    (show S.mult = m ∧ S.conductor = cleanThreshold r m rho ∧ S.q = 2 * r ∧
      S.rho = rho ∧
      (∀ s : ℕ, 1 ≤ s → s ≤ r → S.Xlevel (2 * s - 1) = cleanStratum s m Δ) ∧
      (∀ s : ℕ, 1 ≤ s → s ≤ r - 1 → S.Xlevel (2 * s) = ∅) ∧
      cleanStratum (r + 1) m Δ ⊆ S.Xlevel (2 * r) from
        prop_cleanstrata r m rho Δ h)
  have hΔpos : ∀ d ∈ Δ, 1 ≤ d := fun d hd => (h.2.2.2.2.1 d hd).1
  have hmle2 : 2 * m ≤ 2 * r * m := two_mul_le_two_mul_mul h.1
  apply Finset.Subset.antisymm
  · -- A primitive element below `c` is a single generator.
    intro x hx
    have hx' := (S.mem_Pleft).1 hx
    have hxprim := (S.mem_primitives).1 hx'.1
    have hxc : x < S.conductor := hx'.2
    have hxS : x ∈ S := hxprim.1
    have hxpos : 0 < x := hxprim.2.1
    have hxthr : x < cleanThreshold r m rho := by
      rw [← hcond]; exact hxc
    have hgen : Sinf m Δ x := by
      rw [mem_allocNS] at hxS
      rcases hxS with hgen | htail
      · exact hgen
      · omega
    rcases hgen with ⟨l, hl, hsum⟩
    cases l with
    | nil => simp at hsum; omega
    | cons g t =>
        cases t with
        | nil =>
            simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
            rw [← hsum]
            exact hl g (by simp)
        | cons b t' =>
            exfalso
            have hgS : g ∈ S := cleanGens_mem_allocNS h (hl g (by simp))
            have htgen : Sinf m Δ (b + t'.sum) := by
              refine ⟨b :: t', ?_, rfl⟩
              intro a ha
              exact hl a (by simp [ha])
            have htS : b + t'.sum ∈ S := mem_allocNS.mpr (Or.inl htgen)
            have hgpos : 0 < g := by
              have hge : m ≤ g := cleanGens_ge hΔpos g (hl g (by simp))
              have hm : 2 ≤ m := h.2.1
              omega
            have htpos : 0 < b + t'.sum := by
              have hb : m ≤ b := cleanGens_ge hΔpos b (hl b (by simp))
              have hm : 2 ≤ m := h.2.1
              omega
            simp only [List.sum_cons] at hsum
            exact hxprim.2.2 g (b + t'.sum) hgS htS hgpos htpos hsum.symm
  · -- Every generator is primitive below the conductor.
    intro g hg
    have hgS : g ∈ S := cleanGens_mem_allocNS h hg
    have hg_lt : g < S.conductor := by
      rw [hcond]
      rcases cleanGens_mem_self hg with hg1 | ⟨d, hd, hg1⟩
      · rw [hg1]
        have hrho' := h.2.2.1
        have hm2 := h.2.1
        have hle : m + rho < 2 * r * m := by
          have h1 : m + rho < 2 * m := by omega
          exact lt_of_lt_of_le h1 hmle2
        unfold cleanThreshold
        omega
      · rw [hg1]
        have hd' := h.2.2.2.2.1 d hd
        have hrho' := h.2.2.1
        have hm2 := h.2.1
        have hdr : d + rho < m := by omega
        have hle : m + d + rho < 2 * r * m := by
          have h1 : m + d + rho < 2 * m := by omega
          exact lt_of_lt_of_le h1 hmle2
        unfold cleanThreshold
        omega
    have hprim : S.IsPrimitive g := by
      refine ⟨hgS, ?_, ?_⟩
      · rcases cleanGens_mem_self hg with hg1 | ⟨d, hd, hg1⟩
        · rw [hg1, ← hmult]; exact S.mult_pos
        · rw [hg1]
          have hd' := (h.2.2.2.2.1 d hd).1
          have hm := h.2.1
          omega
      · intro a b haS hbS hapos hbpos heq
        have hage : S.mult ≤ a := S.mult_le haS hapos
        have hbge : S.mult ≤ b := S.mult_le hbS hbpos
        rw [hmult] at hage hbge
        rcases cleanGens_mem_self hg with hg1 | ⟨d, hd, hg1⟩
        · rw [hg1] at heq; omega
        · rw [hg1] at heq
          have hd' := h.2.2.2.2.1 d hd
          have hm := h.2.1
          omega
    rw [S.mem_Pleft]
    exact ⟨(S.mem_primitives).2 hprim, hg_lt⟩

/-- For a clean allocation, `|P ∩ L| = |Δ| + 1`. -/
lemma alloc_Pleft_card {r m rho : ℕ} {Δ : Finset ℕ}
    (h : CleanAlloc r m rho Δ) :
    (allocNS r m rho Δ h).Pleft.card = Δ.card + 1 := by
  classical
  rw [alloc_Pleft_eq_cleanGens h]
  unfold cleanGens
  have hm_not : m ∉ Δ.image (fun d => m + d) := by
    intro hm'
    rw [Finset.mem_image] at hm'
    rcases hm' with ⟨d, hd, hdeq⟩
    have hdpos := (h.2.2.2.2.1 d hd).1
    omega
  rw [Finset.card_insert_of_notMem hm_not]
  have himg : (Δ.image (fun d => m + d)).card = Δ.card := by
    exact Finset.card_image_of_injOn (f := fun d => m + d) (s := Δ)
      (fun a ha b hb hab => by change m + a = m + b at hab; omega)
  omega

/-- The key top-level identification: `X_q \ P = (r+1) X_1`. -/
theorem alloc_XqMinusP_eq_top {r m rho : ℕ} {Δ : Finset ℕ}
    (h : CleanAlloc r m rho Δ) :
    (allocNS r m rho Δ h).XqMinusP = cleanStratum (r + 1) m Δ := by
  classical
  let S := allocNS r m rho Δ h
  obtain ⟨hmult, hcond, hq, hrho, hodd, heven, htop⟩ :=
    (show S.mult = m ∧ S.conductor = cleanThreshold r m rho ∧ S.q = 2 * r ∧
      S.rho = rho ∧
      (∀ s : ℕ, 1 ≤ s → s ≤ r → S.Xlevel (2 * s - 1) = cleanStratum s m Δ) ∧
      (∀ s : ℕ, 1 ≤ s → s ≤ r - 1 → S.Xlevel (2 * s) = ∅) ∧
      cleanStratum (r + 1) m Δ ⊆ S.Xlevel (2 * r) from
        prop_cleanstrata r m rho Δ h)
  have hrho_le : rho ≤ 2 * r * m := rho_le_two_mul (Δ := Δ) h
  have hmle2 : 2 * m ≤ 2 * r * m := two_mul_le_two_mul_mul h.1
  apply Finset.Subset.antisymm
  · intro x hx
    -- Unpack `X_q \ P` into level `q` and decomposability.
    have hxXq : x ∈ S.Xlevel S.q := (Finset.mem_filter.mp hx).1
    have hxnotP : x ∉ S.primitives := (Finset.mem_filter.mp hx).2
    have hxX : x ∈ S.Xlevel (2 * r) := by rwa [hq] at hxXq
    have hxS : x ∈ S := Section5.Xlevel_mem_S hxX
    have hr1 : 1 ≤ r := h.1
    have hxpos : 0 < x :=
      Paper9.Xlevel_pos_of_one_le (by omega : 1 ≤ 2 * r) hxX
    have hxD : x ∈ Paper7.Dset S :=
      (Paper7.mem_Dset_iff_not_isPrimitive hxS hxpos).2
        (fun hp => hxnotP ((S.mem_primitives).2 hp))
    rcases hxD with ⟨a, b, haS, hbS, hap, hbp, hxab⟩
    -- Both summands are below the conductor.
    have hxlev : (2 * r) * m - rho ≤ x ∧ x < (2 * r + 1) * m - rho := by
      have h := (S.mem_Xlevel.mp hxX).2
      unfold NS.inLevel at h
      rwa [hmult, hrho] at h
    have hage : m ≤ a := by
      have := S.mult_le haS hap
      rwa [hmult] at this
    have hbge : m ≤ b := by
      have := S.mult_le hbS hbp
      rwa [hmult] at this
    have hx_lt_cm : x < cleanThreshold r m rho + m := by
      have h_eq : (2 * r + 1) * m - rho = 2 * r * m - rho + m := by
        rw [show (2 * r + 1) * m = 2 * r * m + m by ring]
        omega
      unfold cleanThreshold
      omega
    have ha_le_xm : a ≤ x - m := by omega
    have hb_le_xm : b ≤ x - m := by omega
    have ha_lt : a < cleanThreshold r m rho := by omega
    have hb_lt : b < cleanThreshold r m rho := by omega
    have haSinf : Sinf m Δ a := by
      have hmem := mem_allocNS.mp haS
      rcases hmem with h | h
      · exact h
      · omega
    have hbSinf : Sinf m Δ b := by
      have hmem := mem_allocNS.mp hbS
      rcases hmem with h | h
      · exact h
      · omega
    have hxSinf : Sinf m Δ x := by
      rw [hxab]
      exact GenMonoid.add haSinf hbSinf
    obtain ⟨j, t, σ, htj, hσ, hxeq⟩ := cleanNormal_of_Sinf hxSinf
    -- Apéry minimality forces `j = t`.
    have hxm_not : x - m ∉ S := by
      have hxAp : S.IsApery x := (S.mem_apery).mp (S.mem_Xlevel.mp hxX).1
      have hxge : m ≤ x := by
        have h := Section5.Xlevel_ge_mult (by omega : 1 ≤ 2 * r) hxX
        rwa [hmult] at h
      rcases hxAp.2 with hlt | hnot
      · rw [hmult] at hlt; omega
      · intro hmem
        have hmem' : x - S.mult ∈ S := by rwa [hmult]
        exact hnot hmem'
    have hjt : j = t := by
      by_contra hne
      have htlt : t < j := by omega
      have hj1 : 1 ≤ j := by omega
      have hprev : Sinf m Δ (x - m) := by
        have hjm : j * m = (j - 1) * m + m := by
          rw [← Nat.succ_mul]
          congr 1
          omega
        have hsubeq : x - m = (j - 1) * m + σ := by
          rw [hxeq, hjm]
          omega
        rw [hsubeq]
        apply Sinf_of_cleanNormal
        exact ⟨j - 1, t, σ, by omega, hσ, rfl⟩
      exact hxm_not (mem_allocNS.mpr (Or.inl hprev))
    have hxform : x = t * m + σ := by rw [hxeq, hjt]
    -- `t` cannot be `≤ r`.
    have ht_r1 : r + 1 ≤ t := by
      by_contra hnot
      have htle : t ≤ r := by omega
      have ht1 : 1 ≤ t := by
        by_contra ht0
        have ht0' : t = 0 := by omega
        exfalso
        have hσ0 : σ = 0 := by
          rw [Paper9.mem_sumSetN_iff] at hσ
          rcases hσ with ⟨u, hu, hcard, hsum⟩
          have hu0 : u = 0 := Multiset.card_eq_zero.mp (by omega)
          rw [hu0] at hsum
          exact hsum.symm
        rw [ht0', hσ0] at hxform
        simp only [Nat.zero_mul, zero_add] at hxform
        have hlow := hxlev.1
        have hpos : 0 < (2 * r) * m - rho := by
          have hr := h.1; have hm := h.2.1; have hrho' := h.2.2.1
          omega
        omega
      have hhi := sumSetN_upper hσ
      have hAup := clean_A_upper_nat (Δ := Δ) h ht1 htle
      have hle : σ + rho < t * m := by omega
      have h2t : 2 * t * m ≤ 2 * r * m := by
        have : 2 * t ≤ 2 * r := by omega
        exact Nat.mul_le_mul_right m this
      have hxlt2 : x + rho < 2 * r * m := by
        rw [hxform]
        have hid : t * m + σ + rho = t * m + (σ + rho) := by omega
        rw [hid]
        have h2tm : t * m + t * m ≤ 2 * r * m := by
          have h2t' : 2 * t ≤ 2 * r := by omega
          have := Nat.mul_le_mul_right m h2t'
          calc t * m + t * m = (2 * t) * m := by ring
            _ ≤ (2 * r) * m := this
            _ = 2 * r * m := by ring
        omega
      have hxge : 2 * r * m ≤ x + rho := by omega
      omega
    -- `t` cannot be `≥ r + 2`.
    have ht_le : t ≤ r + 1 := by
      by_contra hnot
      have htge : r + 2 ≤ t := by omega
      have hBlo := clean_B_lower_nat (Δ := Δ) h
      have hlo := sumSetN_lower hσ
      have hmulmin : (r + 1) * minOf Δ ≤ t * minOf Δ :=
        Nat.mul_le_mul_right (minOf Δ) (by omega : r + 1 ≤ t)
      have htm : (r + 2) * m ≤ t * m :=
        Nat.mul_le_mul_right m (by omega : r + 2 ≤ t)
      have hlow : (2 * r + 1) * m ≤ x + rho := by
        rw [hxform]
        have h1 : (r - 1) * m ≤ t * minOf Δ + rho := by
          have h2 : (r + 1) * minOf Δ + rho ≤ t * minOf Δ + rho :=
            Nat.add_le_add_right hmulmin rho
          omega
        have h3 : (r + 2) * m + (r - 1) * m = (2 * r + 1) * m := by
          have hr := h.1
          rw [← Nat.add_mul]
          congr 1
          omega
        omega
      have hup : x + rho < (2 * r + 1) * m := by omega
      omega
    have ht_eq : t = r + 1 := le_antisymm ht_le ht_r1
    rw [mem_cleanStratum]
    exact ⟨σ, by rw [← ht_eq]; exact hσ, by rw [hxform, ht_eq]⟩
  · -- `(r+1) X_1` consists of decomposable top-level Apéry elements.
    intro x hx
    have hxX : x ∈ S.Xlevel (2 * r) := htop hx
    have hxnotP : x ∉ S.primitives := by
      intro hp
      rcases mem_cleanStratum.mp hx with ⟨σ, hσ, hxeq⟩
      rw [Paper9.mem_sumSetN_iff] at hσ
      rcases hσ with ⟨u, hu, hcard, hsum⟩
      -- Split the `(r+1)`-multiset into one element and its rest.
      have hcardpos : 0 < u.card := by omega
      obtain ⟨d0, hd0u⟩ := Multiset.card_pos_iff_exists_mem.mp hcardpos
      let v := u.erase d0
      have hu_eq : d0 ::ₘ v = u := Multiset.cons_erase hd0u
      have hvcard : v.card = r := by
        have := hcard
        rw [← hu_eq] at this
        simp only [Multiset.card_cons] at this
        omega
      have hvsum : u.sum = d0 + v.sum := by
        rw [← hu_eq]
        simp
      have hxsplit : x = (m + d0) + (r * m + v.sum) := by
        rw [← hxeq, ← hsum, hvsum]
        have hr := h.1
        have hcard' : (r + 1) * m = m + r * m := by
          rw [Nat.add_mul, Nat.one_mul]
          ring
        rw [hcard']
        omega
      have h1S : m + d0 ∈ S := by
        apply cleanGens_mem_allocNS h
        rw [cleanGens, Finset.mem_insert]
        right
        exact Finset.mem_image.mpr ⟨d0, hu d0 hd0u, rfl⟩
      have hvΔ : ∀ a ∈ v, a ∈ Δ := by
        intro a ha
        have ha' : a ∈ u.erase d0 := ha
        exact hu a (Multiset.mem_of_mem_erase ha')
      have h2Sinf : Sinf m Δ (r * m + v.sum) := by
        have := sinf_multiset_sum (m := m) v hvΔ
        rwa [hvcard] at this
      have h2S : r * m + v.sum ∈ S := mem_allocNS.mpr (Or.inl h2Sinf)
      have h1pos : 0 < m + d0 := by
        have hm := h.2.1; omega
      have h2pos : 0 < r * m + v.sum := by
        have hr := h.1
        have hm := h.2.1
        have hrm : 1 ≤ r * m := by
          have h1 : m ≤ r * m := by
            have := Nat.mul_le_mul_right m hr
            simpa using this
          omega
        omega
      have hp' := (S.mem_primitives).mp hp
      exact hp'.2.2 (m + d0) (r * m + v.sum) h1S h2S h1pos h2pos hxsplit
    show x ∈ (S.Xlevel S.q).filter (fun y => y ∉ S.primitives)
    rw [Finset.mem_filter]
    refine ⟨?_, hxnotP⟩
    rwa [hq]

/-- The top Apéry count of a clean allocation is `a_{r+1} = |(r+1)Δ|`. -/
lemma alloc_alpha_q_eq {r m rho : ℕ} {Δ : Finset ℕ}
    (h : CleanAlloc r m rho Δ) :
    (allocNS r m rho Δ h).alpha (allocNS r m rho Δ h).q =
      (Paper9.sumSetN Δ (r + 1)).card := by
  classical
  let S := allocNS r m rho Δ h
  have hα : S.alpha S.q = S.XqMinusP.card := by
    unfold NS.alpha
    rw [ite_eq_right (lt_irrefl S.q), ite_eq_left rfl]
  rw [hα, alloc_XqMinusP_eq_top h, cleanStratum_card]

/-- The clean-invariant package of `Paper10CleanInv` assembled from the
clean-allocation conditions (A)--(D). -/
noncomputable def allocCleanInvariantData {r m rho : ℕ} {Δ : Finset ℕ}
    (h : CleanAlloc r m rho Δ) : CleanInvariantData (allocNS r m rho Δ h) where
  r := r
  K := Δ.card
  a := fun s => (Paper9.sumSetN Δ s).card
  hr := h.1
  hq := (prop_cleanstrata r m rho Δ h).2.2.1
  hPleft := alloc_Pleft_card h
  ha_one := by rw [sumSetN_one_eq]
  hodd := by
    intro s hs1 hsr
    let S := allocNS r m rho Δ h
    have hstr := (prop_cleanstrata r m rho Δ h).2.2.2.2.1 s hs1 hsr
    have hsq : S.q = 2 * r := (prop_cleanstrata r m rho Δ h).2.2.1
    have hα : S.alpha (2 * s - 1) = (S.Xlevel (2 * s - 1)).card := by
      unfold NS.alpha
      rw [ite_eq_left (by omega : 2 * s - 1 < S.q)]
    rw [hα, hstr]
    exact cleanStratum_card s m Δ
  heven := by
    intro s hs1 hsr
    let S := allocNS r m rho Δ h
    have hstr := (prop_cleanstrata r m rho Δ h).2.2.2.2.2.1 s hs1 hsr
    have hsq : S.q = 2 * r := (prop_cleanstrata r m rho Δ h).2.2.1
    have hα : S.alpha (2 * s) = (S.Xlevel (2 * s)).card := by
      unfold NS.alpha
      rw [ite_eq_left (by omega : 2 * s < S.q)]
    rw [hα, hstr]
    simp
  htop := alloc_alpha_q_eq h

/-- **Paper 10, `prop:cleaninv`**: all five invariant formulas for a clean
allocation, derived from conditions (A)--(D). -/
theorem prop_cleaninv {r m rho : ℕ} {Δ : Finset ℕ} (h : CleanAlloc r m rho Δ) :
    let S := allocNS r m rho Δ h
    let D := allocCleanInvariantData h
    S.L.card = 2 * r + cleanT r D.a ∧
      S.p S.q = m - 1 - cleanTotal r D.a ∧
      S.embeddingDim = Δ.card + 1 + S.p S.q ∧
      m = 1 + Δ.card + cleanA r D.a + S.p S.q ∧
      S.W = ((Δ.card : ℤ) + 1 + (S.p S.q : ℤ)) * (cleanT r D.a : ℤ) -
        2 * (r : ℤ) * (cleanA r D.a : ℤ) + (S.rho : ℤ) := by
  intro S D
  have hDr : D.r = r := rfl
  have hDK : D.K = Δ.card := rfl
  have hI := prop_cleaninv_of_data S D
  rw [hDr, hDK] at hI
  have hS : S.mult = m := (prop_cleanstrata r m rho Δ h).1
  refine ⟨hI.1, ?_, hI.2.2.1, ?_, hI.2.2.2.2⟩
  · simpa [hS] using hI.2.1
  · simpa [hS] using hI.2.2.2.1

/-- **Paper 10, `prop:cleanK1`**: every clean allocation with `K = 1`
satisfies `W = r² p_q + ρ ≥ 0` (corrected formula; the paper prints
`r²(1+p_q)+ρ`). -/
theorem prop_cleanK1 {r m rho : ℕ} {Δ : Finset ℕ} (h : CleanAlloc r m rho Δ)
    (hK : Δ.card = 1) :
    let S := allocNS r m rho Δ h
    S.W = (r : ℤ) ^ 2 * (S.p S.q : ℤ) + (S.rho : ℤ) ∧ 0 ≤ S.W := by
  intro S
  let D := allocCleanInvariantData h
  obtain ⟨α, hα⟩ := Finset.card_eq_one.mp hK
  have ha : ∀ s : ℕ, 1 ≤ s → D.a s = 1 := by
    intro s hs
    show (Paper9.sumSetN Δ s).card = 1
    rw [hα]
    exact card_sumSetN_singleton α s
  have hK' : D.K = 1 := hK
  exact prop_cleanK1_of_data S D hK' ha

/-- **Paper 10, `prop:cleanK2`**: every clean allocation with `K = 2`
satisfies Wilf's inequality, from the explicit recalled FGH input. -/
theorem prop_cleanK2 (hFGH : RecFGH) {r m rho : ℕ} {Δ : Finset ℕ}
    (h : CleanAlloc r m rho Δ) (hK : Δ.card = 2) :
    let S := allocNS r m rho Δ h
    S.W = (S.p S.q : ℤ) * twoPointT r + (S.rho : ℤ) - (r.choose 2 : ℤ) ∧
      0 ≤ S.W := by
  intro S
  let D := allocCleanInvariantData h
  have ha : ∀ s : ℕ, D.a s = (Paper9.sumSetN Δ s).card := fun s => rfl
  have hK' : D.K = 2 := hK
  exact prop_cleanK2_of_data hFGH S D Δ hK' ha

end Paper10
end NumericalSemigroup
