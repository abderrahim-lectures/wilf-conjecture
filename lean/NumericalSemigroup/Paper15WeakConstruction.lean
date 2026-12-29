import NumericalSemigroup.Paper15Const3Construction
/-!
# Direct construction of the weak constant-three family
-/

open scoped BigOperators
open Finset

namespace NumericalSemigroup
namespace Paper15

noncomputable section

/-- `〈m,…,m+A〉 ∪ [qm-ρ,∞)` with `m=τ+ρ`. -/
def weakNS (q A rho : ℕ) (hq : 4 ≤ q) (hA : 1 ≤ A) : NS :=
  let m := const3Tau q A + rho
  have hm : 0 < m := by unfold m const3Tau; omega
  have hm2 : 2 ≤ m := by unfold m const3Tau; omega
  have hmC : m ≤ q * m - rho := by
    have hrho : rho < m := by unfold m const3Tau; omega
    have hmul : 2 * m ≤ q * m := Nat.mul_le_mul_right m (by omega)
    omega
  have hC : 2 ≤ q * m - rho := by omega
  AperyCertificate.ofGenerators m hm hm2 (intervalGens m A)
    (fun _ hg => intervalGens_ge hg) (intervalGens_mem_mult m A)
    (q * m - rho) hC hmC

lemma mem_weakNS {q A rho : ℕ} (hq : 4 ≤ q) (hA : 1 ≤ A) {x : ℕ} :
    x ∈ weakNS q A rho hq hA ↔
      AperyCertificate.InMonoid (intervalGens (const3Tau q A + rho) A) x ∨
        q * (const3Tau q A + rho) - rho ≤ x := Iff.rfl

lemma weak_bounds (q A rho : ℕ) (hq : 4 ≤ q) (hA : 1 ≤ A) :
    0 < const3Tau q A + rho ∧ 2 ≤ const3Tau q A + rho ∧
      2 ≤ q * (const3Tau q A + rho) - rho ∧
      const3Tau q A + rho ≤ q * (const3Tau q A + rho) - rho := by
  let m := const3Tau q A + rho
  have hm : 0 < m := by unfold m const3Tau; omega
  have hm2 : 2 ≤ m := by unfold m const3Tau; omega
  have hrho : rho < m := by unfold m const3Tau; omega
  have hmul : 2 * m ≤ q * m := Nat.mul_le_mul_right m (by omega)
  have hmC : m ≤ q * m - rho := by omega
  dsimp [m] at hm hm2 hmC ⊢
  exact ⟨hm, hm2, by omega, hmC⟩

lemma weakNS_mult (q A rho : ℕ) (hq : 4 ≤ q) (hA : 1 ≤ A) :
    (weakNS q A rho hq hA).mult = const3Tau q A + rho := by
  have hb := weak_bounds q A rho hq hA
  unfold weakNS
  exact AperyCertificate.mult_ofGenerators (const3Tau q A + rho) hb.1 hb.2.1
    (intervalGens (const3Tau q A + rho) A) (fun _ hg => intervalGens_ge hg)
    (intervalGens_mem_mult (const3Tau q A + rho) A)
    (q * (const3Tau q A + rho) - rho) hb.2.2.1 hb.2.2.2

lemma weakNS_gap (q A rho : ℕ) (hq : 4 ≤ q) (hA : 1 ≤ A) :
    q * (const3Tau q A + rho) - rho - 1 ∉
      AperyCertificate.genCarrier (intervalGens (const3Tau q A + rho) A)
        (q * (const3Tau q A + rho) - rho) := by
  let m := const3Tau q A + rho
  let C := q * m - rho
  have hb := weak_bounds q A rho hq hA
  have hrho : rho < m := by unfold m const3Tau; omega
  have hq1 : 1 ≤ q := by omega
  have hpred := pred_mul_add m q hq1
  dsimp [m] at hpred
  have hCform : C - 1 = (q - 1) * m + const3Tau q A - 1 := by
    dsimp [C, m]
    omega
  intro hx
  rcases hx with hmono | htail
  · obtain ⟨k, s, hrep, hs⟩ := interval_inMonoid_rep hmono
    change C - 1 = k * m + s at hrep
    by_cases hk : q ≤ k
    · have hmul : q * m ≤ k * m := Nat.mul_le_mul_right _ hk
      have hqm : m ≤ q * m := by
        calc
          m = 1 * m := by simp
          _ ≤ q * m := Nat.mul_le_mul_right m hq1
      have hqmpos : 0 < q * m := by
        have hmpos := hb.1
        omega
      dsimp [C] at hrep
      omega
    · have hk' : k ≤ q - 1 := by omega
      by_cases hk2 : k ≤ q - 2
      · have hoff : k * m + s ≤ k * (m + A) := by
          have hadd := Nat.add_le_add_left hs (k * m)
          nlinarith
        have hmul : k * (m + A) ≤ (q - 2) * (m + A) :=
          Nat.mul_le_mul_right _ hk2
        have hbig : (q - 2) * (m + A) + (q * A + rho + 3) = C - 1 := by
          have hq2 : 2 ≤ q := by omega
          have hZ : (((q - 2) * (m + A) + (q * A + rho + 3) : ℕ) : ℤ) =
              ((C - 1 : ℕ) : ℤ) := by
            have hrhoC : rho ≤ q * m := by
              have hqm : m ≤ q * m := by
                calc
                  m = 1 * m := by simp
                  _ ≤ q * m := Nat.mul_le_mul_right m hq1
              omega
            have hrho1 : 1 ≤ q * m - rho := by
              have hb2 := hb.2.2.1
              change 1 ≤ q * (const3Tau q A + rho) - rho
              omega
            dsimp [C]
            rw [Nat.cast_sub hrho1, Nat.cast_sub hrhoC, Nat.cast_sub hq2]
            push_cast
            dsimp [m]
            unfold const3Tau
            push_cast
            rw [Nat.cast_sub hq1]
            push_cast
            ring
          exact_mod_cast hZ
        omega
      · have hkq : k = q - 1 := by omega
        subst k
        have htau : s = const3Tau q A - 1 := by omega
        have htauf : const3Tau q A = (q - 1) * A + 2 := rfl
        omega
  · have hb2 := hb.2.2.1
    omega

lemma weakNS_conductor (q A rho : ℕ) (hq : 4 ≤ q) (hA : 1 ≤ A) :
    (weakNS q A rho hq hA).conductor = q * (const3Tau q A + rho) - rho := by
  have hb := weak_bounds q A rho hq hA
  unfold weakNS
  exact AperyCertificate.conductor_ofGenerators (const3Tau q A + rho) hb.1 hb.2.1
    (intervalGens (const3Tau q A + rho) A) (fun _ hg => intervalGens_ge hg)
    (intervalGens_mem_mult (const3Tau q A + rho) A)
    (q * (const3Tau q A + rho) - rho) hb.2.2.1 hb.2.2.2
    (weakNS_gap q A rho hq hA)

lemma weakNS_depth (q A rho : ℕ) (hq : 4 ≤ q) (hA : 1 ≤ A) :
    (weakNS q A rho hq hA).q = q := by
  have hb := weak_bounds q A rho hq hA
  unfold weakNS
  rw [AperyCertificate.q_ofGenerators (const3Tau q A + rho) hb.1 hb.2.1
    (intervalGens (const3Tau q A + rho) A) (fun _ hg => intervalGens_ge hg)
    (intervalGens_mem_mult (const3Tau q A + rho) A)
    (q * (const3Tau q A + rho) - rho) hb.2.2.1 hb.2.2.2
    (weakNS_gap q A rho hq hA)]
  apply Nat.div_eq_of_lt_le
  · have hrho : rho < const3Tau q A + rho := by unfold const3Tau; omega
    omega
  · rw [Nat.add_mul, Nat.one_mul]
    have hrho : rho < const3Tau q A + rho := by unfold const3Tau; omega
    omega

lemma weakNS_rho (q A rho : ℕ) (hq : 4 ≤ q) (hA : 1 ≤ A) :
    (weakNS q A rho hq hA).rho = rho := by
  unfold NS.rho
  rw [weakNS_depth, weakNS_mult, weakNS_conductor]
  have hrho : rho < const3Tau q A + rho := by unfold const3Tau; omega
  have hb := weak_bounds q A rho hq hA
  omega

/-- Every primitive element is Apéry if it exceeds the multiplicity. -/
lemma primitive_mem_apery_of_gt_mult {S : NS} {x : ℕ}
    (hp : S.IsPrimitive x) (hx : S.mult < x) : x ∈ S.apery := by
  apply S.mem_apery.mpr
  refine ⟨hp.1, Or.inr ?_⟩
  intro hxm
  exact hp.2.2 S.mult (x - S.mult) S.mult_mem hxm S.mult_pos (by omega) (by omega)


lemma weak_A_lt_mult (q A rho : ℕ) (hq : 4 ≤ q) : A < const3Tau q A + rho := by
  have hmul : 3 * A ≤ (q - 1) * A := Nat.mul_le_mul_right A (by omega)
  unfold const3Tau
  omega

lemma weakNS_not_primitive_of_rep {q A rho x k s : ℕ} (hq : 4 ≤ q) (hA : 1 ≤ A)
    (hk : 2 ≤ k) (hx : x = k * (const3Tau q A + rho) + s) (hs : s ≤ k * A) :
    ¬ (weakNS q A rho hq hA).IsPrimitive x := by
  obtain ⟨l, hlen, hl, hsum⟩ := interval_inMonoid_of_bound
    (m := const3Tau q A + rho) hs
  have hlne : l ≠ [] := by
    intro hnil
    subst l
    simp at hlen
    omega
  obtain ⟨g, t, rfl⟩ := List.exists_cons_of_ne_nil hlne
  have hg : g ∈ intervalGens (const3Tau q A + rho) A := hl g (by simp)
  have ht : ∀ z ∈ t, z ∈ intervalGens (const3Tau q A + rho) A := by
    intro z hz
    exact hl z (by simp [hz])
  have hsplit : x = g + t.sum := by
    simp only [List.sum_cons] at hsum
    exact hx.trans hsum.symm
  intro hp
  have hgS : g ∈ weakNS q A rho hq hA :=
    mem_weakNS hq hA |>.mpr (Or.inl (AperyCertificate.InMonoid.of_mem hg))
  have htS : t.sum ∈ weakNS q A rho hq hA :=
    mem_weakNS hq hA |>.mpr (Or.inl ⟨t, ht, rfl⟩)
  have hgpos : 0 < g := by
    have := intervalGens_ge hg
    have hb := weak_bounds q A rho hq hA
    omega
  have htpos : 0 < t.sum := by
    have hlen_t : 1 ≤ t.length := by
      simp only [List.length_cons] at hlen
      omega
    have htne : t ≠ [] := by
      intro hnil
      subst t
      simp at hlen
      omega
    obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil t htne
    have hzge := intervalGens_ge (ht z hz)
    have hzle := List.le_sum_of_mem hz
    have hb := weak_bounds q A rho hq hA
    omega
  exact hp.2.2 g t.sum hgS htS hgpos htpos hsplit

lemma weakNS_left_primitive_iff {q A rho x : ℕ} (hq : 4 ≤ q) (hA : 1 ≤ A) :
    x ∈ (weakNS q A rho hq hA).Pleft ↔ ∃ d ≤ A, x = const3Tau q A + rho + d := by
  rw [(weakNS q A rho hq hA).mem_Pleft]
  constructor
  · rintro ⟨hx, hxc⟩
    have hp := (weakNS q A rho hq hA).mem_primitives.mp hx
    rw [weakNS_conductor] at hxc
    rcases mem_weakNS hq hA |>.mp hp.1 with hmono | htail
    · obtain ⟨k, s, hrep, hs⟩ := interval_inMonoid_rep hmono
      have hk : k = 1 := by
        by_cases hk0 : k = 0
        · subst k
          simp at hrep
          have := hp.2.1
          omega
        · have hk2 : k < 2 := by
            by_contra hge
            exact weakNS_not_primitive_of_rep hq hA (by omega) hrep hs hp
          omega
      subst k
      exact ⟨s, by simpa using hs, by simpa using hrep⟩
    · omega
  · rintro ⟨d, hd, rfl⟩
    have hb := weak_bounds q A rho hq hA
    have hma := weak_A_lt_mult q A rho hq
    have hgS : const3Tau q A + rho + d ∈ weakNS q A rho hq hA := by
      apply mem_weakNS hq hA |>.mpr
      left
      apply AperyCertificate.InMonoid.of_mem
      exact mem_intervalGens.mpr ⟨d, hd, rfl⟩
    have hp : (weakNS q A rho hq hA).IsPrimitive (const3Tau q A + rho + d) := by
      refine ⟨hgS, by omega, ?_⟩
      intro y z hy hz hypos hzpos hsum
      have hym : const3Tau q A + rho ≤ y := by
        rw [← weakNS_mult q A rho hq hA]
        exact (weakNS q A rho hq hA).mult_le hy hypos
      have hzm : const3Tau q A + rho ≤ z := by
        rw [← weakNS_mult q A rho hq hA]
        exact (weakNS q A rho hq hA).mult_le hz hzpos
      omega
    have hxc : const3Tau q A + rho + d < (weakNS q A rho hq hA).conductor := by
      rw [weakNS_conductor]
      have hmul : 3 * (const3Tau q A + rho) ≤ q * (const3Tau q A + rho) :=
        Nat.mul_le_mul_right _ (by omega)
      have hrho : rho < const3Tau q A + rho := by unfold const3Tau; omega
      omega
    exact ⟨(weakNS q A rho hq hA).mem_primitives.mpr hp, hxc⟩

lemma weakNS_Pleft (q A rho : ℕ) (hq : 4 ≤ q) (hA : 1 ≤ A) :
    (weakNS q A rho hq hA).Pleft =
      Finset.Icc (const3Tau q A + rho) (const3Tau q A + rho + A) := by
  ext x
  rw [weakNS_left_primitive_iff hq hA, Finset.mem_Icc]
  constructor
  · rintro ⟨d, hd, rfl⟩
    omega
  · intro hx
    exact ⟨x - (const3Tau q A + rho), by omega, by omega⟩

lemma weakNS_nLeft (q A rho : ℕ) (hq : 4 ≤ q) (hA : 1 ≤ A) :
    nLeft (weakNS q A rho hq hA) = A + 1 := by
  unfold nLeft
  rw [weakNS_Pleft, Nat.card_Icc]
  omega

lemma weakNS_levelOne (q A rho : ℕ) (hq : 4 ≤ q) (hA : 1 ≤ A) :
    IsLevelOneConcentrated (weakNS q A rho hq hA) := by
  refine ⟨Finset.Icc 1 A, ?_, ?_, ?_⟩
  · rw [Nat.card_Icc]
    omega
  · intro d hd
    rw [Finset.mem_Icc] at hd
    rw [weakNS_mult, weakNS_rho]
    have hma := weak_A_lt_mult q A rho hq
    have htau : const3Tau q A + rho - rho = const3Tau q A := by omega
    rw [htau]
    have hmul : 1 * A ≤ (q - 1) * A := Nat.mul_le_mul_right A (by omega)
    unfold const3Tau at hma ⊢
    omega
  · rw [weakNS_Pleft, weakNS_mult]
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
    constructor
    · intro hx
      by_cases hxm : x = const3Tau q A + rho
      · exact Or.inl hxm
      · exact Or.inr ⟨x - (const3Tau q A + rho), ⟨by omega, by omega⟩, by omega⟩
    · rintro (rfl | ⟨d, hd, rfl⟩)
      · exact ⟨le_rfl, by omega⟩
      · exact ⟨by omega, by omega⟩

lemma weakNS_conductor_pred (q A rho : ℕ) (hq : 4 ≤ q) :
    q * (const3Tau q A + rho) - rho =
      (q - 1) * (const3Tau q A + rho) + const3Tau q A := by
  have hq1 : 1 ≤ q := by omega
  have hpred := pred_mul_add (const3Tau q A + rho) q hq1
  have hrho : rho < const3Tau q A + rho := by unfold const3Tau; omega
  omega

lemma weakNS_sub_mult_not_mem_of_lower {q A rho k s : ℕ}
    (hq : 4 ≤ q) (hA : 1 ≤ A) (hk : 1 ≤ k) (hkq : k < q)
    (hs : s ≤ k * A) (hslt : s < const3Tau q A)
    (hlower : (k - 1) * A < s) :
    k * (const3Tau q A + rho) + s - (const3Tau q A + rho) ∉
      weakNS q A rho hq hA := by
  have hm : 0 < const3Tau q A + rho := by unfold const3Tau; omega
  have hpred := pred_mul_add (const3Tau q A + rho) k hk
  have hsub : k * (const3Tau q A + rho) + s - (const3Tau q A + rho) =
      (k - 1) * (const3Tau q A + rho) + s := by omega
  rw [hsub]
  have hC := weakNS_conductor_pred q A rho hq
  have hkq' : k ≤ q - 1 := by omega
  have hmul : k * (const3Tau q A + rho) ≤ (q - 1) * (const3Tau q A + rho) :=
    Nat.mul_le_mul_right _ hkq'
  have hupper : (k - 1) * (const3Tau q A + rho) + s <
      q * (const3Tau q A + rho) - rho := by omega
  intro hx
  rcases mem_weakNS hq hA |>.mp hx with hmono | htail
  · obtain ⟨k', s', hrep, hs'⟩ := interval_inMonoid_rep hmono
    have hk'lt : k' < q := by
      by_contra hge
      have hmul' : q * (const3Tau q A + rho) ≤ k' * (const3Tau q A + rho) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have hs'lt : s' < const3Tau q A := by
      by_cases hk'q : k' = q - 1
      · subst k'
        omega
      · have hk2 : k' ≤ q - 2 := by omega
        have hle : k' * A ≤ (q - 2) * A := Nat.mul_le_mul_right A hk2
        have hmono : (q - 2) * A ≤ (q - 1) * A :=
          Nat.mul_le_mul_right A (by omega)
        unfold const3Tau at hslt ⊢
        omega
    have hslt_m : s < const3Tau q A + rho := by omega
    have hs'lt_m : s' < const3Tau q A + rho := by omega
    have huniq := interval_rep_unique hm hslt_m hs'lt_m hrep
    rcases huniq with ⟨rfl, rfl⟩
    omega
  · omega

lemma weakNS_apery_below_iff {q A rho x : ℕ} (hq : 4 ≤ q) (hA : 1 ≤ A) :
    x ∈ (weakNS q A rho hq hA).apery ∧
        x < q * (const3Tau q A + rho) - rho ↔
      ∃ k s : ℕ, x = k * (const3Tau q A + rho) + s ∧ k < q ∧
        s < const3Tau q A ∧ s ≤ k * A ∧ (k = 0 ∨ (k - 1) * A < s) := by
  constructor
  · rintro ⟨hx, hxc⟩
    have hx' := (weakNS q A rho hq hA).mem_apery.mp hx
    rcases mem_weakNS hq hA |>.mp hx'.1 with hmono | htail
    · obtain ⟨k, s, hrep, hs⟩ := interval_inMonoid_rep hmono
      have hkq : k < q := by
        by_contra hge
        have hmul : q * (const3Tau q A + rho) ≤ k * (const3Tau q A + rho) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      have hC := weakNS_conductor_pred q A rho hq
      have hslt : s < const3Tau q A := by
        by_cases hkqeq : k = q - 1
        · subst k
          omega
        · have hk2 : k ≤ q - 2 := by omega
          have hle : k * A ≤ (q - 2) * A := Nat.mul_le_mul_right A hk2
          have hmono : (q - 2) * A ≤ (q - 1) * A :=
            Nat.mul_le_mul_right A (by omega)
          unfold const3Tau at hC ⊢
          omega
      refine ⟨k, s, hrep, hkq, hslt, hs, ?_⟩
      by_cases hk : k = 0
      · exact Or.inl hk
      · right
        by_contra hlower
        have hsle : s ≤ (k - 1) * A := by omega
        have hk1 : 1 ≤ k := by omega
        have hpred := pred_mul_add (const3Tau q A + rho) k hk1
        have hsub : x - (const3Tau q A + rho) =
            (k - 1) * (const3Tau q A + rho) + s := by omega
        have hxmS : x - (const3Tau q A + rho) ∈ weakNS q A rho hq hA := by
          rw [hsub]
          apply mem_weakNS hq hA |>.mpr
          exact Or.inl (interval_inMonoid_iff.mpr ⟨k - 1, s, rfl, hsle⟩)
        have hxmnot := hx'.2.resolve_left (by
          rw [weakNS_mult]
          omega)
        rw [weakNS_mult] at hxmnot
        exact hxmnot hxmS
    · omega
  · rintro ⟨k, s, rfl, hkq, hslt, hs, hcase⟩
    have hxS : k * (const3Tau q A + rho) + s ∈ weakNS q A rho hq hA :=
      mem_weakNS hq hA |>.mpr (Or.inl (interval_inMonoid_iff.mpr ⟨k, s, rfl, hs⟩))
    have hC := weakNS_conductor_pred q A rho hq
    have hkq' : k ≤ q - 1 := by omega
    have hmul : k * (const3Tau q A + rho) ≤ (q - 1) * (const3Tau q A + rho) :=
      Nat.mul_le_mul_right _ hkq'
    refine ⟨?_, by omega⟩
    apply (weakNS q A rho hq hA).mem_apery.mpr
    refine ⟨hxS, ?_⟩
    by_cases hk : k = 0
    · left
      subst k
      simp only [Nat.zero_mul, Nat.zero_add]
      rw [weakNS_mult]
      have htau : const3Tau q A ≤ const3Tau q A + rho := by omega
      omega
    · right
      rw [weakNS_mult]
      exact weakNS_sub_mult_not_mem_of_lower hq hA (by omega) hkq hs hslt (by omega)

lemma weakNS_Xlevel_of_lt (q A rho j : ℕ) (hq : 4 ≤ q) (hA : 1 ≤ A)
    (hj : 1 ≤ j) (hjq : j < q) :
    (weakNS q A rho hq hA).Xlevel j =
      (Finset.Ioc ((j - 1) * A) (j * A)).image
        (fun s => j * (const3Tau q A + rho) + s) := by
  ext x
  rw [(weakNS q A rho hq hA).mem_Xlevel]
  constructor
  · rintro ⟨hx, hlev⟩
    have hxc : x < q * (const3Tau q A + rho) - rho := by
      unfold NS.inLevel at hlev
      rw [weakNS_mult, weakNS_rho] at hlev
      have hmul : (j + 1) * (const3Tau q A + rho) ≤
          q * (const3Tau q A + rho) := Nat.mul_le_mul_right _ (by omega)
      omega
    obtain ⟨k, s, hrep, hkq, hslt, hs, hcase⟩ :=
      (weakNS_apery_below_iff hq hA).mp ⟨hx, hxc⟩
    have hsrho : s + rho < const3Tau q A + rho := by omega
    unfold NS.inLevel at hlev
    rw [weakNS_mult, weakNS_rho] at hlev
    have hkb : k * (const3Tau q A + rho) ≤ x + rho ∧
        x + rho < (k + 1) * (const3Tau q A + rho) := by
      rw [hrep, Nat.add_mul, Nat.one_mul]
      omega
    have hkj : k = j := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmul : (k + 1) * (const3Tau q A + rho) ≤
            j * (const3Tau q A + rho) := Nat.mul_le_mul_right _ (by omega)
        omega
      · have hmul : (j + 1) * (const3Tau q A + rho) ≤
            k * (const3Tau q A + rho) := Nat.mul_le_mul_right _ (by omega)
        omega
    subst j
    apply Finset.mem_image.mpr
    refine ⟨s, ?_, by simpa using hrep.symm⟩
    rw [Finset.mem_Ioc]
    exact ⟨by omega, hs⟩
  · intro hx
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_Ioc] at hs
    have hslt : s < const3Tau q A := by
      have hle : j * A ≤ (q - 1) * A := Nat.mul_le_mul_right A (by omega)
      unfold const3Tau
      omega
    have hap : j * (const3Tau q A + rho) + s ∈ (weakNS q A rho hq hA).apery := by
      have hC : j * (const3Tau q A + rho) + s < q * (const3Tau q A + rho) - rho := by
        have hCform := weakNS_conductor_pred q A rho hq
        have hmul : j * (const3Tau q A + rho) ≤
            (q - 1) * (const3Tau q A + rho) := Nat.mul_le_mul_right _ (by omega)
        omega
      exact (weakNS_apery_below_iff hq hA).mpr
        ⟨j, s, rfl, hjq, hslt, hs.2, Or.inr hs.1⟩ |>.1
    refine ⟨hap, ?_⟩
    unfold NS.inLevel
    rw [weakNS_mult, weakNS_rho]
    rw [Nat.add_mul, Nat.one_mul]
    omega

lemma weakNS_Xlevel_card_of_lt (q A rho j : ℕ) (hq : 4 ≤ q) (hA : 1 ≤ A)
    (hj : 1 ≤ j) (hjq : j < q) :
    ((weakNS q A rho hq hA).Xlevel j).card = A := by
  rw [weakNS_Xlevel_of_lt q A rho j hq hA hj hjq]
  rw [Finset.card_image_of_injective]
  · rw [Nat.card_Ioc]
    have hpred := pred_mul_add A j hj
    omega
  · intro x y hxy
    exact Nat.add_left_cancel hxy

lemma weakNS_alpha_of_lt (q A rho j : ℕ) (hq : 4 ≤ q) (hA : 1 ≤ A)
    (hj : 1 ≤ j) (hjq : j < q) :
    (weakNS q A rho hq hA).alpha j = A := by
  unfold NS.alpha
  rw [weakNS_depth]
  simp only [if_pos hjq]
  exact weakNS_Xlevel_card_of_lt q A rho j hq hA hj (by omega)

lemma weakNS_alpha_zero (q A rho : ℕ) (hq : 4 ≤ q) (hA : 1 ≤ A) :
    (weakNS q A rho hq hA).alpha 0 = 1 := by
  have hqS : 2 ≤ (weakNS q A rho hq hA).q := by rw [weakNS_depth]; omega
  exact (Paper9.prop_45 (weakNS q A rho hq hA) hqS).2.2

lemma weakNS_Lcard (q A rho : ℕ) (hq : 4 ≤ q) (hA : 1 ≤ A) :
    Lcard (weakNS q A rho hq hA) = const3L q A := by
  have hqS : 2 ≤ (weakNS q A rho hq hA).q := by rw [weakNS_depth]; omega
  have h45 := Paper9.prop_45 (weakNS q A rho hq hA) hqS
  have hsplit := Finset.sum_range_succ'
    (fun i => (q - i) * (weakNS q A rho hq hA).alpha i) (q - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ q)] at hsplit
  unfold Lcard
  rw [h45.2.1, weakNS_depth, hsplit, weakNS_alpha_zero]
  have hsum : (∑ i ∈ Finset.range (q - 1),
      (q - (i + 1)) * (weakNS q A rho hq hA).alpha (i + 1)) =
      ∑ i ∈ Finset.range (q - 1), (q - (i + 1)) * A := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i < q - 1 := Finset.mem_range.mp hi
    rw [weakNS_alpha_of_lt q A rho (i + 1) hq hA (by omega) (by omega)]
  rw [hsum, ← Finset.sum_mul, const3_sum_weights q (by omega)]
  simp only [Nat.sub_zero, mul_one]
  unfold const3L
  ring


/-- The exceptional top point `qm+τ-1 = c+m-1`. -/
def weakStar (q A rho : ℕ) : ℕ :=
  q * (const3Tau q A + rho) + (const3Tau q A - 1)

/-- The small tail points `c+r`, `0 ≤ r < ρ`. -/
def weakSmallTop (q A rho : ℕ) : Finset ℕ :=
  (Finset.range rho).image (fun r => q * (const3Tau q A + rho) - rho + r)

/-- The complete top Apéry set. -/
def weakTop (q A rho : ℕ) : Finset ℕ :=
  weakSmallTop q A rho ∪ {weakStar q A rho}

lemma weakStar_eq (q A rho : ℕ) (hq : 4 ≤ q) (hA : 1 ≤ A) :
    weakStar q A rho = q * (const3Tau q A + rho) - rho +
      (const3Tau q A + rho) - 1 := by
  have hb := weak_bounds q A rho hq hA
  unfold weakStar const3Tau at hb ⊢
  omega

lemma weakSmallTop_mem (q A rho r : ℕ) (hr : r < rho) :
    q * (const3Tau q A + rho) - rho + r ∈ weakSmallTop q A rho := by
  exact Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hr, rfl⟩

lemma weakStar_mem_top (q A rho : ℕ) : weakStar q A rho ∈ weakTop q A rho := by
  exact Finset.mem_union_right _ (Finset.mem_singleton_self _)

lemma weakSmallTop_mem_top {q A rho x : ℕ} (hx : x ∈ weakSmallTop q A rho) :
    x ∈ weakTop q A rho := Finset.mem_union_left _ hx

lemma weakNS_star_sub_not_mem (q A rho : ℕ) (hq : 4 ≤ q) (hA : 1 ≤ A) :
    weakStar q A rho - (const3Tau q A + rho) ∉ weakNS q A rho hq hA := by
  have hm : 0 < const3Tau q A + rho := by unfold const3Tau; omega
  have hpred := pred_mul_add (const3Tau q A + rho) q (by omega)
  have hsub : weakStar q A rho - (const3Tau q A + rho) =
      (q - 1) * (const3Tau q A + rho) + (const3Tau q A - 1) := by
    unfold weakStar const3Tau at hpred ⊢
    omega
  rw [hsub]
  have hC := weakNS_conductor_pred q A rho hq
  have hupper : (q - 1) * (const3Tau q A + rho) + (const3Tau q A - 1) <
      q * (const3Tau q A + rho) - rho := by
    unfold const3Tau at hC ⊢
    omega
  intro hx
  rcases mem_weakNS hq hA |>.mp hx with hmono | htail
  · obtain ⟨k, s, hrep, hs⟩ := interval_inMonoid_rep hmono
    have hkq : k < q := by
      by_contra hge
      have hmul : q * (const3Tau q A + rho) ≤ k * (const3Tau q A + rho) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have hslt : s < const3Tau q A := by
      by_cases hkqeq : k = q - 1
      · subst k
        omega
      · have hk2 : k ≤ q - 2 := by omega
        have hle : k * A ≤ (q - 2) * A := Nat.mul_le_mul_right A hk2
        have hmono : (q - 2) * A ≤ (q - 1) * A := Nat.mul_le_mul_right A (by omega)
        unfold const3Tau at hC ⊢
        omega
    have htau_lt : const3Tau q A - 1 < const3Tau q A + rho := by
      unfold const3Tau
      omega
    have hslt_m : s < const3Tau q A + rho := by omega
    have huniq := interval_rep_unique hm htau_lt hslt_m hrep
    rcases huniq with ⟨rfl, rfl⟩
    unfold const3Tau at hs
    omega
  · omega

lemma weakNS_star_apery (q A rho : ℕ) (hq : 4 ≤ q) (hA : 1 ≤ A) :
    weakStar q A rho ∈ (weakNS q A rho hq hA).apery := by
  apply (weakNS q A rho hq hA).mem_apery.mpr
  constructor
  · apply mem_weakNS hq hA |>.mpr
    right
    have hb := weak_bounds q A rho hq hA
    unfold weakStar
    omega
  · right
    rw [weakNS_mult]
    exact weakNS_star_sub_not_mem q A rho hq hA

lemma weakNS_star_not_primitive (q A rho : ℕ) (hq : 4 ≤ q) (hA : 1 ≤ A) :
    weakStar q A rho ∉ (weakNS q A rho hq hA).primitives := by
  intro hx
  have hp := (weakNS q A rho hq hA).mem_primitives.mp hx
  let m := const3Tau q A + rho
  let y := m + 1
  let z := (q - 1) * m + (q - 1) * A
  have hyS : y ∈ weakNS q A rho hq hA := by
    apply mem_weakNS hq hA |>.mpr
    left
    apply AperyCertificate.InMonoid.of_mem
    exact mem_intervalGens.mpr ⟨1, hA, rfl⟩
  have hzS : z ∈ weakNS q A rho hq hA := by
    apply mem_weakNS hq hA |>.mpr
    left
    exact interval_inMonoid_iff.mpr ⟨q - 1, (q - 1) * A, rfl, le_rfl⟩
  have hypos : 0 < y := by dsimp [y, m]; unfold const3Tau; omega
  have hzpos : 0 < z := by
    dsimp [z, m]
    have hqpos : 0 < q - 1 := by omega
    have hmpos : 0 < const3Tau q A + rho := by unfold const3Tau; omega
    positivity
  have hsum : weakStar q A rho = y + z := by
    have hq1 : 1 ≤ q := by omega
    have htau : 1 ≤ (q - 1) * A + 2 := by omega
    have hZ : ((weakStar q A rho : ℕ) : ℤ) = ((y + z : ℕ) : ℤ) := by
      dsimp [y, z, m]
      unfold weakStar const3Tau
      push_cast
      rw [Nat.cast_sub hq1]
      push_cast
      ring
    exact_mod_cast hZ
  exact hp.2.2 y z hyS hzS hypos hzpos hsum

lemma weakNS_small_primitive {q A rho x : ℕ} (hq : 4 ≤ q) (hA : 1 ≤ A)
    (hx : x ∈ weakSmallTop q A rho) : (weakNS q A rho hq hA).IsPrimitive x := by
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
  have hrr : r < rho := Finset.mem_range.mp hr
  let m := const3Tau q A + rho
  let C := q * m - rho
  have hb := weak_bounds q A rho hq hA
  have hrho : rho < m := by unfold m const3Tau; omega
  have hxS : C + r ∈ weakNS q A rho hq hA := by
    apply mem_weakNS hq hA |>.mpr
    exact Or.inr (by dsimp [C, m]; omega)
  refine ⟨hxS, ?_, ?_⟩
  · have hb2 := hb.2.2.1
    omega
  intro y z hyS hzS hypos hzpos hsum
  change C + r = y + z at hsum
  have hym : m ≤ y := by
    change const3Tau q A + rho ≤ y
    rw [← weakNS_mult q A rho hq hA]
    exact (weakNS q A rho hq hA).mult_le hyS hypos
  have hzm : m ≤ z := by
    change const3Tau q A + rho ≤ z
    rw [← weakNS_mult q A rho hq hA]
    exact (weakNS q A rho hq hA).mult_le hzS hzpos
  have hyc : y < C := by
    by_contra hge
    have hge' : C ≤ y := Nat.le_of_not_gt hge
    omega
  have hzc : z < C := by
    by_contra hge
    have hge' : C ≤ z := Nat.le_of_not_gt hge
    omega
  rcases mem_weakNS hq hA |>.mp hyS with hy | hy
  · rcases mem_weakNS hq hA |>.mp hzS with hz | hz
    · obtain ⟨k1, s1, hyrep, hs1⟩ := interval_inMonoid_rep hy
      obtain ⟨k2, s2, hzrep, hs2⟩ := interval_inMonoid_rep hz
      have hk1 : 1 ≤ k1 := by
        by_contra hk0
        have : k1 = 0 := by omega
        subst k1
        simp at hyrep
        omega
      have hk2 : 1 ≤ k2 := by
        by_contra hk0
        have : k2 = 0 := by omega
        subst k2
        simp at hzrep
        omega
      have hrep : C + r = (k1 + k2) * m + (s1 + s2) := by
        rw [hsum, hyrep, hzrep]
        ring
      have hkq : k1 + k2 = q - 1 := by
        by_contra hne
        by_cases hhigh : q ≤ k1 + k2
        · by_cases heq : k1 + k2 = q
          · have hge : q * m ≤ (k1 + k2) * m :=
              Nat.mul_le_mul_right _ (le_of_eq heq.symm)
            dsimp [C] at hrep
            omega
          · have hge : q + 1 ≤ k1 + k2 := by omega
            have hmul : (q + 1) * m ≤ (k1 + k2) * m :=
              Nat.mul_le_mul_right _ hge
            dsimp [C] at hrep
            have htop : q * m - rho + r < (q + 1) * m := by
              rw [Nat.add_mul, Nat.one_mul]
              omega
            omega
        · have hlow : k1 + k2 ≤ q - 2 := by omega
          have hoff : (k1 + k2) * m + (s1 + s2) ≤
              (k1 + k2) * (m + A) := by
            have hs : s1 + s2 ≤ (k1 + k2) * A := by
              rw [Nat.add_mul]
              omega
            nlinarith
          have hmul : (k1 + k2) * (m + A) ≤ (q - 2) * (m + A) :=
            Nat.mul_le_mul_right _ hlow
          have hbig : (q - 2) * (m + A) + (q * A + rho + 3) = C - 1 := by
            have hq2 : 2 ≤ q := by omega
            have hq1 : 1 ≤ q := by omega
            have hZ : (((q - 2) * (m + A) + (q * A + rho + 3) : ℕ) : ℤ) =
                ((C - 1 : ℕ) : ℤ) := by
              have hrhoC : rho ≤ q * m := by
                have hqm : m ≤ q * m := by
                  calc
                    m = 1 * m := by simp
                    _ ≤ q * m := Nat.mul_le_mul_right m hq1
                omega
              have hrho1 : 1 ≤ q * m - rho := by
                have hb2 := hb.2.2.1
                change 1 ≤ q * (const3Tau q A + rho) - rho
                omega
              dsimp [C]
              rw [Nat.cast_sub hrho1, Nat.cast_sub hrhoC, Nat.cast_sub hq2]
              push_cast
              dsimp [m]
              unfold const3Tau
              push_cast
              rw [Nat.cast_sub hq1]
              push_cast
              ring
            exact_mod_cast hZ
          omega
      have hsmall : C + r = (q - 1) * m + (const3Tau q A + r) := by
        have hpred := pred_mul_add m q (by omega)
        dsimp [C]
        omega
      rw [hkq] at hrep
      have hs : s1 + s2 ≤ (q - 1) * A := by
        rw [← hkq, Nat.add_mul]
        exact Nat.add_le_add hs1 hs2
      unfold const3Tau at hsmall hs
      omega
    · exact (Nat.not_lt_of_ge hz) hzc
  · exact (Nat.not_lt_of_ge hy) hyc

lemma weakSmallTop_card (q A rho : ℕ) : (weakSmallTop q A rho).card = rho := by
  unfold weakSmallTop
  rw [Finset.card_image_of_injective]
  · exact Finset.card_range rho
  · intro x y hxy
    exact Nat.add_left_cancel hxy

lemma weakSmallTop_not_star {q A rho x : ℕ} (hq : 4 ≤ q) (hA : 1 ≤ A)
    (hx : x ∈ weakSmallTop q A rho) : x ≠ weakStar q A rho := by
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
  have hrr : r < rho := Finset.mem_range.mp hr
  rw [weakStar_eq q A rho hq hA]
  have hrho : rho < const3Tau q A + rho := by unfold const3Tau; omega
  omega


lemma weakNS_small_mem_Xlevel {q A rho x : ℕ} (hq : 4 ≤ q) (hA : 1 ≤ A)
    (hx : x ∈ weakSmallTop q A rho) : x ∈ (weakNS q A rho hq hA).Xlevel q := by
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
  have hrr : r < rho := Finset.mem_range.mp hr
  let m := const3Tau q A + rho
  let C := q * m - rho
  have hp := weakNS_small_primitive hq hA hx
  have hrho : rho < m := by unfold m const3Tau; omega
  have hmc : m < C := by
    have hmul : 3 * m ≤ q * m := Nat.mul_le_mul_right m (by omega)
    dsimp [C]
    omega
  have hap : C + r ∈ (weakNS q A rho hq hA).apery := by
    apply primitive_mem_apery_of_gt_mult hp
    rw [weakNS_mult]
    exact lt_of_lt_of_le hmc (Nat.le_add_right _ _)
  have hlev : (weakNS q A rho hq hA).inLevel q (C + r) := by
    have h := (weakNS q A rho hq hA).inLevel_q_iff.mpr
      (show (weakNS q A rho hq hA).conductor ≤ C + r ∧
        C + r < (weakNS q A rho hq hA).conductor +
          (weakNS q A rho hq hA).mult by
        rw [weakNS_conductor, weakNS_mult]
        change C ≤ C + r ∧ C + r < C + m
        exact ⟨by omega, by omega⟩)
    rwa [weakNS_depth] at h
  exact (weakNS q A rho hq hA).mem_Xlevel.mpr ⟨hap, hlev⟩

lemma weakNS_star_mem_Xlevel (q A rho : ℕ) (hq : 4 ≤ q) (hA : 1 ≤ A) :
    weakStar q A rho ∈ (weakNS q A rho hq hA).Xlevel q := by
  have hlev : (weakNS q A rho hq hA).inLevel q (weakStar q A rho) := by
    have h := (weakNS q A rho hq hA).inLevel_q_iff.mpr
      (show (weakNS q A rho hq hA).conductor ≤ weakStar q A rho ∧
        weakStar q A rho < (weakNS q A rho hq hA).conductor +
          (weakNS q A rho hq hA).mult by
        rw [weakNS_conductor, weakNS_mult, weakStar_eq q A rho hq hA]
        have hb := weak_bounds q A rho hq hA
        have hrho : rho < const3Tau q A + rho := by unfold const3Tau; omega
        omega)
    rwa [weakNS_depth] at h
  exact (weakNS q A rho hq hA).mem_Xlevel.mpr
    ⟨weakNS_star_apery q A rho hq hA, hlev⟩

lemma weakNS_Xlevel_q (q A rho : ℕ) (hq : 4 ≤ q) (hA : 1 ≤ A) :
    (weakNS q A rho hq hA).Xlevel q = weakTop q A rho := by
  ext x
  rw [(weakNS q A rho hq hA).mem_Xlevel]
  constructor
  · rintro ⟨hx, hlev⟩
    have hlev' : (weakNS q A rho hq hA).inLevel (weakNS q A rho hq hA).q x := by
      rwa [weakNS_depth]
    have hxc := (weakNS q A rho hq hA).inLevel_q_iff.mp hlev'
    rw [weakNS_conductor, weakNS_mult] at hxc
    have hx' := (weakNS q A rho hq hA).mem_apery.mp hx
    rcases mem_weakNS hq hA |>.mp hx'.1 with hmono | htail
    · obtain ⟨k, s, hrep, hs⟩ := interval_inMonoid_rep hmono
      have hkq : k = q := by
        have hkle : k ≤ q := by
          by_contra hge
          have hmul : (q + 1) * (const3Tau q A + rho) ≤
              k * (const3Tau q A + rho) := Nat.mul_le_mul_right _ (by omega)
          have htop : x < (q + 1) * (const3Tau q A + rho) := by
            rw [Nat.add_mul, Nat.one_mul]
            omega
          omega
        apply le_antisymm hkle
        by_contra hge
        have hklt : k < q := by omega
        have hkq' : k ≤ q - 1 := by omega
        have hle : k * A ≤ (q - 1) * A := Nat.mul_le_mul_right A hkq'
        have hslt : s < const3Tau q A := by
          unfold const3Tau
          omega
        have hC := weakNS_conductor_pred q A rho hq
        have hmul : k * (const3Tau q A + rho) ≤
            (q - 1) * (const3Tau q A + rho) := Nat.mul_le_mul_right _ hkq'
        omega
      subst k
      have hCadd : q * (const3Tau q A + rho) - rho + (const3Tau q A + rho) =
          q * (const3Tau q A + rho) + const3Tau q A := by
        have hb := weak_bounds q A rho hq hA
        omega
      rw [hCadd] at hxc
      have hslt : s < const3Tau q A := by omega
      have hlower : (q - 1) * A < s := by
        by_contra hle
        have hsle : s ≤ (q - 1) * A := by omega
        have hpred := pred_mul_add (const3Tau q A + rho) q (by omega)
        have hsub : x - (const3Tau q A + rho) =
            (q - 1) * (const3Tau q A + rho) + s := by omega
        have hxmS : x - (const3Tau q A + rho) ∈ weakNS q A rho hq hA := by
          rw [hsub]
          apply mem_weakNS hq hA |>.mpr
          exact Or.inl (interval_inMonoid_iff.mpr ⟨q - 1, s, rfl, hsle⟩)
        have hxmnot := hx'.2.resolve_left (by
          rw [weakNS_mult]
          omega)
        rw [weakNS_mult] at hxmnot
        exact hxmnot hxmS
      have hseq : s = const3Tau q A - 1 := by
        unfold const3Tau at hslt ⊢
        omega
      apply Finset.mem_union_right
      rw [Finset.mem_singleton]
      unfold weakStar
      omega
    · let r := x - (q * (const3Tau q A + rho) - rho)
      have hr : r < const3Tau q A + rho := by dsimp [r]; omega
      by_cases hrs : r < rho
      · apply Finset.mem_union_left
        exact Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hrs, by dsimp [r]; omega⟩
      · have hrge : rho ≤ r := by omega
        have hxrep : x = q * (const3Tau q A + rho) + (r - rho) := by
          have hb := weak_bounds q A rho hq hA
          have hC : q * (const3Tau q A + rho) - rho + rho =
              q * (const3Tau q A + rho) := by
            apply Nat.sub_add_cancel
            have hm : const3Tau q A + rho ≤ q * (const3Tau q A + rho) := by
              calc
                const3Tau q A + rho = 1 * (const3Tau q A + rho) := by simp
                _ ≤ q * (const3Tau q A + rho) := Nat.mul_le_mul_right _ (by omega)
            omega
          dsimp [r]
          omega
        have hslt : r - rho < const3Tau q A := by
          have hrr : r - rho + rho = r := Nat.sub_add_cancel hrge
          omega
        have hlower : (q - 1) * A < r - rho := by
          by_contra hle
          have hsle : r - rho ≤ (q - 1) * A := by omega
          have hpred := pred_mul_add (const3Tau q A + rho) q (by omega)
          have hsub : x - (const3Tau q A + rho) =
              (q - 1) * (const3Tau q A + rho) + (r - rho) := by omega
          have hxmS : x - (const3Tau q A + rho) ∈ weakNS q A rho hq hA := by
            rw [hsub]
            apply mem_weakNS hq hA |>.mpr
            exact Or.inl (interval_inMonoid_iff.mpr ⟨q - 1, r - rho, rfl, hsle⟩)
          have hxmnot := hx'.2.resolve_left (by
            rw [weakNS_mult]
            omega)
          rw [weakNS_mult] at hxmnot
          exact hxmnot hxmS
        have hseq : r - rho = const3Tau q A - 1 := by
          unfold const3Tau at hslt ⊢
          omega
        apply Finset.mem_union_right
        rw [Finset.mem_singleton]
        unfold weakStar
        omega
  · intro hx
    rcases Finset.mem_union.mp hx with hs | hs
    · exact (weakNS q A rho hq hA).mem_Xlevel.mp
        (weakNS_small_mem_Xlevel hq hA hs)
    · rw [Finset.mem_singleton] at hs
      subst x
      exact (weakNS q A rho hq hA).mem_Xlevel.mp
        (weakNS_star_mem_Xlevel q A rho hq hA)

lemma weakNS_Plevel_q (q A rho : ℕ) (hq : 4 ≤ q) (hA : 1 ≤ A) :
    (weakNS q A rho hq hA).Plevel q = weakSmallTop q A rho := by
  ext x
  constructor
  · intro hx
    have hx' := (weakNS q A rho hq hA).mem_Plevel.mp hx
    have hp := (weakNS q A rho hq hA).mem_primitives.mp hx'.2.2
    have hmc : const3Tau q A + rho < q * (const3Tau q A + rho) - rho := by
      have hmul : 3 * (const3Tau q A + rho) ≤ q * (const3Tau q A + rho) :=
        Nat.mul_le_mul_right _ (by omega)
      have hrho : rho < const3Tau q A + rho := by unfold const3Tau; omega
      omega
    have hxc : q * (const3Tau q A + rho) - rho ≤ x := by
      have hlev := hx'.2.1
      have hlev' : (weakNS q A rho hq hA).inLevel (weakNS q A rho hq hA).q x := by
        rwa [weakNS_depth]
      have hc := ((weakNS q A rho hq hA).inLevel_q_iff.mp hlev').1
      rw [weakNS_conductor] at hc
      exact hc
    have hap : x ∈ (weakNS q A rho hq hA).apery := by
      apply primitive_mem_apery_of_gt_mult hp
      rw [weakNS_mult]
      omega
    have hxX : x ∈ (weakNS q A rho hq hA).Xlevel q :=
      (weakNS q A rho hq hA).mem_Xlevel.mpr ⟨hap, hx'.2.1⟩
    rw [weakNS_Xlevel_q q A rho hq hA] at hxX
    rcases Finset.mem_union.mp hxX with hs | hs
    · exact hs
    · rw [Finset.mem_singleton] at hs
      subst x
      exact (weakNS_star_not_primitive q A rho hq hA hx'.2.2).elim
  · intro hx
    have hp := weakNS_small_primitive hq hA hx
    have hxX := weakNS_small_mem_Xlevel hq hA hx
    exact (weakNS q A rho hq hA).mem_Plevel.mpr
      ⟨hp.1, ((weakNS q A rho hq hA).mem_Xlevel.mp hxX).2,
        (weakNS q A rho hq hA).mem_primitives.mpr hp⟩

lemma weakNS_XqMinusP (q A rho : ℕ) (hq : 4 ≤ q) (hA : 1 ≤ A) :
    (weakNS q A rho hq hA).XqMinusP = {weakStar q A rho} := by
  unfold NS.XqMinusP
  rw [weakNS_depth, weakNS_Xlevel_q q A rho hq hA]
  apply Finset.ext
  intro x
  constructor
  · intro hx
    have hxm := Finset.mem_filter.mp hx
    have hxtop := hxm.1
    rw [weakTop] at hxtop
    rcases Finset.mem_union.mp hxtop with hs | hs
    · exfalso
      have hp := weakNS_small_primitive hq hA hs
      exact hxm.2 ((weakNS q A rho hq hA).mem_primitives.mpr hp)
    · exact hs
  · intro hx
    have hxstar : x = weakStar q A rho := Finset.mem_singleton.mp hx
    subst x
    apply Finset.mem_filter.mpr
    exact ⟨weakStar_mem_top q A rho, weakNS_star_not_primitive q A rho hq hA⟩

lemma weakNS_alpha_q (q A rho : ℕ) (hq : 4 ≤ q) (hA : 1 ≤ A) :
    (weakNS q A rho hq hA).alpha q = 1 := by
  have halpha : (weakNS q A rho hq hA).alpha q =
      ((weakNS q A rho hq hA).XqMinusP).card := by
    unfold NS.alpha
    rw [weakNS_depth]
    simp only [lt_irrefl, ↓reduceIte]
  rw [halpha, weakNS_XqMinusP q A rho hq hA]
  simp

lemma weakNS_p_q (q A rho : ℕ) (hq : 4 ≤ q) (hA : 1 ≤ A) :
    (weakNS q A rho hq hA).p q = rho := by
  unfold NS.p
  rw [weakNS_Plevel_q q A rho hq hA, weakSmallTop_card]

lemma weakNS_embeddingDim (q A rho : ℕ) (hq : 4 ≤ q) (hA : 1 ≤ A) :
    (weakNS q A rho hq hA).embeddingDim = A + 1 + rho := by
  have h := (weakNS q A rho hq hA).embeddingDim_eq_Pleft_add_pq
  change (weakNS q A rho hq hA).embeddingDim =
    nLeft (weakNS q A rho hq hA) + (weakNS q A rho hq hA).p (weakNS q A rho hq hA).q at h
  rw [weakNS_depth, weakNS_nLeft, weakNS_p_q] at h
  exact h

/-- Direct realization of every member of the weak family. -/
theorem const3WeakRealization_proved : Const3WeakRealization := by
  intro q A rho hq hA hrho
  let S := weakNS q A rho hq hA
  refine ⟨S, weakNS_depth q A rho hq hA, weakNS_mult q A rho hq hA, ?_, ?_,
    weakNS_levelOne q A rho hq hA, weakNS_nLeft q A rho hq hA,
    weakNS_Lcard q A rho hq hA, ?_, weakNS_embeddingDim q A rho hq hA,
    weakNS_alpha_of_lt q A rho 1 hq hA (by omega) (by omega),
    weakNS_alpha_of_lt q A rho 2 hq hA (by omega) (by omega),
    weakNS_alpha_of_lt q A rho 3 hq hA (by omega) (by omega), ?_⟩
  · dsimp [S]
    rw [weakNS_conductor, weakNS_mult]
  · exact weakNS_rho q A rho hq hA
  · dsimp [S]
    rw [weakNS_depth]
    exact weakNS_p_q q A rho hq hA
  · dsimp [S]
    rw [weakNS_depth]
    exact weakNS_alpha_q q A rho hq hA

/-- Unconditional realization and signs for `thm:const3weak`. -/
theorem thm_const3weak_unconditional (q A rho : ℕ) (hq : 4 ≤ q) (hA : 1 ≤ A)
    (hrho : max 0 (weakThreshold q A) ≤ (rho : ℤ)) :
    ∃ S : NS,
      S.q = q ∧ S.mult = const3Tau q A + rho ∧
      S.conductor = q * S.mult - rho ∧ S.rho = rho ∧
      IsLevelOneConcentrated S ∧ nLeft S = A + 1 ∧
      Lcard S = const3L q A ∧ S.p S.q = rho ∧
      S.embeddingDim = A + 1 + rho ∧
      S.alpha 1 = A ∧ S.alpha 2 = A ∧ S.alpha 3 = A ∧ S.alpha S.q = 1 ∧
      Wfake S < 0 ∧ 0 < S.W :=
  thm_const3weak const3WeakRealization_proved q A rho hq hA hrho

end

end Paper15
end NumericalSemigroup
