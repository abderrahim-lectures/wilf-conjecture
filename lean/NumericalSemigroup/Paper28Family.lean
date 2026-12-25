import NumericalSemigroup.Basic
import NumericalSemigroup.AperyCertificate
import NumericalSemigroup.Paper28TreeBase

/-!
# The simultaneous-leaf family `S_{m,k} = <m, m+1, ..., m+k-1>`

This file formalizes Theorems `thm:simultaneousleaf` and `thm:leafstatus` of
Paper 28, plus the exact family invariants used in their proofs.

Parameters: `k >= 3`, `m >= 2k-1`, `d = k-1`, `q = ceil((m-1)/d)`.
The semigroup is constructed as `<familyGens m k> U [q*m, infinity)` via
`AperyCertificate.ofGenerators`.
-/

set_option linter.unusedVariables false

namespace NumericalSemigroup
namespace TreeTransforms

open Classical
open AperyCertificate

/-! ## Parameters and representation lemma -/

def famD (k : ℕ) : ℕ := k - 1

def famQ (m k : ℕ) : ℕ := (m - 1 + (k - 1) - 1) / (k - 1)

def famGens (m k : ℕ) : List ℕ := (List.range k).map (fun j => m + j)

lemma mem_famGens {m k g : ℕ} :
    g ∈ famGens m k ↔ ∃ j < k, g = m + j := by
  simp only [famGens, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, h⟩; exact ⟨j, hj, h.symm⟩
  · rintro ⟨j, hj, h⟩; exact ⟨j, hj, h.symm⟩

/-- A sum of elements of `{m, m+1, ..., m+k-1}` has the form `T*m + J`
with `0 <= J <= (k-1)*T`. -/
lemma inMonoid_famGens_iff (m k : ℕ) (hk : 3 ≤ k) (n : ℕ) :
    InMonoid (famGens m k) n ↔
      ∃ T J : ℕ, n = T * m + J ∧ J ≤ (k - 1) * T := by
  constructor
  · rintro ⟨l, hl, rfl⟩
    induction l with
    | nil => exact ⟨0, 0, by simp, by simp⟩
    | cons g l ih =>
        have hg : g ∈ famGens m k := hl g (by simp)
        rcases (mem_famGens).1 hg with ⟨j, hjk, rfl⟩
        have hl' : ∀ x ∈ l, x ∈ famGens m k := by
          intro x hx; exact hl x (by simp [hx])
        rcases ih hl' with ⟨T, J, hsum, hJ⟩
        refine ⟨T + 1, J + j, ?_, ?_⟩
        · simp only [List.sum_cons, hsum]; ring
        · have hjle : j ≤ k - 1 := by omega
          calc J + j ≤ (k - 1) * T + (k - 1) := Nat.add_le_add hJ hjle
            _ = (k - 1) * (T + 1) := by ring
  · rintro ⟨T, J, rfl, hJ⟩
    revert J
    induction T with
    | zero =>
        intro J hJ
        have hJ0 : J = 0 := by simpa using hJ
        subst J
        simpa using (InMonoid.zero (famGens m k))
    | succ T ih =>
        intro J hJ
        let j := if J ≤ k - 1 then J else k - 1
        have hj_le : j ≤ k - 1 := by
          dsimp [j]; split_ifs <;> omega
        have hj_lt : j < k := by omega
        have hJsucc : J ≤ (k - 1) * T + (k - 1) := by
          have h1 : (k - 1) * (T + 1) = (k - 1) * T + (k - 1) := by ring
          omega
        have hJ' : J - j ≤ (k - 1) * T := by
          by_cases hle : J ≤ k - 1
          · have hj : j = J := by dsimp [j]; exact if_pos hle
            rw [hj]
            simp
          · have hj : j = k - 1 := by dsimp [j]; exact if_neg hle
            rw [hj]
            omega
        have hj_le_J : j ≤ J := by
          dsimp [j]; split_ifs <;> omega
        have hmem : m + j ∈ famGens m k :=
          (mem_famGens).2 ⟨j, hj_lt, rfl⟩
        have hpart : InMonoid (famGens m k) (T * m + (J - j)) := ih (J - j) hJ'
        have hone : InMonoid (famGens m k) (m + j) := InMonoid.of_mem hmem
        have hadd := InMonoid.add hone hpart
        let J' := J - j
        have hJj : J = J' + j := by dsimp [J']; omega
        have hEq : (T + 1) * m + J = (m + j) + (T * m + (J - j)) := by
          calc
            (T + 1) * m + J = (T + 1) * m + (J' + j) := by rw [hJj]
            _ = (m + j) + (T * m + J') := by ring
        rw [hEq]
        exact hadd

/-- Ceiling-division specification. -/
lemma div_ceil_spec {n d : ℕ} (hd : 0 < d) (hn : 0 < n) :
    n ≤ d * ((n + d - 1) / d) ∧ d * (((n + d - 1) / d) - 1) < n := by
  let q := (n + d - 1) / d
  change n ≤ d * q ∧ d * (q - 1) < n
  have hdm : d * q + (n + d - 1) % d = n + d - 1 := by
    dsimp [q]
    exact Nat.div_add_mod (n + d - 1) d
  have hlt := Nat.mod_lt (n + d - 1) hd
  have hqpos : 0 < q := by
    dsimp [q]
    exact Nat.div_pos (by omega) hd
  constructor
  · omega
  · have hmul : d * q = d * (q - 1) + d := by
      have h1 := Nat.mul_succ d (q - 1)
      have hqeq : (q - 1) + 1 = q := Nat.sub_add_cancel hqpos
      simpa [hqeq] using h1
    omega

lemma famQ_spec {m k : ℕ} (hk : 3 ≤ k) (hm : 2 * k - 1 ≤ m) :
    m - 1 ≤ (k - 1) * famQ m k ∧
      (k - 1) * (famQ m k - 1) < m - 1 ∧
      2 ≤ famQ m k ∧ m ≤ (k - 1) * famQ m k + 1 := by
  have hkd : 0 < k - 1 := by omega
  have hm1 : 0 < m - 1 := by omega
  have hmain := div_ceil_spec (n := m - 1) (d := k - 1) hkd hm1
  have h1 : m - 1 ≤ (k - 1) * famQ m k := by
    dsimp [famQ]; exact hmain.1
  have h2 : (k - 1) * (famQ m k - 1) < m - 1 := by
    dsimp [famQ]; exact hmain.2
  refine ⟨h1, h2, ?_, by omega⟩
  have h2d : 2 * (k - 1) ≤ m - 1 := by omega
  have hle := le_trans h2d h1
  rw [Nat.mul_comm 2 (k - 1)] at hle
  exact Nat.le_of_mul_le_mul_left hle hkd

/-! ## Construction of the family -/

lemma family_ge_five {m k : ℕ} (hk : 3 ≤ k) (hm : 2 * k - 1 ≤ m) : 5 ≤ m := by
  have h6 : 6 ≤ 2 * k := Nat.mul_le_mul_left 2 hk
  have h5 : 5 ≤ 2 * k - 1 := by
    have h := Nat.sub_le_sub_right h6 1
    simpa using h
  exact le_trans h5 hm

lemma famGap_lemma (m k : ℕ) (hk : 3 ≤ k) (hm : 2 * k - 1 ≤ m) :
    famQ m k * m - 1 ∉ genCarrier (famGens m k) (famQ m k * m) := by
  intro hmem
  rw [genCarrier] at hmem
  rcases hmem with hmono | hge
  · rcases (inMonoid_famGens_iff m k hk (famQ m k * m - 1)).1 hmono with ⟨T, J, hrep, hJ⟩
    have hspec := famQ_spec (m := m) (k := k) hk hm
    have hq2 : 2 ≤ famQ m k := hspec.2.2.1
    have hmpos : 0 < m := by omega
    have hqmpos : 1 ≤ famQ m k * m := by
      have hq1 : 1 ≤ famQ m k := by omega
      exact le_trans (by omega : 1 ≤ m) (Nat.le_mul_of_pos_left m hq1)
    by_cases hT : T < famQ m k
    · have hTle : T ≤ famQ m k - 1 := by omega
      have hJub : J ≤ (k - 1) * (famQ m k - 1) := by
        exact le_trans hJ (Nat.mul_le_mul_left (k - 1) hTle)
      have hJlt : J < m - 1 := lt_of_le_of_lt hJub hspec.2.1
      have hqT : T ≤ famQ m k := by omega
      have hsplit : (famQ m k - T) * m + T * m = famQ m k * m := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hqT]
      have hsum1 : famQ m k * m = (T * m + J) + 1 := by omega
      have hcancel0 : (famQ m k - T) * m + T * m = (J + 1) + T * m := by
        calc (famQ m k - T) * m + T * m = famQ m k * m := hsplit
          _ = (T * m + J) + 1 := hsum1
          _ = (J + 1) + T * m := by omega
      have hcancel : (famQ m k - T) * m = J + 1 := Nat.add_right_cancel hcancel0
      have hqTge : 1 ≤ famQ m k - T := by omega
      have hprod : m ≤ (famQ m k - T) * m := by
        have h1 : 1 * m ≤ (famQ m k - T) * m := Nat.mul_le_mul_right m hqTge
        simpa using h1
      omega
    · have hqT : famQ m k ≤ T := Nat.le_of_not_gt hT
      have hqmle : famQ m k * m ≤ T * m := Nat.mul_le_mul_right m hqT
      omega
  · have hspec := famQ_spec (m := m) (k := k) hk hm
    have hq2 : 2 ≤ famQ m k := hspec.2.2.1
    have hmpos : 0 < m := by
      have := family_ge_five hk hm
      omega
    have hqmpos : 1 ≤ famQ m k * m := by
      have hq1 : 1 ≤ famQ m k := by omega
      exact le_trans (by omega : 1 ≤ m) (Nat.le_mul_of_pos_left m hq1)
    omega

noncomputable def family (m k : ℕ) (hk : 3 ≤ k) (hm : 2 * k - 1 ≤ m) : NS :=
  let hm5 := family_ge_five hk hm
  AperyCertificate.ofGenerators m
    (by omega)
    (by omega)
    (famGens m k)
    (by
      intro g hg
      rcases (mem_famGens).1 hg with ⟨j, hjk, rfl⟩
      omega)
    ((mem_famGens).2 ⟨0, by omega, by omega⟩)
    (famQ m k * m)
    (by
      have hspec := famQ_spec (m := m) (k := k) hk hm
      have hq2 : 2 ≤ famQ m k := hspec.2.2.1
      have hm2 : 2 ≤ m := by omega
      have h1 : 2 * 2 ≤ famQ m k * m := Nat.mul_le_mul hq2 hm2
      omega)
    (by
      have hspec := famQ_spec (m := m) (k := k) hk hm
      have hq1 : 1 ≤ famQ m k := by omega
      have h1 : 1 * m ≤ famQ m k * m := Nat.mul_le_mul_right m hq1
      simpa using h1)

lemma family_carrier (m k : ℕ) (hk : 3 ≤ k) (hm : 2 * k - 1 ≤ m) :
    (family m k hk hm).carrier = genCarrier (famGens m k) (famQ m k * m) := by
  rfl

lemma family_mult (m k : ℕ) (hk : 3 ≤ k) (hm : 2 * k - 1 ≤ m) :
    (family m k hk hm).mult = m := by
  dsimp [family]
  exact AperyCertificate.mult_ofGenerators _ _ _ _ _ _ _ _ _

lemma family_conductor (m k : ℕ) (hk : 3 ≤ k) (hm : 2 * k - 1 ≤ m) :
    (family m k hk hm).conductor = famQ m k * m := by
  dsimp [family]
  exact AperyCertificate.conductor_ofGenerators _ _ _ _ _ _ _ _ _ (famGap_lemma m k hk hm)

lemma family_q (m k : ℕ) (hk : 3 ≤ k) (hm : 2 * k - 1 ≤ m) :
    (family m k hk hm).q = famQ m k := by
  dsimp [family]
  have hgc := famGap_lemma m k hk hm
  rw [AperyCertificate.q_ofGenerators _ _ _ _ _ _ _ _ _ hgc]
  have hmpos : 0 < m := by
    have := famQ_spec (m := m) (k := k) hk hm
    omega
  have hnum : famQ m k * m + m - 1 = m * famQ m k + (m - 1) := by
    rw [Nat.mul_comm m (famQ m k)]
    omega
  rw [hnum]
  rw [Nat.mul_add_div hmpos (famQ m k) (m - 1)]
  have hsub : m - 1 < m := by omega
  have hzero : (m - 1) / m = 0 := Nat.div_eq_of_lt hsub
  rw [hzero, Nat.add_zero]

/-! ## Membership by representations and primitive elements -/

lemma family_mem_iff_rep (m k : ℕ) (hk : 3 ≤ k) (hm : 2 * k - 1 ≤ m) (n : ℕ) :
    n ∈ family m k hk hm ↔
      ∃ T J : ℕ, n = T * m + J ∧ J ≤ (k - 1) * T := by
  have hcarrier : n ∈ family m k hk hm ↔
      n ∈ genCarrier (famGens m k) (famQ m k * m) := by
    change n ∈ (family m k hk hm).carrier ↔
      n ∈ genCarrier (famGens m k) (famQ m k * m)
    rw [family_carrier]
  rw [hcarrier]
  simp only [genCarrier, Set.mem_setOf_eq]
  constructor
  · rintro (hmono | hge)
    · exact (inMonoid_famGens_iff m k hk n).1 hmono
    · have hspec := famQ_spec (m := m) (k := k) hk hm
      have hm5 := family_ge_five hk hm
      have hmpos : 0 < m := by omega
      let T := n / m
      let J := n % m
      have hT : n = T * m + J := by
        have hdm := Nat.div_add_mod n m
        dsimp [T, J]
        rw [Nat.mul_comm m (n / m)] at hdm
        exact hdm.symm
      have hTge : famQ m k ≤ T := by
        dsimp [T]
        exact (Nat.le_div_iff_mul_le hmpos).2 hge
      have hJle : J ≤ (k - 1) * T := by
        have hJlt : J < m := by
          dsimp [J]
          exact Nat.mod_lt n hmpos
        have hJle_m : J ≤ m - 1 := by omega
        have h1 : m - 1 ≤ (k - 1) * famQ m k := hspec.1
        have h2 : (k - 1) * famQ m k ≤ (k - 1) * T :=
          Nat.mul_le_mul_left (k - 1) hTge
        omega
      exact ⟨T, J, hT, hJle⟩
  · rintro ⟨T, J, hrep, hJ⟩
    exact Or.inl ((inMonoid_famGens_iff m k hk n).2 ⟨T, J, hrep, hJ⟩)

lemma family_mem_pos_ge (m k : ℕ) (hk : 3 ≤ k) (hm : 2 * k - 1 ≤ m)
    {n : ℕ} (hn : n ∈ family m k hk hm) (hpos : 0 < n) : m ≤ n := by
  have h := (family m k hk hm).mult_le hn hpos
  rwa [family_mult m k hk hm] at h

lemma family_primitive_iff (m k : ℕ) (hk : 3 ≤ k) (hm : 2 * k - 1 ≤ m) (p : ℕ) :
    (family m k hk hm).IsPrimitive p ↔ ∃ j < k, p = m + j := by
  constructor
  · intro hp
    rcases hp with ⟨hpS, hppos, hpno⟩
    rcases (family_mem_iff_rep m k hk hm p).1 hpS with ⟨T, J, hrep, hJ⟩
    have hm5 := family_ge_five hk hm
    by_cases hT0 : T = 0
    · rw [hT0] at hrep hJ
      simp at hrep hJ
      omega
    · by_cases hT1 : T = 1
      · subst T
        refine ⟨J, ?_, by omega⟩
        have hJ' : J ≤ k - 1 := by simpa using hJ
        omega
      · have hT2 : 2 ≤ T := by omega
        let J2 := if J ≤ k - 1 then J else k - 1
        let J1 := J - J2
        have hJ2le : J2 ≤ k - 1 := by
          dsimp [J2]; split_ifs <;> omega
        have hJ2lt : J2 < k := by omega
        have hJ1le : J1 ≤ (k - 1) * (T - 1) := by
          have hJT : J ≤ (k - 1) * T := hJ
          by_cases hle : J ≤ k - 1
          · have hj2 : J2 = J := by dsimp [J2]; exact if_pos hle
            have hJ1' : J1 = 0 := by dsimp [J1]; rw [hj2]; omega
            rw [hJ1']; simp
          · have hj2 : J2 = k - 1 := by dsimp [J2]; exact if_neg hle
            have hJ1' : J1 = J - (k - 1) := by dsimp [J1]; rw [hj2]
            rw [hJ1']
            have hTsub : (T - 1) + 1 = T := Nat.sub_add_cancel (by omega : 1 ≤ T)
            have hJT' : (k - 1) * T = (k - 1) * (T - 1) + (k - 1) := by
              calc (k - 1) * T = (k - 1) * ((T - 1) + 1) := by rw [hTsub]
                _ = (k - 1) * (T - 1) + (k - 1) := by ring
            omega
        have hJ2leJ : J2 ≤ J := by
          dsimp [J2]; split_ifs <;> omega
        have hJsum : J = J1 + J2 := by dsimp [J1]; omega
        have hJ1eq : (k - 1) * (T - 1) + (k - 1) = (k - 1) * T := by
          have hTsub : (T - 1) + 1 = T := Nat.sub_add_cancel (by omega : 1 ≤ T)
          calc (k - 1) * (T - 1) + (k - 1) = (k - 1) * ((T - 1) + 1) := by ring
            _ = (k - 1) * T := by rw [hTsub]
        have haS : m + J2 ∈ family m k hk hm := by
          rw [family_mem_iff_rep m k hk hm]
          refine ⟨1, J2, by ring, ?_⟩
          simpa using hJ2le
        have hbS : (T - 1) * m + J1 ∈ family m k hk hm := by
          rw [family_mem_iff_rep m k hk hm]
          exact ⟨T - 1, J1, rfl, hJ1le⟩
        have hapos : 0 < m + J2 := by omega
        have hbpos : 0 < (T - 1) * m + J1 := by
          have hT1' : 1 ≤ T - 1 := by omega
          have hposm : m ≤ (T - 1) * m := by
            have h1 : 1 * m ≤ (T - 1) * m := Nat.mul_le_mul_right m hT1'
            simpa using h1
          omega
        have hsum : p = (m + J2) + ((T - 1) * m + J1) := by
          calc p = T * m + J := hrep
            _ = T * m + (J1 + J2) := by rw [hJsum]
            _ = (m + J2) + ((T - 1) * m + J1) := by
              have hTsub : (T - 1) + 1 = T := Nat.sub_add_cancel (by omega : 1 ≤ T)
              have hTm : T * m = (T - 1) * m + m := by
                calc T * m = ((T - 1) + 1) * m := by rw [hTsub]
                  _ = (T - 1) * m + m := by ring
              rw [hTm]
              ring
        exfalso
        exact hpno (m + J2) ((T - 1) * m + J1) haS hbS hapos hbpos hsum
  · rintro ⟨j, hjk, rfl⟩
    have hm5 := family_ge_five hk hm
    have hpS : m + j ∈ family m k hk hm := by
      rw [family_mem_iff_rep m k hk hm]
      refine ⟨1, j, by ring, ?_⟩
      simpa using (show j ≤ k - 1 by omega)
    refine ⟨hpS, by omega, ?_⟩
    intro a b haS hbS hapos hbpos heq
    have haunt := family_mem_pos_ge m k hk hm haS hapos
    have hbant := family_mem_pos_ge m k hk hm hbS hbpos
    omega

lemma family_primitives_eq (m k : ℕ) (hk : 3 ≤ k) (hm : 2 * k - 1 ≤ m) :
    (family m k hk hm).primitives = (Finset.range k).image (fun j => m + j) := by
  ext p
  rw [NS.mem_primitives, family_primitive_iff]
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, hj, rfl⟩

lemma family_embeddingDim_eq (m k : ℕ) (hk : 3 ≤ k) (hm : 2 * k - 1 ≤ m) :
    (family m k hk hm).embeddingDim = k := by
  unfold NS.embeddingDim
  rw [family_primitives_eq]
  have hinj : Function.Injective (fun j : ℕ => m + j) := by
    intro a b h
    dsimp at h
    omega
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range]

lemma family_primitive_lt_conductor (m k : ℕ) (hk : 3 ≤ k) (hm : 2 * k - 1 ≤ m)
    {p : ℕ} (hp : p ∈ (family m k hk hm).primitives) :
    p < (family m k hk hm).conductor := by
  rw [family_primitives_eq] at hp
  rcases Finset.mem_image.1 hp with ⟨j, hj, rfl⟩
  rw [family_conductor]
  rw [Finset.mem_range] at hj
  have hspec := famQ_spec (m := m) (k := k) hk hm
  have hq2 : 2 ≤ famQ m k := hspec.2.2.1
  have hm5 := family_ge_five hk hm
  have hdm : k - 1 < m := by omega
  have hlt2m : m + j < 2 * m := by omega
  have h2mle : 2 * m ≤ famQ m k * m := by
    have := Nat.mul_le_mul_right m hq2
    exact this
  omega

lemma family_Pleft_eq_primitives (m k : ℕ) (hk : 3 ≤ k) (hm : 2 * k - 1 ≤ m) :
    (family m k hk hm).Pleft = (family m k hk hm).primitives := by
  ext p
  rw [NS.mem_Pleft]
  constructor
  · intro h; exact h.1
  · intro hp
    exact ⟨hp, family_primitive_lt_conductor m k hk hm hp⟩

lemma family_Pleft_card (m k : ℕ) (hk : 3 ≤ k) (hm : 2 * k - 1 ≤ m) :
    (family m k hk hm).Pleft.card = k := by
  rw [family_Pleft_eq_primitives, family_primitives_eq]
  have hinj : Function.Injective (fun j : ℕ => m + j) := by
    intro a b h; dsimp at h; omega
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range]

lemma family_pq_eq_zero (m k : ℕ) (hk : 3 ≤ k) (hm : 2 * k - 1 ≤ m) :
    (family m k hk hm).p (family m k hk hm).q = 0 := by
  let S := family m k hk hm
  change S.p S.q = 0
  unfold NS.p
  rw [Finset.card_eq_zero]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  rw [NS.mem_Plevel] at hx
  have hc := (S.inLevel_q_iff).1 hx.2.1
  exact (Nat.not_le_of_gt (family_primitive_lt_conductor m k hk hm hx.2.2)) hc.1

lemma family_rho_eq_zero (m k : ℕ) (hk : 3 ≤ k) (hm : 2 * k - 1 ≤ m) :
    (family m k hk hm).rho = 0 := by
  unfold NS.rho
  rw [family_q, family_mult, family_conductor]
  exact Nat.sub_self _

lemma family_W_eq_W0 (m k : ℕ) (hk : 3 ≤ k) (hm : 2 * k - 1 ≤ m) :
    (family m k hk hm).W = (family m k hk hm).W0 := by
  have h := (family m k hk hm).wilf_eq_pq_add_W0
  have hpq := family_pq_eq_zero m k hk hm
  rw [hpq] at h
  simpa using h

/-! ## Counting `L` for the family -/

lemma family_L_eq (m k : ℕ) (hk : 3 ≤ k) (hm : 2 * k - 1 ≤ m) :
    (family m k hk hm).L =
      Finset.biUnion (Finset.range (famQ m k))
        (fun T => Finset.Icc (T * m) (T * m + (k - 1) * T)) := by
  let Q := famQ m k
  let d := k - 1
  change (family m k hk hm).L =
    Finset.biUnion (Finset.range Q)
      (fun T => Finset.Icc (T * m) (T * m + d * T))
  have hspec : m - 1 ≤ d * Q ∧ d * (Q - 1) < m - 1 ∧ 2 ≤ Q ∧ m ≤ d * Q + 1 := by
    simpa [Q, d] using famQ_spec (m := m) (k := k) hk hm
  have hcond : (family m k hk hm).conductor = Q * m := by
    simpa [Q] using family_conductor m k hk hm
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_Icc, NS.mem_L]
  constructor
  · intro hx
    rcases hx with ⟨hxS, hxlt⟩
    rw [hcond] at hxlt
    rcases (family_mem_iff_rep m k hk hm x).1 hxS with ⟨T, J, hrep, hJ⟩
    have hTlt : T < Q := by
      by_contra hnot
      have hTge : Q ≤ T := Nat.le_of_not_gt hnot
      have hmle : Q * m ≤ T * m := Nat.mul_le_mul_right m hTge
      omega
    refine ⟨T, hTlt, ?_, ?_⟩
    · omega
    · have hJd : J ≤ d * T := by simpa [d] using hJ
      omega
  · rintro ⟨T, hTQ, hxlo, hxhi⟩
    have hrep : x = T * m + (x - T * m) := by omega
    have hsub_le : x - T * m ≤ d * T := by omega
    have hxS : x ∈ family m k hk hm := by
      rw [family_mem_iff_rep m k hk hm]
      refine ⟨T, x - T * m, hrep, ?_⟩
      simpa [d] using hsub_le
    refine ⟨hxS, ?_⟩
    rw [hcond]
    have hTle : T ≤ Q - 1 := by omega
    have hdT : d * T ≤ d * (Q - 1) := Nat.mul_le_mul_left d hTle
    have hdlt : d * (Q - 1) < m := by
      have h := hspec.2.1
      omega
    have h1 : T * m + d * T ≤ (Q - 1) * m + d * (Q - 1) :=
      Nat.add_le_add (Nat.mul_le_mul_right m hTle) hdT
    have h2 : (Q - 1) * m + d * (Q - 1) < (Q - 1) * m + m :=
      Nat.add_lt_add_left hdlt _
    have hQ1 : 1 ≤ Q := by omega
    have h3 : (Q - 1) * m + m = Q * m := by
      calc (Q - 1) * m + m = ((Q - 1) + 1) * m := by ring
        _ = Q * m := by rw [Nat.sub_add_cancel hQ1]
    exact lt_of_le_of_lt hxhi (lt_of_le_of_lt h1 (lt_of_lt_of_le h2 (le_of_eq h3)))

lemma family_L_card (m k : ℕ) (hk : 3 ≤ k) (hm : 2 * k - 1 ≤ m) :
    (family m k hk hm).L.card =
      famQ m k + (k - 1) * (famQ m k * (famQ m k - 1) / 2) := by
  let Q := famQ m k
  let d := k - 1
  change (family m k hk hm).L.card = Q + d * (Q * (Q - 1) / 2)
  have hspec : m - 1 ≤ d * Q ∧ d * (Q - 1) < m - 1 ∧ 2 ≤ Q ∧ m ≤ d * Q + 1 := by
    simpa [Q, d] using famQ_spec (m := m) (k := k) hk hm
  have hbi : (family m k hk hm).L =
      Finset.biUnion (Finset.range Q)
        (fun T => Finset.Icc (T * m) (T * m + d * T)) := by
    simpa [Q, d] using family_L_eq m k hk hm
  rw [hbi, Finset.card_biUnion]
  · calc
      ∑ T ∈ Finset.range Q, (Finset.Icc (T * m) (T * m + d * T)).card
          = ∑ T ∈ Finset.range Q, (d * T + 1) := by
            apply Finset.sum_congr rfl
            intro T hT
            rw [Nat.card_Icc]
            omega
      _ = Q + d * (Q * (Q - 1) / 2) := by
            have hdist : ∑ T ∈ Finset.range Q, (d * T + 1) =
                (∑ T ∈ Finset.range Q, d * T) + (∑ T ∈ Finset.range Q, (1 : ℕ)) :=
              Finset.sum_add_distrib
            rw [hdist]
            have hsl : (∑ T ∈ Finset.range Q, d * T) = d * (∑ T ∈ Finset.range Q, T) := by
              rw [Finset.mul_sum]
            rw [hsl, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
              Finset.sum_range_id]
            omega
  · intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_range] at ha hb
    change Disjoint (Finset.Icc (a * m) (a * m + d * a))
      (Finset.Icc (b * m) (b * m + d * b))
    rw [Finset.disjoint_left]
    intro x hxa hxb
    rw [Finset.mem_Icc] at hxa hxb
    have hmax_lt : ∀ T, T < Q → T * m + d * T < (T + 1) * m := by
      intro T hTQ
      have hTle : T ≤ Q - 1 := by omega
      have hdT : d * T ≤ d * (Q - 1) := Nat.mul_le_mul_left d hTle
      have hdlt : d * (Q - 1) < m := by
        have h := hspec.2.1
        omega
      have h1 : T * m + d * T < T * m + m :=
        Nat.add_lt_add_left (lt_of_le_of_lt hdT hdlt) _
      have h2 : T * m + m = (T + 1) * m := by ring
      exact lt_of_lt_of_eq h1 h2
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have h1 : a * m + d * a < (a + 1) * m := hmax_lt a ha
      have h2 : (a + 1) * m ≤ b * m :=
        Nat.mul_le_mul_right m (by omega : a + 1 ≤ b)
      omega
    · have h1 : b * m + d * b < (b + 1) * m := hmax_lt b hb
      have h2 : (b + 1) * m ≤ a * m :=
        Nat.mul_le_mul_right m (by omega : b + 1 ≤ a)
      omega

/-! ## Positivity of the Wilf number of the family -/

lemma two_mul_half_pred (Q : ℕ) :
    2 * (Q * (Q - 1) / 2) = Q * (Q - 1) :=
  Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self Q)

lemma family_W_pos (m k : ℕ) (hk : 3 ≤ k) (hm : 2 * k - 1 ≤ m) :
    0 < (family m k hk hm).W := by
  let S := family m k hk hm
  let Q := famQ m k
  let d := k - 1
  let A := Q * (Q - 1) / 2
  have hspec : m - 1 ≤ d * Q ∧ d * (Q - 1) < m - 1 ∧ 2 ≤ Q ∧ m ≤ d * Q + 1 := by
    simpa [Q, d] using famQ_spec (m := m) (k := k) hk hm
  have hW : S.W = (k : ℤ) * (Q : ℤ) + (k : ℤ) * (d : ℤ) * (A : ℤ) -
      (Q : ℤ) * (m : ℤ) := by
    unfold NS.W
    dsimp [S, Q, d, A]
    rw [family_embeddingDim_eq, family_L_card, family_conductor]
    push_cast
    ring
  have hAval : 2 * (A : ℤ) = (Q : ℤ) * ((Q : ℤ) - 1) := by
    have hnat : 2 * A = Q * (Q - 1) := two_mul_half_pred Q
    have hcastZ : ((2 * A : ℕ) : ℤ) = ((Q * (Q - 1) : ℕ) : ℤ) := by
      exact_mod_cast hnat
    have h1 : ((Q - 1 : ℕ) : ℤ) = (Q : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ Q)]
      norm_num
    have h2 : ((Q * (Q - 1) : ℕ) : ℤ) = (Q : ℤ) * ((Q : ℤ) - 1) := by
      rw [Nat.cast_mul, h1]
    have h3 : ((2 * A : ℕ) : ℤ) = 2 * (A : ℤ) := by
      push_cast
      ring
    rw [h3, h2] at hcastZ
    exact hcastZ
  have hdval : (d : ℤ) = (k : ℤ) - 1 := by
    dsimp [d]
    rw [Nat.cast_sub (by omega : 1 ≤ k)]
    norm_num
  have hq2nat : 2 ≤ Q := hspec.2.2.1
  have hq2 : (2 : ℤ) ≤ (Q : ℤ) := by exact_mod_cast hq2nat
  have hqnonneg : (0 : ℤ) ≤ (Q : ℤ) := by omega
  have hmle : (m : ℤ) ≤ (d : ℤ) * (Q : ℤ) + 1 := by
    exact_mod_cast hspec.2.2.2
  have hk3nat : 3 ≤ k := hk
  have hk3 : (3 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk3nat
  -- double W and complete the square with the deficit dQ+1-m
  let E : ℤ := 2 * (k : ℤ) - 2 + (d : ℤ) * (Q : ℤ) * ((k : ℤ) - 2) -
    (k : ℤ) * (d : ℤ)
  have h2W : 2 * S.W = (Q : ℤ) * E +
      2 * (Q : ℤ) * ((d : ℤ) * (Q : ℤ) + 1 - (m : ℤ)) := by
    rw [hW]
    dsimp [E]
    rw [show 2 * ((k : ℤ) * (Q : ℤ) + (k : ℤ) * (d : ℤ) * (A : ℤ) -
        (Q : ℤ) * (m : ℤ)) =
        2 * ((k : ℤ) * (Q : ℤ)) + (k : ℤ) * (d : ℤ) * (2 * (A : ℤ)) -
          2 * ((Q : ℤ) * (m : ℤ)) by ring]
    rw [hAval]
    ring
  have hdelta : (0 : ℤ) ≤ (d : ℤ) * (Q : ℤ) + 1 - (m : ℤ) := by linarith
  have hEpos : 0 < E := by
    dsimp [E]
    by_cases hk3eq : k = 3
    · have hd2 : (d : ℤ) = 2 := by
        dsimp [d]
        rw [hk3eq]
        norm_num
      have hkz3 : (k : ℤ) = 3 := by exact_mod_cast hk3eq
      nlinarith [hq2, hd2, hkz3]
    · have hk4 : (4 : ℤ) ≤ (k : ℤ) := by
        have hk4nat : 4 ≤ k := by omega
        exact_mod_cast hk4nat
      have hdnonneg : (0 : ℤ) ≤ (d : ℤ) := by exact_mod_cast Nat.zero_le d
      have hprod : 0 ≤ (d : ℤ) * ((Q : ℤ) - 2) * ((k : ℤ) - 2) := by
        apply mul_nonneg
        · apply mul_nonneg hdnonneg
          linarith
        · linarith
      have hEeq : 2 * (k : ℤ) - 2 + (d : ℤ) * (Q : ℤ) * ((k : ℤ) - 2) -
          (k : ℤ) * (d : ℤ) =
          2 * (k : ℤ) - 2 + (d : ℤ) * ((k : ℤ) - 4) +
            (d : ℤ) * ((Q : ℤ) - 2) * ((k : ℤ) - 2) := by ring
      have hk4nonneg : (0 : ℤ) ≤ (k : ℤ) - 4 := by linarith
      have h1 : 0 ≤ (d : ℤ) * ((k : ℤ) - 4) := mul_nonneg hdnonneg hk4nonneg
      have h2 : 0 < 2 * (k : ℤ) - 2 := by linarith
      linarith
  have hQEnonneg : (0 : ℤ) ≤ (Q : ℤ) * E := mul_nonneg hqnonneg (le_of_lt hEpos)
  have hQEpos : 0 < (Q : ℤ) * E := by
    have hQpos : 0 < (Q : ℤ) := by linarith
    exact mul_pos hQpos hEpos
  have hdefnonneg : 0 ≤ 2 * (Q : ℤ) * ((d : ℤ) * (Q : ℤ) + 1 - (m : ℤ)) := by
    apply mul_nonneg
    · apply mul_nonneg (by norm_num) hqnonneg
    · exact hdelta
  have h2Wpos : 0 < 2 * S.W := by
    rw [h2W]
    linarith
  nlinarith

/-! ## Leaf status of the family (`thm:leafstatus`) -/

lemma family_no_B_child (m k : ℕ) (hk : 3 ≤ k) (hm : 2 * k - 1 ≤ m) :
    IsBLeaf (family m k hk hm) := by
  intro hchild
  let S := family m k hk hm
  let Q := famQ m k
  let d := k - 1
  rcases hchild with ⟨T, hT⟩
  rcases BChild_primitive_interval hT with ⟨p, hpP, hpF, hpGap⟩
  have hspec : m - 1 ≤ d * Q ∧ d * (Q - 1) < m - 1 ∧ 2 ≤ Q ∧ m ≤ d * Q + 1 := by
    simpa [Q, d] using famQ_spec (m := m) (k := k) hk hm
  have hm5 := family_ge_five hk hm
  have hdm : d < m := by
    dsimp [d]
    omega
  have hpP' : p ∈ (family m k hk hm).primitives := by
    simpa [S] using hpP
  have hpPrim : (family m k hk hm).IsPrimitive p := (NS.mem_primitives).1 hpP'
  rcases (family_primitive_iff m k hk hm p).1 hpPrim with ⟨j, hjk, rfl⟩
  have hp_le' : m + j ≤ m + d := by dsimp [d]; omega
  -- find a gap v of S with m+d < v and v ≠ F(S)
  have hgap_exists : ∃ v : ℕ, v ∉ S ∧ v ≠ S.frob ∧ m + d < v := by
    have hcond : S.conductor = Q * m := by
      simpa [S, Q] using family_conductor m k hk hm
    by_cases hQ3 : 3 ≤ Q
    · refine ⟨2 * m - 1, ?_, ?_, ?_⟩
      · -- not in S
        intro hmem
        rcases (family_mem_iff_rep m k hk hm (2 * m - 1)).1 hmem with ⟨T, J, hrep, hJ⟩
        have hJd : J ≤ d * T := by simpa [d] using hJ
        by_cases hT0 : T = 0
        · rw [hT0] at hrep hJd; simp at hrep; omega
        · by_cases hT1 : T = 1
          · rw [hT1] at hrep hJd
            simp at hrep
            have hJle : J ≤ d := by simpa using hJd
            omega
          · have hT2 : 2 ≤ T := by omega
            have hle : 2 * m ≤ T * m := Nat.mul_le_mul_right m hT2
            omega
      · -- v ≠ F(S)
        have hF : S.frob + 1 = Q * m := by
          unfold NS.conductor at hcond
          omega
        have hFle : S.frob = Q * m - 1 := by omega
        have hlt : 2 * m - 1 < Q * m - 1 := by
          have h3 : 3 * m ≤ Q * m := Nat.mul_le_mul_right m hQ3
          omega
        omega
      · -- m+d < 2m-1
        have : m + d < 2 * m - 1 := by
          dsimp [d]; omega
        exact this
    · have hQ2 : Q = 2 := by omega
      refine ⟨2 * m - 2, ?_, ?_, ?_⟩
      · intro hmem
        rcases (family_mem_iff_rep m k hk hm (2 * m - 2)).1 hmem with ⟨T, J, hrep, hJ⟩
        have hJd : J ≤ d * T := by simpa [d] using hJ
        by_cases hT0 : T = 0
        · rw [hT0] at hrep hJd; simp at hrep; omega
        · by_cases hT1 : T = 1
          · rw [hT1] at hrep hJd
            simp at hrep
            have hJle : J ≤ d := by simpa using hJd
            -- Q=2 gives m=2d+1
            have hm_eq : m = 2 * d + 1 := by
              have h1 : m - 1 ≤ d * 2 := by simpa [hQ2] using hspec.1
              have h2 : d * (2 - 1) < m - 1 := by simpa [hQ2] using hspec.2.1
              have h3 : 2 * d ≤ m - 1 := by
                have := hm
                dsimp [d]
                omega
              omega
            omega
          · have hT2 : 2 ≤ T := by omega
            have hle : 2 * m ≤ T * m := Nat.mul_le_mul_right m hT2
            omega
      · have hF : S.frob + 1 = Q * m := by
          unfold NS.conductor at hcond; omega
        have hFle : S.frob = Q * m - 1 := by omega
        rw [hFle, hQ2]
        omega
      · have hm_eq : m = 2 * d + 1 := by
          have h1 : m - 1 ≤ d * 2 := by simpa [hQ2] using hspec.1
          have h2 : d * (2 - 1) < m - 1 := by simpa [hQ2] using hspec.2.1
          omega
        have hdm2 : 2 ≤ d := by dsimp [d]; omega
        dsimp [d] at hdm2 ⊢
        omega
  rcases hgap_exists with ⟨v, hvS, hvF, hvgt⟩
  have hvp : v < m + j := hpGap v hvS hvF
  omega

lemma family_no_A_child (m k : ℕ) (hk : 3 ≤ k) (hm : 2 * k - 1 ≤ m) :
    ¬ ∃ T : NS, IsAStep T (family m k hk hm) := by
  intro hchild
  let S := family m k hk hm
  let Q := famQ m k
  let d := k - 1
  rcases hchild with ⟨T, hT⟩
  rcases AChild_special_gap_below_mult hT with ⟨h, hSG, hhlt⟩
  have hmult : (family m k hk hm).mult = m := family_mult m k hk hm
  have hhltm : h < m := by
    rw [← hmult]
    simpa [S] using hhlt
  have hm5 := family_ge_five hk hm
  have hdm : d < m := by dsimp [d]; omega
  have hhpos : 0 < h := by
    have hh0 : h ≠ 0 := by
      intro h0
      apply hSG.1
      rw [h0]
      exact S.zero_mem
    omega
  by_cases hhle : h ≤ d
  · -- 2h < m, but 2h ∈ S and all positive elements of S are ≥ m
    have h2S : 2 * h ∈ S := hSG.2.1
    have h2pos : 0 < 2 * h := by omega
    have h2ge : m ≤ 2 * h := family_mem_pos_ge m k hk hm h2S h2pos
    dsimp [d] at hhle
    omega
  · have hhgt : d < h := by omega
    have hsumS : h + S.mult ∈ S := by
      have h := hSG.2.2 S.mult S.mult_mem S.mult_pos
      simpa [Nat.add_comm] using h
    rw [hmult] at hsumS
    have hnotS : h + m ∉ S := by
      intro hmem
      rcases (family_mem_iff_rep m k hk hm (h + m)).1 hmem with ⟨T, J, hrep, hJ⟩
      have hJd : J ≤ d * T := by simpa [d] using hJ
      by_cases hT0 : T = 0
      · rw [hT0] at hrep hJd; simp at hrep; omega
      · by_cases hT1 : T = 1
        · rw [hT1] at hrep hJd
          simp at hrep
          have hJle : J ≤ d := by simpa using hJd
          omega
        · have hT2 : 2 ≤ T := by omega
          have hle : 2 * m ≤ T * m := Nat.mul_le_mul_right m hT2
          omega
    exact hnotS hsumS

theorem theorem_leafstatus (m k : ℕ) (hk : 3 ≤ k) (hm : 2 * k - 1 ≤ m) :
    IsBLeaf (family m k hk hm) ∧
      ¬ ∃ T : NS, IsAStep T (family m k hk hm) :=
  ⟨family_no_B_child m k hk hm, family_no_A_child m k hk hm⟩

/-! ## Theorem `thm:simultaneousleaf` -/

theorem theorem_simultaneousleaf (m k : ℕ) (hk : 3 ≤ k) (hm : 2 * k - 1 ≤ m) :
    let S := family m k hk hm
    let q := famQ m k
    let d := k - 1
    S.mult = m ∧
    S.conductor = q * m ∧
    S.q = q ∧
    S.rho = 0 ∧
    S.p S.q = 0 ∧
    S.embeddingDim = k ∧
    S.Pleft.card = k ∧
    S.primitives = (Finset.range k).image (fun j => m + j) ∧
    S.L.card = q + d * (q * (q - 1) / 2) ∧
    S.W = S.W0 ∧
    0 < S.W := by
  dsimp only
  refine ⟨family_mult m k hk hm, family_conductor m k hk hm,
    family_q m k hk hm, family_rho_eq_zero m k hk hm,
    family_pq_eq_zero m k hk hm, family_embeddingDim_eq m k hk hm,
    family_Pleft_card m k hk hm, family_primitives_eq m k hk hm,
    family_L_card m k hk hm, family_W_eq_W0 m k hk hm,
    family_W_pos m k hk hm⟩
