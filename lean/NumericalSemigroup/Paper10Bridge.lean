import NumericalSemigroup.Paper10Core

/-!
# Paper 10: the concentrated depth-four model bridge

Every depth-four concentrated numerical semigroup `S` is the model semigroup
`cleanNS 2 m ρ Δ` with `m = S.mult`, `ρ = S.rho` and
`Δ = Delta S = {δ : m + δ ∈ X₁}`:
`S = ⟨m⟩ ∪ {m + δ : δ ∈ Δ} ∪ [4m - ρ, ∞)`.

Conversely, any valid data `(m, ρ, Δ)` with `2 ≤ m`, `ρ ≤ m - 2`,
`Δ ⊆ [1, m-ρ-1]`, and `4m - ρ - 1 ∉ ⟨m, m + Δ⟩` yields a concentrated
depth-four semigroup with multiplicity `m`, depth `4` and parameter `ρ`.
-/

open scoped BigOperators

namespace NumericalSemigroup
namespace Paper10

open Section5

/-! ## Basic lemmas for concentrated depth-four semigroups -/

/-- The multiplicity is at least two. -/
lemma two_le_mult (S : NS) : 2 ≤ S.mult := Paper31.two_le_mult S

/-- `m ∉ X_1`: the multiplicity is not an Apéry element. -/
lemma mult_not_mem_Xlevel_one (S : NS) : S.mult ∉ S.Xlevel 1 := by
  intro hm
  exact Section5.not_isApery_mult S (Section5.Xlevel_isApery hm)

/-- For a concentrated profile, `|P ∩ L| = 1 + |X_1|`. -/
lemma Pleft_card_eq_one_add_Xlevel (S : NS) (hconc : S.Pleft = firstLevelPrims S) :
    S.Pleft.card = 1 + (S.Xlevel 1).card := by
  rw [hconc, firstLevelPrims,
    Finset.card_insert_of_notMem (mult_not_mem_Xlevel_one S), Nat.add_comm]

/-- `|X_1| = |Δ|` for `Δ = Delta S = {x - m : x ∈ X_1}`. -/
lemma card_Delta_eq_card_Xlevel (S : NS) : (Delta S).card = (S.Xlevel 1).card := by
  unfold Delta
  rw [Finset.card_image_of_injOn]
  · intro a ha b hb hab
    change a - S.mult = b - S.mult at hab
    have hage : S.mult ≤ a := Section5.Xlevel_ge_mult (by norm_num : 1 ≤ 1) ha
    have hbge : S.mult ≤ b := Section5.Xlevel_ge_mult (by norm_num : 1 ≤ 1) hb
    calc
      a = a - S.mult + S.mult := (Nat.sub_add_cancel hage).symm
      _ = b - S.mult + S.mult := by rw [hab]
      _ = b := Nat.sub_add_cancel hbge

/-- For a concentrated depth-four profile, `|P ∩ L| = 1 + K` with `K = |Δ|`. -/
lemma Pleft_card_eq_one_add_Delta (S : NS) (hconc : S.Pleft = firstLevelPrims S) :
    S.Pleft.card = 1 + (Delta S).card := by
  rw [Pleft_card_eq_one_add_Xlevel S hconc, (card_Delta_eq_card_Xlevel S).symm]

/-- Every element of `Δ` lies in `[1, τ - 1]`. -/
lemma Delta_bounds {S : NS} {d : ℕ} (hd : d ∈ Delta S) :
    1 ≤ d ∧ d ≤ tau S - 1 := by
  have h1 := delta_pos hd
  have h2 := delta_lt_tau hd
  omega

/-- An element of `cleanGens m Δ` is either `m` or `m + δ` with `δ ∈ Δ`. -/
lemma cleanGens_mem_self {m : ℕ} {Δ : Finset ℕ} {g : ℕ}
    (hg : g ∈ cleanGens m Δ) : g = m ∨ ∃ d ∈ Δ, g = m + d := by
  rw [cleanGens, Finset.mem_insert] at hg
  rcases hg with rfl | hg'
  · exact Or.inl rfl
  · rw [Finset.mem_image] at hg'
    rcases hg' with ⟨d, hd, rfl⟩
    exact Or.inr ⟨d, hd, rfl⟩

/-- Every generator of `cleanGens m Δ` is at least `m`. -/
lemma cleanGens_ge {m : ℕ} {Δ : Finset ℕ} (hΔ : ∀ d ∈ Δ, 1 ≤ d) :
    ∀ g ∈ cleanGens m Δ, m ≤ g := by
  intro g hg
  rcases cleanGens_mem_self hg with rfl | ⟨d, hd, rfl⟩
  · omega
  · have := hΔ d hd; omega

/-- An element of `Δ` gives a generator `m + δ ∈ S`. -/
lemma cleanGens_subset_S (S : NS) : ∀ g ∈ cleanGens S.mult (Delta S), g ∈ S := by
  intro g hg
  rcases cleanGens_mem_self hg with rfl | ⟨d, hd, rfl⟩
  · exact S.mult_mem
  · exact Section5.Xlevel_mem_S (mem_Delta.mp hd)

/-- A list of elements of `S` has sum in `S`. -/
lemma list_sum_mem_S {S : NS} {l : List ℕ} (h : ∀ a ∈ l, a ∈ S) : l.sum ∈ S := by
  induction l with
  | nil => exact S.zero_mem
  | cons a t ih =>
      rw [List.sum_cons]
      exact S.add_mem (h a (by simp)) (ih (fun b hb => h b (by simp [hb])))

/-- A finite-sum representation in `S`'s generators lies in `S`. -/
lemma genMonoid_mem_S {S : NS} {n : ℕ}
    (h : Sinf S.mult (Delta S) n) : n ∈ S := by
  rcases h with ⟨l, hl, rfl⟩
  exact list_sum_mem_S (fun a ha => cleanGens_subset_S S a (hl a ha))

/-- The structural carrier identity for a depth-four concentrated semigroup:
`x ∈ S` iff `x ∈ ⟨m, m + Δ⟩` or `x ≥ c`. -/
lemma concentratedQ4_carrier_iff (S : NS) (hq : S.q = 4)
    (hconc : S.Pleft = firstLevelPrims S) (x : ℕ) :
    x ∈ S ↔ Sinf S.mult (Delta S) x ∨ S.conductor ≤ x := by
  constructor
  · intro hxS
    by_cases hxc : S.conductor ≤ x
    · exact Or.inr hxc
    · left
      have hxlt : x < S.conductor := Nat.lt_of_not_ge hxc
      have key : ∀ y < S.conductor, y ∈ S → Sinf S.mult (Delta S) y := by
        intro y
        induction y using Nat.strong_induction_on with
        | ind y ih =>
            intro hylt hyS
            by_cases hy0 : y = 0
            · subst y
              exact GenMonoid.zero _
            · have hypos : 0 < y := Nat.pos_of_ne_zero hy0
              by_cases hprim : S.IsPrimitive y
              · have hyP : y ∈ S.Pleft := (S.mem_Pleft).2 ⟨(S.mem_primitives).2 hprim, hylt⟩
                rw [hconc, firstLevelPrims, Finset.mem_insert] at hyP
                rcases hyP with rfl | hyX
                · exact GenMonoid.of_mem (by simp [cleanGens])
                · have hyge : S.mult ≤ y := Section5.Xlevel_ge_mult (by norm_num : 1 ≤ 1) hyX
                  have hd : y - S.mult ∈ Delta S := by
                    rw [Delta, Finset.mem_image]
                    exact ⟨y, hyX, rfl⟩
                  have hmem : S.mult + (y - S.mult) ∈ cleanGens S.mult (Delta S) := by
                    rw [cleanGens, Finset.mem_insert]
                    right
                    exact Finset.mem_image.mpr ⟨y - S.mult, hd, rfl⟩
                  have hyeq : S.mult + (y - S.mult) = y := Nat.add_sub_cancel' hyge
                  rw [hyeq] at hmem
                  exact GenMonoid.of_mem hmem
              · have hyD : y ∈ Paper7.Dset S :=
                  (Paper7.mem_Dset_iff_not_isPrimitive hyS hypos).2 hprim
                rcases hyD with ⟨a, b, haS, hbS, hap, hbp, rfl⟩
                have hax : a < a + b := by omega
                have hbx : b < a + b := by omega
                have halt : a < S.conductor := by omega
                have hblt : b < S.conductor := by omega
                exact GenMonoid.add (ih a hax halt haS) (ih b hbx hblt hbS)
      exact key x hxlt hxS
  · intro h
    rcases h with h | h
    · exact genMonoid_mem_S h
    · exact S.mem_of_conductor_le h

/-- The carrier equality of a depth-four concentrated semigroup and its
model `cleanNS 2 m ρ Δ`. -/
theorem concentratedQ4_carrier_eq (S : NS) (hq : S.q = 4)
    (hconc : S.Pleft = firstLevelPrims S) :
    S.carrier = cleanCarrier 2 S.mult S.rho (Delta S) := by
  apply Set.ext
  intro x
  rw [cleanCarrier]
  change x ∈ S ↔ Sinf S.mult (Delta S) x ∨ cleanThreshold 2 S.mult S.rho ≤ x
  rw [concentratedQ4_carrier_iff S hq hconc x]
  have hthr : cleanThreshold 2 S.mult S.rho = S.conductor := by
    unfold cleanThreshold
    have h := S.conductor_eq_q_mul_sub_rho
    rw [hq] at h
    omega
  rw [hthr]

/-- Two numerical semigroups with the same carrier are equal. -/
lemma NS.ext_carrier {S T : NS} (h : S.carrier = T.carrier) : S = T := by
  cases S with | mk c1 z1 a1 f1 e1 =>
  cases T with | mk c2 z2 a2 f2 e2 =>
  simp only [NS.mk.injEq]
  exact h

/-- Every depth-four concentrated semigroup is the model semigroup
`cleanNS 2 m ρ Δ`. -/
theorem concentratedQ4_eq_cleanNS (S : NS) (hq : S.q = 4)
    (hconc : S.Pleft = firstLevelPrims S) :
    S = cleanNS 2 S.mult S.rho (Delta S)
      (by norm_num) (two_le_mult S) (lem_tau S hq)
      (fun d hd => delta_pos hd) := by
  apply NS.ext_carrier
  exact concentratedQ4_carrier_eq S hq hconc

/-! ## The model semigroup from valid data -/

/-- The conductor-exactness condition for concentrated data `(m, ρ, Δ)`:
`2 ≤ m`, `ρ ≤ m - 2`, `Δ ⊆ [1, m - ρ - 1]`, and
`4m - ρ - 1 ∉ ⟨m, m + Δ⟩`. -/
def ValidConcentrated (m rho : ℕ) (Δ : Finset ℕ) : Prop :=
  2 ≤ m ∧ rho ≤ m - 2 ∧ (∀ d ∈ Δ, 1 ≤ d ∧ d ≤ m - rho - 1) ∧
    ¬ GenMonoid (cleanGens m Δ) (4 * m - rho - 1)

/-- Valid data is exactly the hypothesis list of the finite checks. -/
lemma validConcentrated_iff {m rho : ℕ} {Δ : Finset ℕ} :
    ValidConcentrated m rho Δ ↔
      2 ≤ m ∧ rho ≤ m - 2 ∧ (∀ d ∈ Δ, 1 ≤ d ∧ d ≤ m - rho - 1) ∧
        ¬ GenMonoid (cleanGens m Δ) (4 * m - rho - 1) := Iff.rfl

/-- The conductor threshold is at least `2`. -/
lemma two_le_cleanThreshold {r m rho : ℕ}
    (hr : 1 ≤ r) (hm : 2 ≤ m) (hrho : rho ≤ m - 2) :
    2 ≤ cleanThreshold r m rho := by
  have h1 : rho + 2 ≤ m := by omega
  have h2 : m ≤ 2 * r * m := by
    have h1r : 1 ≤ 2 * r := by omega
    calc m = 1 * m := by ring
      _ ≤ (2 * r) * m := Nat.mul_le_mul_right m h1r
  have h3 : rho + 2 ≤ 2 * r * m := le_trans h1 h2
  have hAle : rho ≤ 2 * r * m := by omega
  have hgoal : 2 + rho ≤ 2 * r * m := by omega
  rw [← Nat.sub_add_cancel hAle] at hgoal
  unfold cleanThreshold
  exact Nat.le_of_add_le_add_right hgoal

/-- The multiplicity of a model semigroup is `m`. -/
theorem cleanNS_mult (r m rho : ℕ) (Δ : Finset ℕ)
    (hr : 1 ≤ r) (hm : 2 ≤ m) (hrho : rho ≤ m - 2)
    (hΔ : ∀ d ∈ Δ, 1 ≤ d) :
    (cleanNS r m rho Δ hr hm hrho hΔ).mult = m := by
  set S := cleanNS r m rho Δ hr hm hrho hΔ
  have hmemm : m ∈ S := Or.inl (GenMonoid.of_mem (by simp [cleanGens]))
  have hmpos : 0 < m := by omega
  apply le_antisymm
  · exact S.mult_le hmemm hmpos
  · have hmem : S.mult ∈ cleanCarrier r m rho Δ := S.mult_mem
    have hgens : ∀ g ∈ cleanGens m Δ, m ≤ g := cleanGens_ge hΔ
    rcases hmem with h | h
    · rcases GenMonoid.sum_ge hgens h with h0 | hle
      · have := S.mult_pos; omega
      · exact hle
    · unfold cleanThreshold at h
      have hmle : 2 * m ≤ 2 * r * m :=
        Nat.mul_le_mul_right m (by omega : 2 ≤ 2 * r)
      have hmrho : m + rho ≤ 2 * r * m := by
        have hm2 : m + rho ≤ 2 * m := by omega
        exact le_trans hm2 hmle
      have hsub : m ≤ 2 * r * m - rho := by omega
      omega

/-- If the conductor-exactness condition holds, the model semigroup has
conductor `2rm - ρ`. -/
theorem cleanNS_conductor (r m rho : ℕ) (Δ : Finset ℕ)
    (hr : 1 ≤ r) (hm : 2 ≤ m) (hrho : rho ≤ m - 2)
    (hΔ : ∀ d ∈ Δ, 1 ≤ d)
    (hcond : ¬ GenMonoid (cleanGens m Δ) (2 * r * m - rho - 1)) :
    (cleanNS r m rho Δ hr hm hrho hΔ).conductor = 2 * r * m - rho := by
  set S := cleanNS r m rho Δ hr hm hrho hΔ
  have hthr : 2 ≤ cleanThreshold r m rho :=
    two_le_cleanThreshold hr hm hrho
  have hthr' : 1 ≤ 2 * r * m - rho := by
    have h := hthr; unfold cleanThreshold at h; omega
  have hK : 2 * r * m - rho - 1 + 1 = 2 * r * m - rho := by omega
  have hnotmem : 2 * r * m - rho - 1 ∉ S := by
    intro h
    rcases h with h | h
    · exact hcond h
    · have hge : cleanThreshold r m rho ≤ 2 * r * m - rho - 1 := h
      unfold cleanThreshold at hge
      omega
  have hfrob_le : S.frob ≤ 2 * r * m - rho - 1 := by
    by_contra hnot
    have hge : 2 * r * m - rho - 1 < S.frob := by omega
    have hge' : cleanThreshold r m rho ≤ S.frob := by
      unfold cleanThreshold; omega
    exact S.frob_not_mem (Or.inr hge')
  have hfrob_ge : 2 * r * m - rho - 1 ≤ S.frob := S.le_frob hnotmem
  have hfrob : S.frob = 2 * r * m - rho - 1 := le_antisymm hfrob_le hfrob_ge
  unfold NS.conductor
  rw [hfrob, hK]

/-- A model semigroup element below the threshold is in the generated monoid. -/
lemma cleanNS_mem_gen_of_lt (r m rho : ℕ) (Δ : Finset ℕ)
    (hr : 1 ≤ r) (hm : 2 ≤ m) (hrho : rho ≤ m - 2)
    (hΔ : ∀ d ∈ Δ, 1 ≤ d) {x : ℕ}
    (hx : x ∈ cleanNS r m rho Δ hr hm hrho hΔ)
    (hlt : x < cleanThreshold r m rho) :
    Sinf m Δ x := by
  rcases hx with h | h
  · exact h
  · omega

/-- `X_1` of the model semigroup `cleanNS 2 m ρ Δ` is exactly
`{m + δ : δ ∈ Δ}`. -/
theorem cleanNS_Xlevel_one (m rho : ℕ) (Δ : Finset ℕ)
    (hvalid : ValidConcentrated m rho Δ) :
    let S := cleanNS 2 m rho Δ (by norm_num) hvalid.1 hvalid.2.1
      (fun d hd => (hvalid.2.2.1 d hd).1)
    S.Xlevel 1 = Δ.image (fun d => m + d) := by
  intro S
  have hm : 2 ≤ m := hvalid.1
  have hrho : rho ≤ m - 2 := hvalid.2.1
  have hΔ : ∀ d ∈ Δ, 1 ≤ d ∧ d ≤ m - rho - 1 := hvalid.2.2.1
  have hΔpos : ∀ d ∈ Δ, 1 ≤ d := fun d hd => (hΔ d hd).1
  have hmult : S.mult = m := cleanNS_mult 2 m rho Δ (by norm_num) hm hrho hΔpos
  have hcond : ¬ GenMonoid (cleanGens m Δ) (2 * 2 * m - rho - 1) := by
    simpa using hvalid.2.2.2
  have hcondS : S.conductor = 4 * m - rho :=
    cleanNS_conductor 2 m rho Δ (by norm_num) hm hrho hΔpos hcond
  have hq : S.q = 4 := by
    unfold NS.q
    rw [hcondS, hmult]
    have hlow : 4 * m ≤ 4 * m - rho + m - 1 := by omega
    have hhigh : 4 * m - rho + m - 1 < 5 * m := by omega
    exact Nat.div_eq_of_lt_le (k := 4) (n := m) (m := 4 * m - rho + m - 1) hlow hhigh
  have hrhoS : S.rho = rho := by
    unfold NS.rho
    rw [hq, hmult, hcondS]
    have hle : rho ≤ 4 * m := by omega
    omega
  have hgens : ∀ g ∈ cleanGens m Δ, m ≤ g := cleanGens_ge hΔpos
  ext x
  constructor
  · intro hx
    have hx' := (S.mem_Xlevel).1 hx
    have hxS : x ∈ S := (S.mem_apery).1 hx'.1 |>.1
    have hlev : S.inLevel 1 x := hx'.2
    have hlev' : m - rho ≤ x ∧ x < 2 * m - rho := by
      have h := hlev
      unfold NS.inLevel at h
      rw [hmult, hrhoS] at h
      constructor
      · simpa using h.1
      · have h2 : (1 + 1) * m = 2 * m := by ring
        rw [h2] at h
        exact h.2
    have hxlt : x < 2 * m - rho := hlev'.2
    have hxthr : x < cleanThreshold 2 m rho := by
      unfold cleanThreshold
      have hrho' : rho ≤ m - 2 := hrho
      omega
    have hgen : Sinf m Δ x := cleanNS_mem_gen_of_lt 2 m rho Δ (by norm_num) hm hrho
      hΔpos hxS hxthr
    rcases hgen with ⟨l, hl, hsum⟩
    cases l with
    | nil =>
        simp at hsum
        have hlow : m - rho ≤ x := hlev'.1
        have hpos : 0 < m - rho := by omega
        omega
    | cons g t =>
        cases t with
        | nil =>
            simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
            have hg : g ∈ cleanGens m Δ := hl g (by simp)
            rcases cleanGens_mem_self hg with hg1 | ⟨d, hd, hg1⟩
            · -- `g = m`, hence `x = m`, which is not Apéry
              have hxm : x = m := by omega
              have hapx : S.IsApery x := (S.mem_apery).mp hx'.1
              have hapm : S.IsApery S.mult := by rw [hmult, ← hxm]; exact hapx
              exact absurd hapm (Section5.not_isApery_mult S)
            · -- `g = m + d`
              rw [Finset.mem_image]
              exact ⟨d, hd, by omega⟩
        | cons b t' =>
            exfalso
            have hg : m ≤ g := hgens g (hl g (by simp))
            have hb : m ≤ b := hgens b (hl b (by simp))
            simp only [List.sum_cons] at hsum
            omega
  · intro hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨d, hd, rfl⟩
    have hd' := hΔ d hd
    have hdpos : 1 ≤ d := hd'.1
    have hdub : d ≤ m - rho - 1 := hd'.2
    have hma : m - rho - 1 + (rho + 1) = m := by omega
    have h1le : d + (rho + 1) ≤ m := by
      have := Nat.add_le_add_right hdub (rho + 1)
      omega
    have hdub' : d + rho < m := by omega
    have hS : m + d ∈ S := Or.inl (GenMonoid.of_mem (by
      rw [cleanGens, Finset.mem_insert]
      right
      exact Finset.mem_image.mpr ⟨d, hd, rfl⟩))
    have hlev : S.inLevel 1 (m + d) := by
      unfold NS.inLevel
      rw [hmult, hrhoS, one_mul]
      have h2 : (1 + 1) * m = 2 * m := by ring
      rw [h2]
      constructor <;> omega
    have hap : S.IsApery (m + d) := by
      refine ⟨hS, Or.inr ?_⟩
      intro hsub
      have hdm : m + d - S.mult = d := by rw [hmult]; omega
      rw [hdm] at hsub
      have hmem : d ∈ S := hsub
      have hthr : d < cleanThreshold 2 m rho := by
        unfold cleanThreshold; omega
      have hgen : Sinf m Δ d := cleanNS_mem_gen_of_lt 2 m rho Δ (by norm_num) hm hrho
        hΔpos hmem hthr
      rcases hgen with ⟨l, hl, hsum⟩
      cases l with
      | nil => simp at hsum; omega
      | cons g t =>
          have hg : m ≤ g := hgens g (hl g (by simp))
          have hsum' : g + t.sum = d := by
            simp only [List.sum_cons] at hsum
            exact hsum
          have hsumge : m ≤ g + t.sum := by
            have : 0 ≤ t.sum := Nat.zero_le _
            omega
          omega
    exact (S.mem_Xlevel).2 ⟨(S.mem_apery).2 hap, hlev⟩

/-- `P ∩ L` of the model semigroup is `{m} ∪ {m + δ : δ ∈ Δ}`. -/
theorem cleanNS_Pleft (m rho : ℕ) (Δ : Finset ℕ)
    (hvalid : ValidConcentrated m rho Δ)
    (hΔpos : ∀ d ∈ Δ, 1 ≤ d) :
    let S := cleanNS 2 m rho Δ (by norm_num) hvalid.1 hvalid.2.1 hΔpos
    S.Pleft = firstLevelPrims S := by
  intro S
  have hm : 2 ≤ m := hvalid.1
  have hmult : S.mult = m := cleanNS_mult 2 m rho Δ (by norm_num) hvalid.1
    hvalid.2.1 hΔpos
  have hcond : ¬ GenMonoid (cleanGens m Δ) (2 * 2 * m - rho - 1) := by
    simpa using hvalid.2.2.2
  have hcondS : S.conductor = 4 * m - rho := cleanNS_conductor 2 m rho Δ (by norm_num)
    hvalid.1 hvalid.2.1 hΔpos hcond
  have hX1 : S.Xlevel 1 = Δ.image (fun d => m + d) :=
    cleanNS_Xlevel_one m rho Δ hvalid
  have hfirst : firstLevelPrims S = cleanGens m Δ := by
    rw [firstLevelPrims, hmult, hX1, cleanGens]
  rw [hfirst]
  apply Finset.Subset.antisymm
  · intro x hx
    have hx' := (S.mem_Pleft).1 hx
    have hxprim := (S.mem_primitives).1 hx'.1
    have hxc : x < S.conductor := hx'.2
    have hxS : x ∈ S := hxprim.1
    have hxthr : x < cleanThreshold 2 m rho := by
      unfold cleanThreshold
      rw [hcondS] at hxc
      omega
    have hgen : Sinf m Δ x := cleanNS_mem_gen_of_lt 2 m rho Δ (by norm_num) hvalid.1
      hvalid.2.1 hΔpos hxS hxthr
    rcases hgen with ⟨l, hl, hsum⟩
    cases l with
    | nil => simp at hsum; have := hxprim.2.1; omega
    | cons g t =>
        cases t with
        | nil =>
            simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
            rw [← hsum]
            exact hl g (by simp)
        | cons b t' =>
            exfalso
            have hgS : g ∈ S := Or.inl (GenMonoid.of_mem (hl g (by simp)))
            have htS : b + t'.sum ∈ S := by
              have hsumlist : (b :: t').sum = b + t'.sum := rfl
              rw [← hsumlist]
              apply list_sum_mem_S
              intro a ha
              exact Or.inl (GenMonoid.of_mem (hl a (by simp [ha])))
            have hgpos : 0 < g := by
              have hge : m ≤ g := cleanGens_ge hΔpos g (hl g (by simp))
              omega
            have htpos : 0 < b + t'.sum := by
              have hb : m ≤ b := cleanGens_ge hΔpos b (hl b (by simp))
              omega
            simp only [List.sum_cons] at hsum
            exact hxprim.2.2 g (b + t'.sum) hgS htS hgpos htpos hsum.symm
  · intro g hg
    have hgS : g ∈ S := Or.inl (GenMonoid.of_mem hg)
    have hg_lt : g < S.conductor := by
      rw [hcondS]
      rcases cleanGens_mem_self hg with hg1 | ⟨d, hd, hg1⟩
      · rw [hg1]
        have hrr : rho ≤ m - 2 := hvalid.2.1
        omega
      · rw [hg1]
        have := hvalid.2.2.1 d hd; omega
    have hprim : S.IsPrimitive g := by
      refine ⟨hgS, ?_, ?_⟩
      · rcases cleanGens_mem_self hg with hg1 | ⟨d, hd, hg1⟩
        · rw [hg1, ← hmult]
          exact S.mult_pos
        · rw [hg1]
          have := hvalid.2.2.1 d hd; omega
      · intro a b haS hbS hapos hbpos heq
        have hage : S.mult ≤ a := S.mult_le haS hapos
        have hbge : S.mult ≤ b := S.mult_le hbS hbpos
        rw [hmult] at hage hbge
        rcases cleanGens_mem_self hg with hg1 | ⟨d, hd, hg1⟩
        · rw [hg1] at heq; omega
        · rw [hg1] at heq
          have := hvalid.2.2.1 d hd; omega
    rw [S.mem_Pleft]
    exact ⟨(S.mem_primitives).2 hprim, hg_lt⟩

/-- Every valid data `(m, ρ, Δ)` gives a concentrated depth-four semigroup
with multiplicity `m`, depth `4`, parameter `ρ`, and `P ∩ L = {m} ∪ (m + Δ)`. -/
theorem cleanNS_spec (m rho : ℕ) (Δ : Finset ℕ)
    (hvalid : ValidConcentrated m rho Δ)
    (hΔpos : ∀ d ∈ Δ, 1 ≤ d) :
    let S := cleanNS 2 m rho Δ (by norm_num) hvalid.1 hvalid.2.1 hΔpos
    S.mult = m ∧ S.conductor = 4 * m - rho ∧ S.q = 4 ∧ S.rho = rho ∧
      ConcentratedQ4 S ∧ S.Pleft.card = 1 + Δ.card ∧
      S.alpha 1 = Δ.card := by
  intro S
  have hcond : ¬ GenMonoid (cleanGens m Δ) (2 * 2 * m - rho - 1) := by
    simpa using hvalid.2.2.2
  have hmult : S.mult = m := cleanNS_mult 2 m rho Δ (by norm_num) hvalid.1
    hvalid.2.1 hΔpos
  have hcond' : S.conductor = 4 * m - rho := cleanNS_conductor 2 m rho Δ (by norm_num)
    hvalid.1 hvalid.2.1 hΔpos hcond
  have hq : S.q = 4 := by
    unfold NS.q
    rw [hcond', hmult]
    have hrho : rho ≤ m - 2 := hvalid.2.1
    have hm : 2 ≤ m := hvalid.1
    have hlow : 4 * m ≤ 4 * m - rho + m - 1 := by omega
    have hhigh : 4 * m - rho + m - 1 < 5 * m := by omega
    exact Nat.div_eq_of_lt_le (k := 4) (n := m) (m := 4 * m - rho + m - 1) hlow hhigh
  have hrho : S.rho = rho := by
    unfold NS.rho
    rw [hq, hmult, hcond']
    have hm : 2 ≤ m := hvalid.1
    have hrr : rho ≤ m - 2 := hvalid.2.1
    have hle : rho ≤ 4 * m := by omega
    omega
  have hPleft : S.Pleft = firstLevelPrims S := cleanNS_Pleft m rho Δ hvalid hΔpos
  have hX1 : S.Xlevel 1 = Δ.image (fun d => m + d) :=
    cleanNS_Xlevel_one m rho Δ hvalid
  have hcardP : S.Pleft.card = 1 + Δ.card := by
    rw [hPleft, firstLevelPrims, hmult, hX1]
    have hnot : m ∉ Δ.image (fun d => m + d) := by
      intro hm'
      rw [Finset.mem_image] at hm'
      rcases hm' with ⟨d, hd, hd_eq⟩
      have := hvalid.2.2.1 d hd
      omega
    rw [Finset.card_insert_of_notMem hnot]
    rw [Finset.card_image_of_injOn (f := fun d => m + d) (s := Δ)
      (fun a ha b hb hab => by change m + a = m + b at hab; omega)]
    omega
  have halpha1 : S.alpha 1 = Δ.card := by
    unfold NS.alpha
    rw [ite_eq_left (by omega : 1 < S.q)]
    rw [hX1]
    exact Finset.card_image_of_injOn (f := fun d => m + d) (s := Δ)
      (fun a ha b hb hab => by change m + a = m + b at hab; omega)
  exact ⟨hmult, hcond', hq, hrho, ⟨hq, hPleft⟩, hcardP, halpha1⟩

/-- The data of a depth-four concentrated semigroup is valid. -/
theorem concentratedQ4_validData (S : NS) (hq : S.q = 4)
    (hconc : S.Pleft = firstLevelPrims S) :
    ValidConcentrated S.mult S.rho (Delta S) := by
  refine ⟨two_le_mult S, lem_tau S hq, ?_, ?_⟩
  · intro d hd
    exact Delta_bounds hd
  · intro hmem
    have hS : 4 * S.mult - S.rho - 1 ∈ S := by
      obtain ⟨l, hl, hsum⟩ := hmem
      rw [← hsum]
      exact list_sum_mem_S (fun a ha => cleanGens_subset_S S a (hl a ha))
    have hc : S.conductor = 4 * S.mult - S.rho := by
      have h := S.conductor_eq_q_mul_sub_rho
      rw [hq] at h
      omega
    have hfrob : S.frob = 4 * S.mult - S.rho - 1 := by
      unfold NS.conductor at hc
      omega
    have hmemf : S.frob ∈ S := by rw [hfrob]; exact hS
    exact S.frob_not_mem hmemf

end Paper10
end NumericalSemigroup
