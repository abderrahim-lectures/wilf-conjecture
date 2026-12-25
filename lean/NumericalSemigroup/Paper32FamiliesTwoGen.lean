import NumericalSemigroup.Paper32FamiliesPseudo

namespace NumericalSemigroup
namespace Paper32Families

open Classical
open NumericalSemigroup.AperyCertificate

set_option linter.unusedVariables false

/-! ## The semigroup `S = <m, k*m+1>` -/

/-- Candidate Apéry table value at `n`: `(n mod m) * (k*m+1)`. -/
def w2 (m k n : ℕ) : ℕ := (n % m) * (k * m + 1)

/-- Carrier of `S = <m, k*m+1>`, defined as the set where the Apéry table
dominates `n`. -/
def twoGenCarrier (m k : ℕ) : Set ℕ := {n | w2 m k n ≤ n}

lemma twoGenCarrier_add {m k a b : ℕ}
    (ha : a ∈ twoGenCarrier m k) (hb : b ∈ twoGenCarrier m k) :
    a + b ∈ twoGenCarrier m k := by
  change w2 m k (a + b) ≤ a + b
  change w2 m k a ≤ a at ha
  change w2 m k b ≤ b at hb
  unfold w2 at *
  rw [Nat.add_mod]
  calc ((a % m + b % m) % m) * (k * m + 1)
      ≤ (a % m + b % m) * (k * m + 1) :=
        Nat.mul_le_mul_right _ (Nat.mod_le _ _)
    _ = (a % m) * (k * m + 1) + (b % m) * (k * m + 1) := by ring
    _ ≤ a + b := add_le_add ha hb

lemma twoGenCarrier_mul {m k x : ℕ} (hx : x ∈ twoGenCarrier m k) :
    ∀ c : ℕ, c * x ∈ twoGenCarrier m k := by
  intro c
  induction c with
  | zero =>
      show w2 m k (0 * x) ≤ 0 * x
      unfold w2
      simp
  | succ c ih =>
      rw [Nat.succ_mul]
      exact twoGenCarrier_add ih hx

lemma twoGenCarrier_finite_compl (m k : ℕ) (hm : 2 ≤ m) :
    {n : ℕ | n ∉ twoGenCarrier m k}.Finite := by
  apply Set.Finite.subset (s := Set.Iio (k * m * (m - 1) + m))
    (Set.finite_lt_nat _)
  intro n hn
  simp only [Set.mem_setOf_eq, Set.mem_Iio] at hn ⊢
  by_contra hge
  have hge' : k * m * (m - 1) + m ≤ n := by omega
  apply hn
  unfold twoGenCarrier w2
  have hmpos : 0 < m := by omega
  have hrm : n % m ≤ m - 1 := by
    have hlt := Nat.mod_lt n hmpos
    omega
  have h1 : (n % m) * (k * m + 1) ≤ (m - 1) * (k * m + 1) :=
    Nat.mul_le_mul_right _ hrm
  have h2 : (m - 1) * (k * m + 1) = k * m * (m - 1) + (m - 1) := by ring
  calc (n % m) * (k * m + 1)
      ≤ (m - 1) * (k * m + 1) := h1
    _ = k * m * (m - 1) + (m - 1) := h2
    _ ≤ k * m * (m - 1) + m := Nat.add_le_add_left (by omega) _
    _ ≤ n := hge'

lemma one_not_mem_twoGenCarrier {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) :
    1 ∉ twoGenCarrier m k := by
  intro h
  change w2 m k 1 ≤ 1 at h
  unfold w2 at h
  have hmod1 : 1 % m = 1 := Nat.mod_eq_of_lt (by omega)
  rw [hmod1, Nat.one_mul] at h
  have hmk : 2 ≤ k * m := by
    have := Nat.mul_le_mul hk hm
    simpa using this
  omega

/-- The numerical semigroup `S = <m, k*m+1>` for `m ≥ 2`, `k ≥ 1`. -/
def twoGenNS (m k : ℕ) (hm : 2 ≤ m) (hk : 1 ≤ k) : NS where
  carrier := twoGenCarrier m k
  zero_mem := by
    change w2 m k 0 ≤ 0
    unfold w2
    simp
  add_mem := fun {a b} ha hb => twoGenCarrier_add ha hb
  finite_compl := twoGenCarrier_finite_compl m k hm
  exists_gap := ⟨1, one_not_mem_twoGenCarrier hm hk⟩

lemma twoGenNS_mem_iff (m k : ℕ) (hm : 2 ≤ m) (hk : 1 ≤ k) (n : ℕ) :
    n ∈ twoGenNS m k hm hk ↔ ∃ a b : ℕ, n = a * m + b * (k * m + 1) := by
  set S := twoGenNS m k hm hk
  constructor
  · intro hn
    change w2 m k n ≤ n at hn
    unfold w2 at hn
    let r := n % m
    let q := n / m
    have hn_eq : n = r + m * q := by
      have h := Nat.mod_add_div n m
      dsimp [r, q]
      omega
    change r * (k * m + 1) ≤ n at hn
    rw [hn_eq] at hn
    have hmpos : 0 < m := by omega
    have hrlt : r < m := Nat.mod_lt n hmpos
    have hrew : r * (k * m + 1) = r + (r * k) * m := by ring
    rw [hrew] at hn
    have hle'' : (r * k) * m ≤ q * m := by
      have hcomm : m * q = q * m := Nat.mul_comm m q
      omega
    have hle_k : r * k ≤ q := Nat.le_of_mul_le_mul_right hle'' hmpos
    refine ⟨q - r * k, r, ?_⟩
    have hsubq : r * k + (q - r * k) = q := Nat.add_sub_of_le hle_k
    have hcalc : r + m * q = (q - r * k) * m + r * (k * m + 1) := by
      calc r + m * q = r + m * (r * k + (q - r * k)) := by rw [hsubq]
        _ = r + m * (r * k) + m * (q - r * k) := by rw [Nat.mul_add, Nat.add_assoc]
        _ = (q - r * k) * m + r * (k * m + 1) := by
              rw [Nat.mul_comm m (q - r * k), Nat.mul_comm m (r * k)]
              ring
    rw [hn_eq, hcalc]
  · rintro ⟨a, b, rfl⟩
    change a * m + b * (k * m + 1) ∈ twoGenCarrier m k
    have hm_carrier : m ∈ twoGenCarrier m k := by
      change w2 m k m ≤ m
      unfold w2
      rw [Nat.mod_self]
      simp
    have hkm_carrier : k * m + 1 ∈ twoGenCarrier m k := by
      change w2 m k (k * m + 1) ≤ k * m + 1
      unfold w2
      have hmpos : 0 < m := by omega
      have hmod : (k * m + 1) % m = 1 := by
        have hrew : k * m + 1 = 1 + k * m := by ring
        rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : 1 < m)]
      rw [hmod, Nat.one_mul]
    have hma := twoGenCarrier_mul hm_carrier a
    have hmb := twoGenCarrier_mul hkm_carrier b
    exact twoGenCarrier_add hma hmb

lemma twoGen_mult (m k : ℕ) (hm : 2 ≤ m) (hk : 1 ≤ k) :
    (twoGenNS m k hm hk).mult = m := by
  set S := twoGenNS m k hm hk
  have hmpos : 0 < m := by omega
  apply le_antisymm
  · have hmS : m ∈ S := by
      change w2 m k m ≤ m
      unfold w2
      rw [Nat.mod_self]
      simp
    exact S.mult_le hmS hmpos
  · have hmem : S.mult ∈ S := S.mult_mem
    have hpos : 0 < S.mult := S.mult_pos
    change w2 m k S.mult ≤ S.mult at hmem
    by_contra hlt
    have hltm : S.mult < m := by omega
    unfold w2 at hmem
    rw [Nat.mod_eq_of_lt hltm] at hmem
    have hge1 : 1 ≤ k * m + 1 := by
      have hmk : 2 ≤ k * m := by
        have := Nat.mul_le_mul hk hm
        simpa using this
      omega
    have hle : S.mult ≤ S.mult * (k * m + 1) := by
      calc S.mult = S.mult * 1 := by rw [Nat.mul_one]
        _ ≤ S.mult * (k * m + 1) := Nat.mul_le_mul_left S.mult hge1
    have heq : S.mult * (k * m + 1) = S.mult := le_antisymm hmem hle
    have h1eq : k * m + 1 = 1 :=
      Nat.eq_of_mul_eq_mul_left hpos (by rw [Nat.mul_one]; exact heq)
    have hmk : 2 ≤ k * m := by
      have := Nat.mul_le_mul hk hm
      simpa using this
    omega

lemma twoGen_w_mod (m k r : ℕ) : w2 m k r % m = r % m := by
  unfold w2
  have hrew : (r % m) * (k * m + 1) = r % m + ((r % m) * k) * m := by ring
  rw [hrew, Nat.add_mul_mod_self_right]
  exact Nat.mod_mod r m

lemma twoGen_w_mod_of_lt {m k r : ℕ} (hr : r < m) : w2 m k r % m = r := by
  rw [twoGen_w_mod, Nat.mod_eq_of_lt hr]

lemma twoGen_isAperyTable (m k : ℕ) (hm : 2 ≤ m) (hk : 1 ≤ k) :
    IsAperyTable (twoGenNS m k hm hk) (w2 m k) := by
  set S := twoGenNS m k hm hk
  have hmult : S.mult = m := twoGen_mult m k hm hk
  refine ⟨?hdmem, ?hdmod, ?hdmin⟩
  · intro r hr
    have hrm : r < m := by omega
    change (w2 m k r % m) * (k * m + 1) ≤ w2 m k r
    rw [twoGen_w_mod_of_lt hrm]
    change r * (k * m + 1) ≤ (r % m) * (k * m + 1)
    rw [Nat.mod_eq_of_lt hrm]
  · intro r hr
    have hrm : r < m := by omega
    rw [hmult]
    exact twoGen_w_mod_of_lt hrm
  · intro r hr
    have hrm : r < m := by omega
    by_cases hr0 : r = 0
    · left
      subst r
      rw [hmult]
      unfold w2
      rw [Nat.zero_mod]
      simp
      omega
    · right
      intro hsub
      have hge_m : m ≤ w2 m k r := by
        unfold w2
        rw [Nat.mod_eq_of_lt hrm]
        have hkpos : 0 < k := by omega
        have hrpos : 0 < r := by omega
        have hkm : m ≤ k * m := by
          have := Nat.mul_le_mul_right m hk
          simpa using this
        have hprod : r * (k * m + 1) ≥ 1 * (k * m + 1) :=
          Nat.mul_le_mul_right _ (by omega : 1 ≤ r)
        omega
      change w2 m k (w2 m k r - S.mult) ≤ w2 m k r - S.mult at hsub
      rw [hmult] at hsub
      have hsubmod : (w2 m k r - m) % m = r := by
        have hdec : w2 m k r = r + (r * k) * m := by
          unfold w2; rw [Nat.mod_eq_of_lt hrm]; ring
        have hrk : 0 < r * k := Nat.mul_pos (by omega) (by omega : 0 < k)
        have hsplit : r * k = (r * k - 1) + 1 := by omega
        have hsubeq : w2 m k r - m = r + (r * k - 1) * m := by
          rw [hdec]
          have hkmul : (r * k) * m = ((r * k - 1) + 1) * m := by
            conv_lhs => rw [hsplit]
          rw [hkmul, Nat.add_mul, one_mul]
          omega
        rw [hsubeq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrm]
      have hsub2 : w2 m k (w2 m k r - m) = w2 m k r := by
        change ((w2 m k r - m) % m) * (k * m + 1) = w2 m k r
        rw [hsubmod]
        change r * (k * m + 1) = (r % m) * (k * m + 1)
        rw [Nat.mod_eq_of_lt hrm]
      rw [hsub2] at hsub
      have hlt : w2 m k r - m < w2 m k r :=
        Nat.sub_lt (by omega) (by omega : 0 < m)
      omega

lemma twoGen_apery_eq_w (m k : ℕ) (hm : 2 ≤ m) (hk : 1 ≤ k) {r : ℕ}
    (hr : r < m) :
    ape (twoGenNS m k hm hk) r = r * (k * m + 1) := by
  set S := twoGenNS m k hm hk
  have ht := twoGen_isAperyTable m k hm hk
  have hmult : S.mult = m := twoGen_mult m k hm hk
  have hr' : r < S.mult := by omega
  have h := aperyTable_eq_aperyRep ht hr'
  rw [ape_eq hr']
  rw [← h]
  unfold w2
  rw [Nat.mod_eq_of_lt hr]

lemma twoGen_kw (m k : ℕ) (hm : 2 ≤ m) (hk : 1 ≤ k) {r : ℕ}
    (hr : r < m) :
    kw (twoGenNS m k hm hk) r = r * k := by
  set S := twoGenNS m k hm hk
  have hmult : S.mult = m := twoGen_mult m k hm hk
  have hr' : r < S.mult := by omega
  rw [kw_eq hr']
  unfold NS.kunzCoord
  have hap := twoGen_apery_eq_w m k hm hk hr
  have hrep : S.aperyRep ⟨r, hr'⟩ = r * (k * m + 1) := by
    have h1 : ape S r = S.aperyRep ⟨r, hr'⟩ := ape_eq hr'
    exact h1.symm.trans hap
  rw [hrep, hmult]
  have hrew : r * (k * m + 1) = r + (r * k) * m := by ring
  rw [hrew, Nat.add_mul_div_right r (r * k) (by omega : 0 < m)]
  rw [Nat.div_eq_of_lt hr, Nat.zero_add]

lemma twoGen_conductor (m k : ℕ) (hm : 2 ≤ m) (hk : 1 ≤ k) :
    (twoGenNS m k hm hk).conductor = k * m * (m - 1) := by
  have hmult : (twoGenNS m k hm hk).mult = m := twoGen_mult m k hm hk
  have ht := twoGen_isAperyTable m k hm hk
  have hmax := table_max ht
  have hm1lt : m - 1 < (twoGenNS m k hm hk).mult := by omega
  have hwm1_le : w2 m k (m - 1) ≤
      (twoGenNS m k hm hk).frob + (twoGenNS m k hm hk).mult :=
    hmax.1 (m - 1) hm1lt
  have hwm1_eq : w2 m k (m - 1) = (m - 1) * (k * m + 1) := by
    unfold w2
    rw [Nat.mod_eq_of_lt (by omega : m - 1 < m)]
  have hmaxeq : (twoGenNS m k hm hk).frob + (twoGenNS m k hm hk).mult =
      (m - 1) * (k * m + 1) := by
    obtain ⟨r, hr, hwr⟩ := hmax.2
    have hrm : r < m := by rwa [hmult] at hr
    have hrle : w2 m k r ≤ w2 m k (m - 1) := by
      unfold w2
      rw [Nat.mod_eq_of_lt hrm, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
      exact Nat.mul_le_mul_right _ (by omega)
    rw [hwr] at hrle
    rw [hwm1_eq] at hrle hwm1_le
    omega
  have hcon : (twoGenNS m k hm hk).conductor = k * m * (m - 1) := by
    have hF : (twoGenNS m k hm hk).frob + 1 = (twoGenNS m k hm hk).conductor := rfl
    have hrew : (m - 1) * (k * m + 1) = k * m * (m - 1) + (m - 1) := by ring
    omega
  exact hcon

lemma twoGen_q (m k : ℕ) (hm : 2 ≤ m) (hk : 1 ≤ k) :
    (twoGenNS m k hm hk).q = k * (m - 1) := by
  have hmult : (twoGenNS m k hm hk).mult = m := twoGen_mult m k hm hk
  have hcon : (twoGenNS m k hm hk).conductor = k * m * (m - 1) :=
    twoGen_conductor m k hm hk
  unfold NS.q
  rw [hcon, hmult]
  have hmpos : 0 < m := by omega
  have hA : k * m * (m - 1) + m - 1 = k * m * (m - 1) + (m - 1) := by omega
  have hrew : k * m * (m - 1) + (m - 1) = (m - 1) + (k * (m - 1)) * m := by
    ring
  rw [hA, hrew, Nat.add_mul_div_right (m - 1) (k * (m - 1)) hmpos]
  rw [Nat.div_eq_of_lt (by omega : m - 1 < m), Nat.zero_add]

lemma twoGen_special (m k : ℕ) (hm : 2 ≤ m) (hk : 1 ≤ k) :
    (twoGenNS m k hm hk).rho = 0 := by
  have hmult : (twoGenNS m k hm hk).mult = m := twoGen_mult m k hm hk
  have hq : (twoGenNS m k hm hk).q = k * (m - 1) := twoGen_q m k hm hk
  have hcon : (twoGenNS m k hm hk).conductor = k * m * (m - 1) :=
    twoGen_conductor m k hm hk
  unfold NS.rho
  rw [hq, hcon, hmult]
  have hcomm : k * (m - 1) * m = k * m * (m - 1) := by ring
  rw [hcomm, Nat.sub_self]

/-! ## Edges, targets, matching number -/

lemma twoGen_KEdges_mem (m k : ℕ) (hm : 2 ≤ m) (hk : 1 ≤ k) (p : ℕ × ℕ) :
    p ∈ KEdges (twoGenNS m k hm hk) ↔
      1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.1 + p.2 < m := by
  set S := twoGenNS m k hm hk
  have hmult : S.mult = m := twoGen_mult m k hm hk
  have hmpos : 0 < m := by omega
  rw [mem_KEdges]
  constructor
  · intro hp
    obtain ⟨h1, hle, h2m, hrne, heq⟩ := hp
    have h2m' : p.2 < m := by rwa [hmult] at h2m
    have hrne' : (p.1 + p.2) % m ≠ 0 := by rwa [hmult] at hrne
    have heq' := heq
    rw [hmult] at heq'
    by_contra hnot
    have hge : m ≤ p.1 + p.2 := by omega
    rcases lt_or_eq_of_le hge with hgt | heqsum
    · have hp1m : p.1 < m := by omega
      have hp2m : p.2 < m := h2m'
      have hre : (p.1 + p.2) % m = p.1 + p.2 - m := by
        rw [Nat.mod_eq_sub_mod (le_of_lt hgt)]
        exact Nat.mod_eq_of_lt (by omega)
      have hre_lt : p.1 + p.2 - m < m := by omega
      have hkwr : kw S (p.1 + p.2 - m) = (p.1 + p.2 - m) * k := by
        simpa [S] using twoGen_kw m k hm hk hre_lt
      have hkw1 : kw S p.1 = p.1 * k := by
        simpa [S] using twoGen_kw m k hm hk hp1m
      have hkw2 : kw S p.2 = p.2 * k := by
        simpa [S] using twoGen_kw m k hm hk hp2m
      rw [hre, hkwr, hkw1, hkw2, if_pos (le_of_lt hgt)] at heq'
      have hlt : (p.1 + p.2 - m) * k < p.1 * k + p.2 * k := by
        have hslt : p.1 + p.2 - m < p.1 + p.2 := by omega
        calc (p.1 + p.2 - m) * k < (p.1 + p.2) * k :=
              Nat.mul_lt_mul_of_pos_right hslt (by omega : 0 < k)
          _ = p.1 * k + p.2 * k := by ring
      omega
    · exact hrne' (by rw [heqsum, Nat.mod_self])
  · rintro ⟨h1, hle, hsum⟩
    have hp1m : p.1 < m := by omega
    have hp2m : p.2 < m := by omega
    have hsum' : p.1 + p.2 < S.mult := by omega
    have hmodne : (p.1 + p.2) % S.mult ≠ 0 := by
      rw [hmult, Nat.mod_eq_of_lt hsum]
      omega
    refine ⟨h1, hle, by omega, hmodne, ?_⟩
    rw [hmult, Nat.mod_eq_of_lt hsum]
    have hkw1 : kw S p.1 = p.1 * k := by
      simpa [S] using twoGen_kw m k hm hk hp1m
    have hkw2 : kw S p.2 = p.2 * k := by
      simpa [S] using twoGen_kw m k hm hk hp2m
    have hkws : kw S (p.1 + p.2) = (p.1 + p.2) * k := by
      simpa [S] using twoGen_kw m k hm hk hsum
    rw [hkw1, hkw2, hkws]
    have hif : ¬ m ≤ p.1 + p.2 := by omega
    rw [if_neg hif]
    ring

lemma twoGen_KTargets (m k : ℕ) (hm : 2 ≤ m) (hk : 1 ≤ k) :
    KTargets (twoGenNS m k hm hk) = Finset.Icc 2 (m - 1) := by
  set S := twoGenNS m k hm hk
  have hmult : S.mult = m := twoGen_mult m k hm hk
  ext r
  rw [mem_KTargets]
  constructor
  · rintro ⟨p, hp, hpr⟩
    have hpe := (twoGen_KEdges_mem m k hm hk p).1 hp
    obtain ⟨h1, hle, hsum⟩ := hpe
    have h2 : 1 ≤ p.2 := by omega
    have hrval : r = p.1 + p.2 := by
      rw [← hpr, hmult, Nat.mod_eq_of_lt hsum]
    rw [Finset.mem_Icc]
    omega
  · intro hr
    rw [Finset.mem_Icc] at hr
    obtain ⟨hr2, hrle⟩ := hr
    have hge : 1 ≤ r - 1 := by omega
    have hsumr : 1 + (r - 1) = r := by omega
    refine ⟨(1, r - 1), ?_, ?_⟩
    · apply (twoGen_KEdges_mem m k hm hk (1, r - 1)).2
      refine ⟨le_rfl, hge, ?_⟩
      omega
    · rw [hmult, show (1 + (r - 1)) % m = r from by
        rw [hsumr, Nat.mod_eq_of_lt (by omega)]]

lemma twoGen_KTargets_card (m k : ℕ) (hm : 2 ≤ m) (hk : 1 ≤ k) :
    (KTargets (twoGenNS m k hm hk)).card = m - 2 := by
  rw [twoGen_KTargets m k hm hk, Nat.card_Icc]
  omega

/-! ## The theorem `thm:two-generated` -/

theorem thm_two_generated (m k : ℕ) (hm : 2 ≤ m) (hk : 1 ≤ k) :
    let S := twoGenNS m k hm hk
    IsSpecial S ∧ S.q = k * (m - 1) ∧ S.embeddingDim = 2 ∧
      (XcapD S).card = m - 2 ∧ vm S = m - 2 ∧ margin S = 0 := by
  intro S
  have hρ : S.rho = 0 := twoGen_special m k hm hk
  have hq : S.q = k * (m - 1) := twoGen_q m k hm hk
  have hmult : S.mult = m := twoGen_mult m k hm hk
  have hcardK : (KTargets S).card = m - 2 := twoGen_KTargets_card m k hm hk
  have hcardX : (XcapD S).card = m - 2 := by
    rw [card_XcapD_eq_card_KTargets S, hcardK]
  have he2 : S.embeddingDim = 2 := by
    have h := embeddingDim_eq_mult_sub_card_KTargets S
    rw [hmult, hcardK] at h
    omega
  -- matching number: upper from KEdges endpoints, lower from complementary pairs
  have hKvm_upper : Kvm S ≤ m - 2 := by
    have h := KVm_le_mult_sub_two S hρ
    rwa [hmult] at h
  have hKvm_lower : m - 2 ≤ Kvm S := by
    let I : Finset ℕ := Finset.Icc 1 (S.mult - 2)
    have hI : ∀ i ∈ I, 1 ≤ i ∧ i ≤ S.mult - 2 := by
      intro i hi; rw [Finset.mem_Icc] at hi; exact hi
    have hcond : ∀ i ∈ I, kw S i + kw S (S.mult - 1 - i) = S.q := by
      intro i hi
      obtain ⟨hi1, hi2⟩ := hI i hi
      have himm : i < m := by omega
      have hjmm : S.mult - 1 - i < m := by omega
      have h1 : kw S i = i * k := by
        simpa [S] using twoGen_kw m k hm hk himm
      have hj_eq : S.mult - 1 - i = m - 1 - i := by omega
      have h2 : kw S (S.mult - 1 - i) = (m - 1 - i) * k := by
        rw [hj_eq]
        have := twoGen_kw m k hm hk (r := m - 1 - i) (by omega)
        simpa [S] using this
      rw [h1, h2, hq]
      have hsumidx : i + (m - 1 - i) = m - 1 := by omega
      calc i * k + (m - 1 - i) * k = (i + (m - 1 - i)) * k := by rw [Nat.add_mul]
        _ = (m - 1) * k := by rw [hsumidx]
        _ = k * (m - 1) := Nat.mul_comm _ _
    have hm2 : 2 ≤ S.mult := by omega
    have hclosed : ∀ i ∈ I, S.mult - 1 - i ∈ I := by
      intro i hi
      rw [Finset.mem_Icc] at hi ⊢
      omega
    have hhI : ∀ i ∈ I, i ≤ S.mult - 1 := by
      intro i hi; have := (hI i hi).2; omega
    have hMatch := isMatch_pairOf_image hρ hI hcond
    have hle := le_matchNum hMatch
    have hcov : covIdx (I.image (pairOf S.mult)) = S.mult - 2 := by
      unfold covIdx
      rw [biUnion_ep_image_pairOf, biUnion_ep_pairOf_eq hhI hclosed]
      dsimp [I]
      rw [Nat.card_Icc]
      omega
    rw [hcov] at hle
    have hK' : S.mult - 2 ≤ Kvm S := by simpa [Kvm] using hle
    have hK : m - 2 ≤ Kvm S := by rwa [hmult] at hK'
    exact hK
  have hKvm : Kvm S = m - 2 := le_antisymm hKvm_upper hKvm_lower
  have hvm : vm S = m - 2 := by
    rw [← Kvm_eq_vm S, hKvm]
  have hmargin : margin S = 0 := by
    unfold margin
    rw [he2, hvm, hcardX]
    ring
  exact ⟨hρ, hq, he2, hcardX, hvm, hmargin⟩

end Paper32Families
end NumericalSemigroup
