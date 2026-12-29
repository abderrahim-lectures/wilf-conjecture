import Mathlib

/-!
# Paper 15: general-K concentrated reduction lemmas

This file generalizes the combinatorial content of Paper 15's Lemmas
`lem:k9lp`, `lem:k9d3`, `lem:k9range`, and `lem:k10bound1`--`lem:k10bound3`
to a `K`-element set `Delta ⊆ [1,tau)`, with `m = tau + rho` and
`T = 2*tau + rho`.  The K9 version is retained separately.
-/

open scoped BigOperators

namespace Paper15.GeneralK

/-! ## Basic objects -/

/-- The sum of the entries of an unordered pair. -/
def pairSum (p : Sym2 ℕ) : ℕ :=
  Sym2.lift ⟨fun a b => a + b, fun a b => Nat.add_comm a b⟩ p

/-- The sum of the entries of an unordered triple multiset. -/
def tripleSum (z : Sym ℕ 3) : ℕ := (z : Multiset ℕ).sum

/-- Distinct pair sums `D₂`. -/
def D2 (Δ : Finset ℕ) : Finset ℕ := Δ.sym2.image pairSum

/-- Multiplicity of a pair sum among the `C(K+1,2)` unordered pairs. -/
def pairMult (Δ : Finset ℕ) (s : ℕ) : ℕ :=
  (Δ.sym2.filter (fun p => pairSum p = s)).card

/-- Low pair sums `D₂ ∩ [0,τ)`. -/
def D2low (Δ : Finset ℕ) (τ : ℕ) : Finset ℕ := (D2 Δ).filter (fun s => s < τ)

/-- `α₂ = |D₂_low \ Δ|`. -/
def alpha2 (Δ : Finset ℕ) (τ : ℕ) : ℕ := (D2low Δ τ \ Δ).card

/-- `|D₂_low ∩ Δ|`. -/
def inDlow (Δ : Finset ℕ) (τ : ℕ) : ℕ := (D2low Δ τ ∩ Δ).card

/-- Pair-multiset collisions `coll = C(K+1,2) - |D₂|`. -/
def coll (Δ : Finset ℕ) (K : ℕ) : ℕ := Nat.choose (K + 1) 2 - (D2 Δ).card

/-- High pair sums in `[τ,T)`. -/
def D2high (Δ : Finset ℕ) (τ ρ : ℕ) : Finset ℕ :=
  (D2 Δ).filter (fun s => τ ≤ s ∧ s < 2 * τ + ρ)

/-- Bad high pair sums. -/
def badHigh (Δ : Finset ℕ) (τ ρ : ℕ) : ℕ :=
  ((D2high Δ τ ρ).filter
    (fun s => s = τ + ρ ∨ s - (τ + ρ) ∈ Δ ∪ D2low Δ τ)).card

/-- Good high pair sums `U`. -/
def Ucount (Δ : Finset ℕ) (τ ρ : ℕ) : ℕ :=
  ((D2high Δ τ ρ).filter
    (fun s => s ≠ τ + ρ ∧ (s < τ + ρ ∨ s - (τ + ρ) ∉ Δ ∪ D2low Δ τ))).card

/-- `g = α₂ + U`. -/
def gcount (Δ : Finset ℕ) (τ ρ : ℕ) : ℕ := alpha2 Δ τ + Ucount Δ τ ρ

/-- Pair loss `loss = C(K+1,2) - g`. -/
def loss (Δ : Finset ℕ) (K : ℕ) (τ ρ : ℕ) : ℕ :=
  Nat.choose (K + 1) 2 - gcount Δ τ ρ

/-- `LP`, the number of pair multisets with sum `< τ`. -/
def LP (Δ : Finset ℕ) (τ : ℕ) : ℕ :=
  (Δ.sym2.filter (fun p => pairSum p < τ)).card

/-- Distinct triple sums `D₃`. -/
def D3 (Δ : Finset ℕ) : Finset ℕ := (Δ.sym 3).image tripleSum

/-- Low triple sums `D₃ ∩ (0,τ)`. -/
def D3low (Δ : Finset ℕ) (τ : ℕ) : Finset ℕ := (D3 Δ).filter (fun s => s < τ)

/-- `V = |D₃_low \ (Δ ∪ D₂_low)|`. -/
def Vcount (Δ : Finset ℕ) (τ : ℕ) : ℕ :=
  ((D3low Δ τ) \ (Δ ∪ D2low Δ τ)).card

/-- `W_aux` from the exact carry-corrected set formula. -/
def Waux (Δ : Finset ℕ) (τ ρ : ℕ) : ℕ :=
  ((D3 Δ).filter
    (fun s => τ ≤ s ∧ s < 2 * τ + ρ ∧ s ∉ D2 Δ ∧ s ≠ τ + ρ ∧
      (τ + ρ < s → s - (τ + ρ) ∉ Δ ∪ D2 Δ ∪ D3low Δ τ))).card

/-! ## Cardinality of the set of unordered triples -/

lemma card_sym_finset (s : Finset ℕ) (n : ℕ) :
    (s.sym n).card = Nat.choose (s.card + n - 1) n := by
  classical
  let T : Type := Sym {x // x ∈ s} n
  have hbij : (Finset.univ : Finset T).card = (s.sym n).card := by
    refine Finset.card_bij
      (fun (w : T) (_ : w ∈ Finset.univ) => Sym.map (Subtype.val : {x // x ∈ s} → ℕ) w)
      ?_ ?_ ?_
    · intro w _
      rw [Finset.mem_sym_iff]
      intro a ha
      rw [Sym.mem_map] at ha
      obtain ⟨b, _, rfl⟩ := ha
      exact b.2
    · intro w₁ _ w₂ _ h
      exact Sym.map_injective Subtype.val_injective n h
    · intro z hz
      have hzmem : ∀ a ∈ z, a ∈ s := (Finset.mem_sym_iff.mp hz)
      let f : {x // x ∈ z} → {x // x ∈ s} := fun x => ⟨x.1, hzmem x.1 x.2⟩
      refine ⟨Sym.map f z.attach, Finset.mem_univ _, ?_⟩
      have hcomp : (Subtype.val : {x // x ∈ s} → ℕ) ∘ f =
          (Subtype.val : {x // x ∈ z} → ℕ) := rfl
      rw [Sym.map_map, hcomp, Sym.attach_map_coe]
  rw [← hbij, Finset.card_univ]
  have hcardT : Fintype.card T = Nat.choose (s.card + n - 1) n := by
    rw [Sym.card_sym_eq_choose]
    congr 1
    rw [Fintype.card_coe]
  exact hcardT

/-! ## Membership and positivity helpers -/

lemma mem_D2_iff (Δ : Finset ℕ) {s : ℕ} :
    s ∈ D2 Δ ↔ ∃ a ∈ Δ, ∃ b ∈ Δ, a + b = s := by
  classical
  rw [D2, Finset.mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    induction p using Sym2.ind with
    | _ a b =>
      rw [Finset.mem_sym2_iff] at hp
      refine ⟨a, hp a (by simp), b, hp b (by simp), ?_⟩
      simp [pairSum]
  · rintro ⟨a, ha, b, hb, rfl⟩
    refine ⟨Sym2.mk a b, ?_, ?_⟩
    · rw [Finset.mem_sym2_iff]
      intro x hx
      rw [Sym2.mem_iff] at hx
      rcases hx with rfl | rfl <;> assumption
    · simp [pairSum]

lemma one_le_of_mem_D2 (Δ : Finset ℕ) (hpos : ∀ x ∈ Δ, 1 ≤ x)
    {s : ℕ} (hs : s ∈ D2 Δ) : 1 ≤ s := by
  rw [mem_D2_iff] at hs
  obtain ⟨a, ha, b, hb, rfl⟩ := hs
  have := hpos a ha
  have := hpos b hb
  omega

lemma sum_pairMult (Δ : Finset ℕ) :
    ∑ s ∈ D2 Δ, pairMult Δ s = Δ.sym2.card := by
  classical
  have h := Finset.card_eq_sum_card_image pairSum (Δ.sym2)
  simpa [D2, pairMult] using h.symm

lemma sym2_card (Δ : Finset ℕ) (K : ℕ) (hcard : Δ.card = K) :
    Δ.sym2.card = Nat.choose (K + 1) 2 := by
  rw [Finset.card_sym2, hcard]

/-! ## Lemma 1 (pair loss and low-pair multiset count) -/

lemma loss_eq (Δ : Finset ℕ) (K : ℕ) (hcard : Δ.card = K) {τ ρ : ℕ}
    (hpos : ∀ x ∈ Δ, 1 ≤ x) (hlt : ∀ x ∈ Δ, x < τ) :
    loss Δ K τ ρ = coll Δ K + inDlow Δ τ + badHigh Δ τ ρ := by
  classical
  have hD2_ltT : ∀ s ∈ D2 Δ, s < 2 * τ + ρ := by
    intro s hs
    rw [mem_D2_iff] at hs
    obtain ⟨a, ha, b, hb, rfl⟩ := hs
    have ha' := hlt a ha
    have hb' := hlt b hb
    omega
  have hpart1 : D2low Δ τ ∪ D2high Δ τ ρ = D2 Δ := by
    ext s
    simp only [Finset.mem_union, D2low, D2high, Finset.mem_filter]
    constructor
    · rintro (⟨hs, _⟩ | ⟨hs, _⟩) <;> exact hs
    · intro hs
      have hT := hD2_ltT s hs
      by_cases h : s < τ
      · exact Or.inl ⟨hs, h⟩
      · exact Or.inr ⟨hs, by omega, hT⟩
  have hdisj1 : Disjoint (D2low Δ τ) (D2high Δ τ ρ) := by
    rw [Finset.disjoint_left]
    intro s h1 h2
    simp only [D2low, D2high, Finset.mem_filter] at h1 h2
    omega
  have hcard1 : (D2low Δ τ).card + (D2high Δ τ ρ).card = (D2 Δ).card := by
    rw [← hpart1]
    exact (Finset.card_union_of_disjoint hdisj1).symm
  have hpos_union : ∀ x ∈ Δ ∪ D2low Δ τ, 1 ≤ x := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxΔ | hxL
    · exact hpos x hxΔ
    · exact one_le_of_mem_D2 Δ hpos (Finset.mem_filter.mp hxL).1
  let A0 : Finset ℕ := Δ ∪ D2low Δ τ
  let G : Finset ℕ := (D2high Δ τ ρ).filter
    (fun s => s ≠ τ + ρ ∧ (s < τ + ρ ∨ s - (τ + ρ) ∉ A0))
  let B : Finset ℕ := (D2high Δ τ ρ).filter
    (fun s => s = τ + ρ ∨ s - (τ + ρ) ∈ A0)
  have hpred : ∀ s : ℕ,
      (s ≠ τ + ρ ∧ (s < τ + ρ ∨ s - (τ + ρ) ∉ A0)) ↔
        ¬ (s = τ + ρ ∨ s - (τ + ρ) ∈ A0) := by
    intro s
    constructor
    · rintro ⟨hne, hdisj⟩ hb
      rcases hb with heq | hmem
      · exact hne heq
      · rcases hdisj with hlt | hnot
        · have h0 : s - (τ + ρ) = 0 := by omega
          rw [h0] at hmem
          have := hpos_union 0 hmem
          omega
        · exact hnot hmem
    · intro hnot
      refine ⟨?_, ?_⟩
      · intro heq
        exact hnot (Or.inl heq)
      · by_cases hlt : s < τ + ρ
        · exact Or.inl hlt
        · exact Or.inr (fun hmem => hnot (Or.inr hmem))
  have hGB_union : G ∪ B = D2high Δ τ ρ := by
    ext s
    simp only [Finset.mem_union, G, B, Finset.mem_filter]
    constructor
    · rintro (⟨hs, _⟩ | ⟨hs, _⟩) <;> exact hs
    · intro hs
      by_cases hp : s = τ + ρ ∨ s - (τ + ρ) ∈ A0
      · exact Or.inr ⟨hs, hp⟩
      · exact Or.inl ⟨hs, (hpred s).mpr hp⟩
  have hdisjGB : Disjoint G B := by
    rw [Finset.disjoint_left]
    intro s hsG hsB
    simp only [G, B, Finset.mem_filter] at hsG hsB
    exact (hpred s).mp hsG.2 hsB.2
  have hcardGB : (D2high Δ τ ρ).card = G.card + B.card := by
    rw [← hGB_union]
    exact Finset.card_union_of_disjoint hdisjGB
  have hU : G.card = Ucount Δ τ ρ := rfl
  have hBcard : B.card = badHigh Δ τ ρ := rfl
  have hD2low_card : (D2low Δ τ).card = alpha2 Δ τ + inDlow Δ τ := by
    have h := Finset.card_sdiff_add_card_inter (D2low Δ τ) Δ
    simp only [alpha2, inDlow]
    omega
  have hlePairs : (D2 Δ).card ≤ Nat.choose (K + 1) 2 := by
    have hposmult : ∀ s ∈ D2 Δ, 1 ≤ pairMult Δ s := by
      intro s hs
      rw [D2, Finset.mem_image] at hs
      obtain ⟨p, hp, rfl⟩ := hs
      rw [pairMult]
      exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
    calc
      (D2 Δ).card = ∑ s ∈ D2 Δ, (1 : ℕ) := by simp
      _ ≤ ∑ s ∈ D2 Δ, pairMult Δ s := Finset.sum_le_sum hposmult
      _ = Nat.choose (K + 1) 2 := by rw [sum_pairMult, sym2_card Δ K hcard]
  have hD2card : (D2 Δ).card = alpha2 Δ τ + inDlow Δ τ + Ucount Δ τ ρ + badHigh Δ τ ρ := by
    have h : (D2 Δ).card = (D2low Δ τ).card + (D2high Δ τ ρ).card := hcard1.symm
    rw [h, hD2low_card, hcardGB, hU, hBcard]
    omega
  simp only [loss, gcount, coll]
  omega

lemma lemma1 (Δ : Finset ℕ) (K : ℕ) (hcard : Δ.card = K) {τ ρ : ℕ}
    (hpos : ∀ x ∈ Δ, 1 ≤ x) (hlt : ∀ x ∈ Δ, x < τ) :
    alpha2 Δ τ ≤ LP Δ τ ∧ LP Δ τ ≤ alpha2 Δ τ + loss Δ K τ ρ := by
  classical
  have hPairs : Δ.sym2.card = Nat.choose (K + 1) 2 := sym2_card Δ K hcard
  have hfib : ∑ s ∈ D2 Δ, pairMult Δ s = Nat.choose (K + 1) 2 := by
    rw [sum_pairMult, hPairs]
  have hposmult : ∀ s ∈ D2 Δ, 1 ≤ pairMult Δ s := by
    intro s hs
    rw [D2, Finset.mem_image] at hs
    obtain ⟨p, hp, rfl⟩ := hs
    rw [pairMult]
    exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
  have hmaps : Set.MapsTo pairSum
      ↑(Δ.sym2.filter (fun p => pairSum p < τ)) ↑(D2low Δ τ) := by
    intro p hp
    rw [Finset.mem_coe, Finset.mem_filter] at hp
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨p, hp.1, rfl⟩, hp.2⟩
  have hLPsum : LP Δ τ = ∑ s ∈ D2low Δ τ, pairMult Δ s := by
    rw [LP]
    have h := Finset.card_eq_sum_card_fiberwise (f := pairSum) hmaps
    rw [h]
    apply Finset.sum_congr rfl
    intro s hs
    congr 1
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hp, _⟩, hpeq⟩
      exact ⟨hp, hpeq⟩
    · rintro ⟨hp, hpeq⟩
      have hslt : s < τ := (Finset.mem_filter.mp hs).2
      exact ⟨⟨hp, by rw [hpeq]; exact hslt⟩, hpeq⟩
  have hdecomp : ∀ s ∈ D2low Δ τ, pairMult Δ s = 1 + (pairMult Δ s - 1) := by
    intro s hs
    have hsD : s ∈ D2 Δ := (Finset.mem_filter.mp hs).1
    have h1 := hposmult s hsD
    omega
  have hLP_decomp : LP Δ τ = (D2low Δ τ).card +
      ∑ s ∈ D2low Δ τ, (pairMult Δ s - 1) := by
    rw [hLPsum, Finset.sum_congr rfl hdecomp, Finset.sum_add_distrib]
    simp
  have hdecomp_all : ∑ s ∈ D2 Δ, pairMult Δ s = (D2 Δ).card +
      ∑ s ∈ D2 Δ, (pairMult Δ s - 1) := by
    calc
      ∑ s ∈ D2 Δ, pairMult Δ s
          = ∑ s ∈ D2 Δ, (1 + (pairMult Δ s - 1)) := by
              apply Finset.sum_congr rfl
              intro s hs
              have h1 := hposmult s hs
              omega
      _ = ∑ s ∈ D2 Δ, (1 : ℕ) + ∑ s ∈ D2 Δ, (pairMult Δ s - 1) :=
              Finset.sum_add_distrib
      _ = (D2 Δ).card + ∑ s ∈ D2 Δ, (pairMult Δ s - 1) := by simp
  have hcoll_eq : coll Δ K = ∑ s ∈ D2 Δ, (pairMult Δ s - 1) := by
    simp only [coll]
    omega
  have hmono : ∑ s ∈ D2low Δ τ, (pairMult Δ s - 1) ≤
      ∑ s ∈ D2 Δ, (pairMult Δ s - 1) :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hD2low_card : (D2low Δ τ).card = alpha2 Δ τ + inDlow Δ τ := by
    have h := Finset.card_sdiff_add_card_inter (D2low Δ τ) Δ
    simp only [alpha2, inDlow]
    omega
  have hloss := loss_eq Δ K hcard hpos hlt (ρ := ρ)
  constructor
  · have hsub : D2low Δ τ \ Δ ⊆ D2low Δ τ := Finset.sdiff_subset
    have hcard_le : alpha2 Δ τ ≤ (D2low Δ τ).card := by
      simp only [alpha2]
      exact Finset.card_le_card hsub
    omega
  · omega

/-! ## Multiset sum bounds and triple counts -/

lemma multiset_card_mul_le_sum (a : ℕ) (m : Multiset ℕ)
    (h : ∀ x ∈ m, a ≤ x) : m.card * a ≤ m.sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
      have hx : a ≤ x := by
        have := h x (by simp)
        exact this
      have hs : ∀ y ∈ s, a ≤ y := by
        intro y hy
        exact h y (by simp [hy])
      have ih' := ih hs
      rw [Multiset.sum_cons, Multiset.card_cons, Nat.succ_mul]
      omega

lemma multiset_sum_le_card_mul (B : ℕ) (m : Multiset ℕ)
    (h : ∀ x ∈ m, x ≤ B) : m.sum ≤ m.card * B := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
      have hx : x ≤ B := h x (by simp)
      have hs : ∀ y ∈ s, y ≤ B := by
        intro y hy
        exact h y (by simp [hy])
      have ih' := ih hs
      rw [Multiset.sum_cons, Multiset.card_cons, Nat.succ_mul]
      omega

lemma card_sym3 (Δ : Finset ℕ) (K : ℕ) (hcard : Δ.card = K) :
    (Δ.sym 3).card = Nat.choose (K + 2) 3 := by
  rw [card_sym_finset, hcard]
  have h : K + 3 - 1 = K + 2 := by omega
  rw [h]

lemma triple_sum_lower (Δ : Finset ℕ) {a : ℕ} (ha : ∀ x ∈ Δ, a ≤ x)
    {z : Sym ℕ 3} (hz : z ∈ Δ.sym 3) : 3 * a ≤ tripleSum z := by
  have hzmem : ∀ x ∈ (z : Multiset ℕ), a ≤ x := by
    intro x hx
    exact ha x (Finset.mem_sym_iff.mp hz x hx)
  have hcard : (z : Multiset ℕ).card = 3 := z.2
  have h := multiset_card_mul_le_sum a (z : Multiset ℕ) hzmem
  rw [hcard] at h
  simpa [tripleSum, Nat.mul_comm] using h

lemma triple_sum_upper (Δ : Finset ℕ) {B : ℕ} (hB : ∀ x ∈ Δ, x ≤ B)
    {z : Sym ℕ 3} (hz : z ∈ Δ.sym 3) : tripleSum z ≤ 3 * B := by
  have hzmem : ∀ x ∈ (z : Multiset ℕ), x ≤ B := by
    intro x hx
    exact hB x (Finset.mem_sym_iff.mp hz x hx)
  have hcard : (z : Multiset ℕ).card = 3 := z.2
  have h := multiset_sum_le_card_mul B (z : Multiset ℕ) hzmem
  rw [hcard] at h
  simpa [tripleSum, Nat.mul_comm] using h

lemma two_mul_tau_lt_three_b0 (τ : ℕ) : 2 * τ < 3 * ((2 * τ) / 3 + 1) := by
  have h := Nat.div_add_mod (2 * τ) 3
  have hmod := Nat.mod_lt (2 * τ) (by norm_num : 0 < 3)
  omega

lemma b0_le_of_three_mul_lt_and_add_ge {τ a x : ℕ}
    (h3a : 3 * a < τ) (hax : τ ≤ a + x) : (2 * τ) / 3 + 1 ≤ x := by
  have hx : 2 * τ < 3 * x := by omega
  have hlt : (2 * τ) / 3 < x := by
    rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 3)]
    omega
  omega

/-! ## Lemma 2 (generalised sharpened-window D3 bound) -/

lemma lemma2 (Δ : Finset ℕ) (K : ℕ) (hcard : Δ.card = K) {τ ρ : ℕ}
    (hpos : ∀ x ∈ Δ, 1 ≤ x) (hlt : ∀ x ∈ Δ, x < τ)
    (hV : 1 ≤ Vcount Δ τ) :
    Waux Δ τ ρ + Nat.choose (K - (alpha2 Δ τ + loss Δ K τ ρ) + 2) 3 + Vcount Δ τ ≤
      Nat.choose (K + 2) 3 + min (Nat.choose (K - (alpha2 Δ τ + loss Δ K τ ρ) + 2) 3)
        ((2 * τ + ρ) - 3 * ((2 * τ) / 3 + 1)) := by
  classical
  have hne : Δ.Nonempty := by
    by_contra h
    have hempty : Δ = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    subst Δ
    simp [Vcount, D3low, D3] at hV
  let a := Δ.min' hne
  have ha_mem : a ∈ Δ := Finset.min'_mem Δ hne
  have ha_le : ∀ x ∈ Δ, a ≤ x := fun x hx => Finset.min'_le Δ x hx
  let A := alpha2 Δ τ + loss Δ K τ ρ
  let mup := K - A
  let b0 := (2 * τ) / 3 + 1
  let Ta := 2 * τ + ρ
  let D := Ta - 3 * b0
  let Cm := Nat.choose (mup + 2) 3
  let Utop := Δ.filter (fun x => b0 ≤ x)
  let t := Utop.card
  let Ct := Nat.choose (t + 2) 3
  -- Step 1: hV gives a low good triple, hence 3*a < tau.
  have hVpos : 0 < Vcount Δ τ := by omega
  have hneV : ((D3low Δ τ) \ (Δ ∪ D2low Δ τ)).Nonempty := by
    rw [← Finset.card_pos]
    exact hVpos
  obtain ⟨s0, hs0⟩ := hneV
  rw [Finset.mem_sdiff] at hs0
  have hs0D3low := hs0.1
  have hs0lt : s0 < τ := (Finset.mem_filter.mp hs0D3low).2
  have hs0D3 : s0 ∈ D3 Δ := (Finset.mem_filter.mp hs0D3low).1
  rw [D3, Finset.mem_image] at hs0D3
  obtain ⟨z0, hz0, hz0sum⟩ := hs0D3
  have h3a_le : 3 * a ≤ s0 := by
    rw [← hz0sum]
    exact triple_sum_lower Δ ha_le hz0
  have h3a : 3 * a < τ := lt_of_le_of_lt h3a_le hs0lt
  -- Step 2: r <= A.
  let S1 := Δ.filter (fun x => a + x < τ)
  have hS1_le_A : S1.card ≤ A := by
    let Svals := S1.image (fun x => a + x)
    have hinj : Function.Injective (fun x : ℕ => a + x) := by
      intro x y h
      exact Nat.add_left_cancel h
    have hcardSvals : Svals.card = S1.card :=
      Finset.card_image_of_injective S1 hinj
    have hSvals_sub : Svals ⊆ D2low Δ τ := by
      intro s hs
      rw [Finset.mem_image] at hs
      obtain ⟨x, hx, rfl⟩ := hs
      rw [Finset.mem_filter] at hx
      exact Finset.mem_filter.mpr
        ⟨(mem_D2_iff Δ).mpr ⟨a, ha_mem, x, hx.1, rfl⟩, hx.2⟩
    have hd1 : (Svals \ Δ).card ≤ alpha2 Δ τ := by
      apply Finset.card_le_card
      intro s hs
      rw [Finset.mem_sdiff] at hs ⊢
      exact ⟨hSvals_sub hs.1, hs.2⟩
    have hd2 : (Svals ∩ Δ).card ≤ inDlow Δ τ := by
      apply Finset.card_le_card
      intro s hs
      rw [Finset.mem_inter] at hs ⊢
      exact ⟨hSvals_sub hs.1, hs.2⟩
    have hpart : (Svals \ Δ).card + (Svals ∩ Δ).card = Svals.card :=
      Finset.card_sdiff_add_card_inter Svals Δ
    have hloss := loss_eq Δ K hcard hpos hlt (ρ := ρ)
    have hinD_le_loss : inDlow Δ τ ≤ loss Δ K τ ρ := by
      simp only [coll] at hloss
      omega
    simp only [A]
    omega
  -- Step 3: Utop has at least mup elements.
  have hmup_le_t : mup ≤ t := by
    let Hf := Δ.filter (fun x => ¬ (a + x < τ))
    have hHf_eq : Hf = Δ \ S1 := by
      ext x
      simp only [Hf, S1, Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro ⟨hxΔ, hnot⟩
        exact ⟨hxΔ, fun hmem => hnot hmem.2⟩
      · rintro ⟨hxΔ, hnotS1⟩
        exact ⟨hxΔ, fun hlt => hnotS1 ⟨hxΔ, hlt⟩⟩
    have hS1_sub : S1 ⊆ Δ := Finset.filter_subset _ _
    have hHf_card : Hf.card = K - S1.card := by
      rw [hHf_eq, Finset.card_sdiff]
      have hinter : S1 ∩ Δ = S1 := Finset.inter_eq_left.mpr hS1_sub
      rw [hinter, hcard]
    have hHf_sub : Hf ⊆ Utop := by
      intro x hx
      rw [Finset.mem_filter] at hx
      have hge : τ ≤ a + x := by omega
      exact Finset.mem_filter.mpr
        ⟨hx.1, b0_le_of_three_mul_lt_and_add_ge h3a hge⟩
    have h1 : mup ≤ Hf.card := by
      have hS1_le_A' := hS1_le_A
      simp only [mup, A] at hS1_le_A' ⊢
      omega
    have h2 : Hf.card ≤ t := Finset.card_le_card hHf_sub
    omega
  -- Step 4: main counting inequality at `t = |Utop|`.
  let Tri := Δ.sym 3
  have hTricard : Tri.card = Nat.choose (K + 2) 3 := card_sym3 Δ K hcard
  let LowAll := Tri.filter (fun z => tripleSum z < τ)
  let LowVals := (D3low Δ τ) \ (Δ ∪ D2low Δ τ)
  have hV_le_LowAll : LowVals.card ≤ LowAll.card := by
    let Pre := Tri.filter (fun z => tripleSum z ∈ LowVals)
    have himg : Pre.image tripleSum = LowVals := by
      ext s
      constructor
      · intro hs
        rw [Finset.mem_image] at hs
        obtain ⟨z, hz, rfl⟩ := hs
        exact (Finset.mem_filter.mp hz).2
      · intro hs
        have hsD3low : s ∈ D3low Δ τ := (Finset.mem_sdiff.mp hs).1
        have hsD3 : s ∈ D3 Δ := (Finset.mem_filter.mp hsD3low).1
        rw [D3, Finset.mem_image] at hsD3
        obtain ⟨z, hz, rfl⟩ := hsD3
        exact Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, hs⟩, rfl⟩
    have hpre_sub : Pre ⊆ LowAll := by
      intro z hz
      rw [Finset.mem_filter] at hz ⊢
      refine ⟨hz.1, ?_⟩
      have hmem := hz.2
      have hsub : LowVals ⊆ D3low Δ τ := Finset.sdiff_subset
      exact (Finset.mem_filter.mp (hsub hmem)).2
    calc
      LowVals.card = (Pre.image tripleSum).card := by rw [himg]
      _ ≤ Pre.card := Finset.card_image_le
      _ ≤ LowAll.card := Finset.card_le_card hpre_sub
  let Tritop := Utop.sym 3
  have hTritop_sub : Tritop ⊆ Tri := by
    intro z hz
    rw [Finset.mem_sym_iff] at hz ⊢
    intro x hx
    exact (Finset.mem_filter.mp (hz x hx)).1
  have hTritop_card : Tritop.card = Ct := by
    rw [card_sym_finset]
    have harg : Utop.card + 3 - 1 = Utop.card + 2 := by omega
    rw [harg]
  have hdisj_top_low : Disjoint Tritop LowAll := by
    rw [Finset.disjoint_left]
    intro z hzTop hzLow
    have hsumLow : tripleSum z < τ := (Finset.mem_filter.mp hzLow).2
    have hsumTop : 3 * b0 ≤ tripleSum z :=
      triple_sum_lower Utop (fun x hx => (Finset.mem_filter.mp hx).2) hzTop
    have hgt : τ < 3 * b0 := by
      have h := two_mul_tau_lt_three_b0 τ
      omega
    omega
  let GoodW := (D3 Δ).filter
    (fun s => τ ≤ s ∧ s < 2 * τ + ρ ∧ s ∉ D2 Δ ∧ s ≠ τ + ρ ∧
      (τ + ρ < s → s - (τ + ρ) ∉ Δ ∪ D2 Δ ∪ D3low Δ τ))
  have hWaux_eq : Waux Δ τ ρ = GoodW.card := rfl
  let ImgTop := Tritop.image tripleSum
  let GoodWTop := GoodW ∩ ImgTop
  let GoodWRest := GoodW \ ImgTop
  have hsplit : Waux Δ τ ρ = GoodWTop.card + GoodWRest.card := by
    rw [hWaux_eq]
    have h := Finset.card_sdiff_add_card_inter GoodW ImgTop
    simp only [GoodWTop, GoodWRest]
    omega
  have hTop_le_min : GoodWTop.card ≤ min Ct D := by
    apply le_min
    · calc
        GoodWTop.card ≤ ImgTop.card := Finset.card_le_card Finset.inter_subset_right
        _ ≤ Tritop.card := Finset.card_image_le
        _ = Ct := hTritop_card
    · have hsubIco : GoodWTop ⊆ Finset.Ico (3 * b0) Ta := by
        intro s hs
        rw [Finset.mem_inter] at hs
        obtain ⟨hsG, hsI⟩ := hs
        have hsG' := Finset.mem_filter.mp hsG
        have hhigh : s < Ta := hsG'.2.2.1
        rw [Finset.mem_image] at hsI
        obtain ⟨z, hz, rfl⟩ := hsI
        have hge : 3 * b0 ≤ tripleSum z :=
          triple_sum_lower Utop (fun x hx => (Finset.mem_filter.mp hx).2) hz
        exact Finset.mem_Ico.mpr ⟨hge, hhigh⟩
      calc
        GoodWTop.card ≤ (Finset.Ico (3 * b0) Ta).card := Finset.card_le_card hsubIco
        _ = Ta - 3 * b0 := Nat.card_Ico _ _
        _ = D := rfl
  have hVeq : Vcount Δ τ = LowVals.card := rfl
  have hCV_le : Ct + Vcount Δ τ ≤ Nat.choose (K + 2) 3 := by
    have hunion_sub : Tritop ∪ LowAll ⊆ Tri :=
      Finset.union_subset hTritop_sub (Finset.filter_subset _ _)
    have hle := Finset.card_le_card hunion_sub
    rw [hTricard, Finset.card_union_of_disjoint hdisj_top_low, hTritop_card] at hle
    rw [hVeq]
    omega
  have hRest_le : GoodWRest.card ≤ Nat.choose (K + 2) 3 - Ct - Vcount Δ τ := by
    let Pre := Tri.filter (fun z => tripleSum z ∈ GoodWRest)
    have himg : Pre.image tripleSum = GoodWRest := by
      ext s
      constructor
      · intro hs
        rw [Finset.mem_image] at hs
        obtain ⟨z, hz, rfl⟩ := hs
        exact (Finset.mem_filter.mp hz).2
      · intro hs
        have hsGood : s ∈ GoodW := (Finset.mem_sdiff.mp hs).1
        have hsD3 : s ∈ D3 Δ := (Finset.mem_filter.mp hsGood).1
        rw [D3, Finset.mem_image] at hsD3
        obtain ⟨z, hz, rfl⟩ := hsD3
        exact Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, hs⟩, rfl⟩
    have hpre_sub : Pre ⊆ Tri \ (Tritop ∪ LowAll) := by
      intro z hz
      rw [Finset.mem_filter] at hz
      have hzTri := hz.1
      have hsGood := hz.2
      have hsInGood : tripleSum z ∈ GoodW := (Finset.mem_sdiff.mp hsGood).1
      have hsNotImg : tripleSum z ∉ ImgTop := (Finset.mem_sdiff.mp hsGood).2
      have hnotTop : z ∉ Tritop := by
        intro hzT
        exact hsNotImg (Finset.mem_image.mpr ⟨z, hzT, rfl⟩)
      have hnotLow : z ∉ LowAll := by
        intro hzL
        have hlt := (Finset.mem_filter.mp hzL).2
        have hge : τ ≤ tripleSum z := (Finset.mem_filter.mp hsInGood).2.1
        omega
      rw [Finset.mem_sdiff]
      refine ⟨hzTri, ?_⟩
      intro hzU
      rcases Finset.mem_union.mp hzU with h | h
      · exact hnotTop h
      · exact hnotLow h
    have hcard_le : GoodWRest.card ≤ (Tri \ (Tritop ∪ LowAll)).card := by
      calc
        GoodWRest.card = (Pre.image tripleSum).card := by rw [himg]
        _ ≤ Pre.card := Finset.card_image_le
        _ ≤ (Tri \ (Tritop ∪ LowAll)).card := Finset.card_le_card hpre_sub
    have hunion_sub : Tritop ∪ LowAll ⊆ Tri :=
      Finset.union_subset hTritop_sub (Finset.filter_subset _ _)
    have hcard_diff : (Tri \ (Tritop ∪ LowAll)).card =
      Nat.choose (K + 2) 3 - (Ct + LowAll.card) := by
      rw [Finset.card_sdiff, hTricard]
      have hinter : (Tritop ∪ LowAll) ∩ Tri = Tritop ∪ LowAll :=
        Finset.inter_eq_left.mpr hunion_sub
      rw [hinter, Finset.card_union_of_disjoint hdisj_top_low, hTritop_card]
    rw [hVeq]
    omega
  have hmain_t : Waux Δ τ ρ + Ct + Vcount Δ τ ≤ Nat.choose (K + 2) 3 + min Ct D := by
    rw [hsplit]
    have h1 := hTop_le_min
    have h2 := hRest_le
    have h3 := hCV_le
    omega
  -- Step 5: monotonicity in the number of available top elements.
  have hCm_le_Ct : Cm ≤ Ct := by
    apply Nat.choose_le_choose
    simp only [mup, t]
    omega
  have hfinal : Waux Δ τ ρ + Cm + Vcount Δ τ ≤ Nat.choose (K + 2) 3 + min Cm D := by
    by_cases hle : Cm ≤ D
    · have hminCm : min Cm D = Cm := min_eq_left hle
      have hminCt_le : min Ct D ≤ Ct := min_le_left _ _
      rw [hminCm]
      omega
    · have hgt : D < Cm := lt_of_not_ge hle
      have hminCm : min Cm D = D := min_eq_right (le_of_lt hgt)
      have hminCt : min Ct D = D := by
        apply min_eq_right
        omega
      have ht := hmain_t
      rw [hminCt] at ht
      rw [hminCm]
      omega
  simpa only [Cm, D, mup, A, b0, Ta, Ct, t] using hfinal

/-! ## Lemma 3 (triple-range bound and `e₁` lower bounds) -/

lemma half_le_of_two_mul_ge {τ a : ℕ} (h : τ ≤ 2 * a) : (τ + 1) / 2 ≤ a := by
  omega

lemma lemma3_e1_bounds (Δ : Finset ℕ) (hne : Δ.Nonempty) (K : ℕ) (hcard : Δ.card = K)
    {τ ρ : ℕ} (hpos : ∀ x ∈ Δ, 1 ≤ x) (hlt : ∀ x ∈ Δ, x < τ)
    (hcond : τ - 1 ∉ Δ) :
    let A := alpha2 Δ τ + loss Δ K τ ρ
    let a := Δ.min' hne
    (A = 0 → (τ + 1) / 2 ≤ a) ∧ max 1 (K + 1 - A) ≤ a := by
  classical
  let A := alpha2 Δ τ + loss Δ K τ ρ
  let a := Δ.min' hne
  have ha_mem : a ∈ Δ := Finset.min'_mem Δ hne
  have ha_le : ∀ x ∈ Δ, a ≤ x := fun x hx => Finset.min'_le Δ x hx
  have ha_pos : 1 ≤ a := hpos a ha_mem
  have ha_lt : a < τ := hlt a ha_mem
  have hτ_ge2 : 2 ≤ τ := by omega
  have hle_tau2 : ∀ x ∈ Δ, x ≤ τ - 2 := by
    intro x hx
    have hxlt := hlt x hx
    have hxne : x ≠ τ - 1 := fun h => hcond (h ▸ hx)
    omega
  have hLP_le_A : LP Δ τ ≤ A := (lemma1 Δ K hcard hpos hlt (τ := τ) (ρ := ρ)).2
  -- Facts in the LP = 0 case.
  have hzero : LP Δ τ = 0 → (τ ≤ 2 * a) ∧ K + 1 ≤ a := by
    intro hLP
    have h2a_ge : τ ≤ 2 * a := by
      by_contra hnot
      have h2a_lt : 2 * a < τ := by omega
      let p0 : Sym2 ℕ := Sym2.mk a a
      have hp0_mem : p0 ∈ Δ.sym2 := by
        rw [Finset.mk_mem_sym2_iff]
        exact ⟨ha_mem, ha_mem⟩
      have hp0_sum : pairSum p0 = 2 * a := by
        simp [p0, pairSum]
        omega
      have hp0_filt : p0 ∈ Δ.sym2.filter (fun p => pairSum p < τ) :=
        Finset.mem_filter.mpr ⟨hp0_mem, by rw [hp0_sum]; exact h2a_lt⟩
      have : 0 < LP Δ τ := by
        rw [LP]
        exact Finset.card_pos.mpr ⟨p0, hp0_filt⟩
      omega
    have hsubIcc : Δ ⊆ Finset.Icc a (τ - 2) := by
      intro x hx
      exact Finset.mem_Icc.mpr ⟨ha_le x hx, hle_tau2 x hx⟩
    have hle_card : K ≤ (Finset.Icc a (τ - 2)).card := by
      rw [← hcard]
      exact Finset.card_le_card hsubIcc
    rw [Nat.card_Icc] at hle_card
    have hKa : K + 1 ≤ a := by omega
    exact ⟨h2a_ge, hKa⟩
  -- Facts in the LP >= 1 case.
  have hposcase : 1 ≤ LP Δ τ → 2 * a < τ ∧ K + 1 - A ≤ a := by
    intro hLP
    have hLPpos : 0 < LP Δ τ := by omega
    have hne_filt : (Δ.sym2.filter (fun p => pairSum p < τ)).Nonempty := by
      rw [← Finset.card_pos]
      exact hLPpos
    obtain ⟨p, hp⟩ := hne_filt
    rw [Finset.mem_filter] at hp
    have h2a_lt : 2 * a < τ := by
      induction p using Sym2.ind with
      | _ x y =>
        rw [Finset.mem_sym2_iff] at hp
        have hxΔ : x ∈ Δ := hp.1 x (by simp)
        have hyΔ : y ∈ Δ := hp.1 y (by simp)
        have hx : a ≤ x := ha_le x hxΔ
        have hy : a ≤ y := ha_le y hyΔ
        have hsum : pairSum (Sym2.mk x y) = x + y := by simp [pairSum]
        rw [hsum] at hp
        omega
    let E := Δ.erase a
    have hEcard : E.card = K - 1 := by
      rw [Finset.card_erase_of_mem ha_mem, hcard]
    let Low := E.filter (fun x => a + x < τ)
    let High := E.filter (fun x => ¬ (a + x < τ))
    have hHigh_eq : High = E \ Low := by
      ext x
      simp only [High, Low, Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro ⟨hxE, hnot⟩; exact ⟨hxE, fun hmem => hnot hmem.2⟩
      · rintro ⟨hxE, hnot⟩; exact ⟨hxE, fun hlt => hnot ⟨hxE, hlt⟩⟩
    have hLow_sub : Low ⊆ E := Finset.filter_subset _ _
    have hHigh_card : High.card = (K - 1) - Low.card := by
      rw [hHigh_eq, Finset.card_sdiff]
      have hinter : Low ∩ E = Low := Finset.inter_eq_left.mpr hLow_sub
      rw [hinter, hEcard]
    have hHigh_le : High.card ≤ a - 1 := by
      have hHigh_sub : High ⊆ Finset.Icc (τ - a) (τ - 2) := by
        intro x hx
        rw [Finset.mem_filter] at hx
        have hxE : x ∈ E := hx.1
        have hxΔ : x ∈ Δ := Finset.mem_of_mem_erase hxE
        have hxle : x ≤ τ - 2 := hle_tau2 x hxΔ
        have hge : τ - a ≤ x := by omega
        exact Finset.mem_Icc.mpr ⟨hge, hxle⟩
      have hle := Finset.card_le_card hHigh_sub
      rw [Nat.card_Icc] at hle
      omega
    have hLow_ge : K - a ≤ Low.card := by omega
    -- pair multisets from a and Low, plus the diagonal pair.
    let LowPairs : Finset (Sym2 ℕ) :=
      insert (Sym2.mk a a) (Low.image (fun x => Sym2.mk a x))
    have hinj : Function.Injective (fun x : ℕ => Sym2.mk a x) := by
      intro x y h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨_, hxy⟩ | ⟨hay, hxa⟩
      · exact hxy
      · rw [hxa, hay]
    have himg_card : (Low.image (fun x => Sym2.mk a x)).card = Low.card :=
      Finset.card_image_of_injective Low hinj
    have hdiag_not : Sym2.mk a a ∉ Low.image (fun x => Sym2.mk a x) := by
      intro hmem
      rw [Finset.mem_image] at hmem
      obtain ⟨x, hx, hxa⟩ := hmem
      have hxE : x ∈ E := (Finset.mem_filter.mp hx).1
      have hxne : x ≠ a := Finset.ne_of_mem_erase hxE
      have : x = a := hinj hxa
      exact hxne this
    have hLowPairs_card : LowPairs.card = 1 + Low.card := by
      dsimp only [LowPairs]
      rw [Finset.card_insert_of_notMem hdiag_not, himg_card]
      omega
    have hLowPairs_sub : LowPairs ⊆ Δ.sym2.filter (fun p => pairSum p < τ) := by
      intro p hp
      dsimp only [LowPairs] at hp
      rw [Finset.mem_insert] at hp
      rcases hp with rfl | hp
      · rw [Finset.mem_filter]
        refine ⟨?_, ?_⟩
        · rw [Finset.mk_mem_sym2_iff]
          exact ⟨ha_mem, ha_mem⟩
        · simp [pairSum]; omega
      · rw [Finset.mem_image] at hp
        obtain ⟨x, hx, rfl⟩ := hp
        rw [Finset.mem_filter] at hx
        have hxE : x ∈ E := hx.1
        have hxΔ : x ∈ Δ := Finset.mem_of_mem_erase hxE
        rw [Finset.mem_filter]
        refine ⟨?_, ?_⟩
        · rw [Finset.mk_mem_sym2_iff]
          exact ⟨ha_mem, hxΔ⟩
        · simp [pairSum]; omega
    have hLP_ge : LowPairs.card ≤ LP Δ τ := by
      rw [LP]
      exact Finset.card_le_card hLowPairs_sub
    have hLP_ge' : K + 1 - a ≤ LP Δ τ := by omega
    have hKA : K + 1 - A ≤ a := by omega
    exact ⟨h2a_lt, hKA⟩
  constructor
  · intro hA0
    have hLP0 : LP Δ τ = 0 := by have := hLP_le_A; omega
    have hfacts := hzero hLP0
    exact half_le_of_two_mul_ge hfacts.1
  · by_cases hLP0 : LP Δ τ = 0
    · have hfacts := hzero hLP0
      have h1 : K + 1 - A ≤ a := by omega
      have h2 : 1 ≤ a := ha_pos
      omega
    · have hLPge : 1 ≤ LP Δ τ := by omega
      have h1 := (hposcase hLPge).2
      have h2 : 1 ≤ a := ha_pos
      have h3 : max 1 (K + 1 - A) ≤ a := by omega
      simpa [A, a] using h3

lemma lemma3_range (Δ : Finset ℕ) (hne : Δ.Nonempty) (K : ℕ) (_hcard : Δ.card = K)
    {τ ρ : ℕ} (hpos : ∀ x ∈ Δ, 1 ≤ x) (hlt : ∀ x ∈ Δ, x < τ)
    (hcond : τ - 1 ∉ Δ) :
    Waux Δ τ ρ ≤
      (min (2 * τ + ρ - 1) (3 * τ - 6) + 1) - max τ (3 * Δ.min' hne) := by
  classical
  let a := Δ.min' hne
  have ha_mem : a ∈ Δ := Finset.min'_mem Δ hne
  have ha_le : ∀ x ∈ Δ, a ≤ x := fun x hx => Finset.min'_le Δ x hx
  have ha_pos : 1 ≤ a := hpos a ha_mem
  have ha_lt : a < τ := hlt a ha_mem
  have hτ_ge2 : 2 ≤ τ := by omega
  have hle_tau2 : ∀ x ∈ Δ, x ≤ τ - 2 := by
    intro x hx
    have hxlt := hlt x hx
    have hxne : x ≠ τ - 1 := fun h => hcond (h ▸ hx)
    omega
  let GoodW := (D3 Δ).filter
    (fun s => τ ≤ s ∧ s < 2 * τ + ρ ∧ s ∉ D2 Δ ∧ s ≠ τ + ρ ∧
      (τ + ρ < s → s - (τ + ρ) ∉ Δ ∪ D2 Δ ∪ D3low Δ τ))
  have hW : Waux Δ τ ρ = GoodW.card := rfl
  have hsub : GoodW ⊆ Finset.Icc (max τ (3 * a)) (min (2 * τ + ρ - 1) (3 * τ - 6)) := by
    intro s hs
    simp only [GoodW, Finset.mem_filter] at hs
    have hsD3 : s ∈ D3 Δ := hs.1
    have hge_tau : τ ≤ s := hs.2.1
    have hlt_T : s < 2 * τ + ρ := hs.2.2.1
    rw [D3, Finset.mem_image] at hsD3
    obtain ⟨z, hz, rfl⟩ := hsD3
    have hlo : 3 * a ≤ tripleSum z := triple_sum_lower Δ ha_le hz
    have hhi : tripleSum z ≤ 3 * (τ - 2) :=
      triple_sum_upper Δ hle_tau2 hz
    have hhi' : tripleSum z ≤ 3 * τ - 6 := by omega
    have hsle : tripleSum z ≤ 2 * τ + ρ - 1 := by omega
    exact Finset.mem_Icc.mpr
      ⟨max_le hge_tau hlo, le_min hsle hhi'⟩
  calc
    Waux Δ τ ρ = GoodW.card := hW
    _ ≤ (Finset.Icc (max τ (3 * a)) (min (2 * τ + ρ - 1) (3 * τ - 6))).card :=
        Finset.card_le_card hsub
    _ = (min (2 * τ + ρ - 1) (3 * τ - 6) + 1) - max τ (3 * a) := by
        rw [Nat.card_Icc]

lemma lemma3 (Δ : Finset ℕ) (hne : Δ.Nonempty) (K : ℕ) (hcard : Δ.card = K)
    {τ ρ : ℕ} (hpos : ∀ x ∈ Δ, 1 ≤ x) (hlt : ∀ x ∈ Δ, x < τ)
    (hcond : τ - 1 ∉ Δ) :
    let A := alpha2 Δ τ + loss Δ K τ ρ
    let e1min := if A = 0 then (τ + 1) / 2 else max 1 (K + 1 - A)
    Waux Δ τ ρ ≤
      (min (2 * τ + ρ - 1) (3 * τ - 6) + 1) - max τ (3 * e1min) := by
  classical
  let A := alpha2 Δ τ + loss Δ K τ ρ
  let e1min := if A = 0 then (τ + 1) / 2 else max 1 (K + 1 - A)
  have hb := lemma3_e1_bounds Δ hne K hcard (τ := τ) (ρ := ρ) hpos hlt hcond
  have hr := lemma3_range Δ hne K hcard (τ := τ) (ρ := ρ) hpos hlt hcond
  have he1 : e1min ≤ Δ.min' hne := by
    by_cases hA0 : A = 0
    · have h := hb.1 hA0
      have heq : e1min = (τ + 1) / 2 := by simp [e1min, hA0]
      rw [heq]
      exact h
    · have h := hb.2
      have heq : e1min = max 1 (K + 1 - A) := by simp [e1min, hA0]
      rw [heq]
      exact h
  have hmaxmono : max τ (3 * e1min) ≤ max τ (3 * Δ.min' hne) := by
    apply max_le_max_left
    omega
  have hsub_le : (min (2 * τ + ρ - 1) (3 * τ - 6) + 1) - max τ (3 * Δ.min' hne) ≤
      (min (2 * τ + ρ - 1) (3 * τ - 6) + 1) - max τ (3 * e1min) := by
    omega
  exact le_trans hr hsub_le

/-! ## Full conductor-condition variants (D6 uses `τ-1 ∉ D₁ ∪ D₂ ∪ D₃`) -/

lemma lemma3_e1_bounds_full (Δ : Finset ℕ) (hne : Δ.Nonempty) (K : ℕ) (hcard : Δ.card = K)
    {τ ρ : ℕ} (hpos : ∀ x ∈ Δ, 1 ≤ x) (hlt : ∀ x ∈ Δ, x < τ)
    (hcond : τ - 1 ∉ Δ ∪ D2 Δ ∪ D3 Δ) :
    let A := alpha2 Δ τ + loss Δ K τ ρ
    let a := Δ.min' hne
    (A = 0 → (τ + 1) / 2 ≤ a) ∧ max 1 (K + 1 - A) ≤ a := by
  have hΔ : τ - 1 ∉ Δ := by
    intro h
    exact hcond (by simp [h])
  exact lemma3_e1_bounds Δ hne K hcard hpos hlt hΔ

lemma lemma3_range_full (Δ : Finset ℕ) (hne : Δ.Nonempty) (K : ℕ) (hcard : Δ.card = K)
    {τ ρ : ℕ} (hpos : ∀ x ∈ Δ, 1 ≤ x) (hlt : ∀ x ∈ Δ, x < τ)
    (hcond : τ - 1 ∉ Δ ∪ D2 Δ ∪ D3 Δ) :
    Waux Δ τ ρ ≤
      (min (2 * τ + ρ - 1) (3 * τ - 6) + 1) - max τ (3 * Δ.min' hne) := by
  have hΔ : τ - 1 ∉ Δ := by
    intro h
    exact hcond (by simp [h])
  exact lemma3_range Δ hne K hcard hpos hlt hΔ

lemma lemma3_full (Δ : Finset ℕ) (hne : Δ.Nonempty) (K : ℕ) (hcard : Δ.card = K)
    {τ ρ : ℕ} (hpos : ∀ x ∈ Δ, 1 ≤ x) (hlt : ∀ x ∈ Δ, x < τ)
    (hcond : τ - 1 ∉ Δ ∪ D2 Δ ∪ D3 Δ) :
    let A := alpha2 Δ τ + loss Δ K τ ρ
    let e1min := if A = 0 then (τ + 1) / 2 else max 1 (K + 1 - A)
    Waux Δ τ ρ ≤
      (min (2 * τ + ρ - 1) (3 * τ - 6) + 1) - max τ (3 * e1min) := by
  have hΔ : τ - 1 ∉ Δ := by
    intro h
    exact hcond (by simp [h])
  exact lemma3 Δ hne K hcard hpos hlt hΔ

#print axioms Paper15.GeneralK.lemma1
#print axioms Paper15.GeneralK.lemma2
#print axioms Paper15.GeneralK.lemma3_e1_bounds
#print axioms Paper15.GeneralK.lemma3_range
#print axioms Paper15.GeneralK.lemma3
#print axioms Paper15.GeneralK.lemma3_full

end Paper15.GeneralK
