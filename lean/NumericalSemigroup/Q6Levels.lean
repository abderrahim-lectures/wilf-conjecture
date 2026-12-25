import NumericalSemigroup.Q6Identity

/-!
# Depth-six generator levels, sum bounds, and multiset-type capacities

For `S` with `q = 6` and `p_5 = 0`, every element of `B = Pleft \ {m}`
lies in a unique level `1,2,3,4`.  This file proves:
* the level bounds on sums of a fixed multiset type;
* the cardinality bound `|{m ∈ B.sym r : level type τ}| ≤ c_τ`.
-/

namespace NumericalSemigroup
namespace Q6

open scoped BigOperators
open Section5

noncomputable section

/-- The level number `(b + rho) / m` of an integer `b`. -/
def lvlOf (S : NS) (b : ℕ) : ℕ := (b + S.rho) / S.mult

lemma lvlOf_inLevel {S : NS} {x : ℕ} (hx : x ∈ S.apery) :
    S.inLevel (lvlOf S x) x := by
  unfold lvlOf
  set j := (x + S.rho) / S.mult
  have hm := S.mult_pos
  have hdiv := Nat.div_add_mod (x + S.rho) S.mult
  have hmod := Nat.mod_lt (x + S.rho) hm
  have hdiv' : j * S.mult + (x + S.rho) % S.mult = x + S.rho := by
    simpa [j, Nat.mul_comm] using hdiv
  unfold NS.inLevel
  have hstep : (j + 1) * S.mult = j * S.mult + S.mult := by ring
  constructor
  · apply Nat.sub_le_iff_le_add.mpr
    omega
  · apply Nat.lt_sub_iff_add_lt.mpr
    omega

lemma lvlOf_eq_of_inLevel {S : NS} {j x : ℕ} (h : S.inLevel j x) :
    lvlOf S x = j := by
  unfold lvlOf
  have hm := S.mult_pos
  have hlow : j * S.mult ≤ x + S.rho := by
    unfold NS.inLevel at h; omega
  have hup : x + S.rho < (j + 1) * S.mult := by
    unfold NS.inLevel at h; omega
  exact Nat.div_eq_of_lt_le hlow hup

lemma Bset_mem_apery {S : NS} {b : ℕ} (hb : b ∈ Bset S) : b ∈ S.apery := by
  have herase := Finset.mem_erase.mp hb
  have hbne : b ≠ S.mult := herase.1
  have hbP : b ∈ S.Pleft := herase.2
  have hb' := (S.mem_Pleft).1 hbP
  have hprim := (S.mem_primitives).1 hb'.1
  have hS := hprim.1
  have hpos := hprim.2.1
  have hge : S.mult ≤ b := S.mult_le hS hpos
  refine (S.mem_apery).2 ⟨hS, ?_⟩
  by_cases hlt : b < S.mult
  · exact Or.inl hlt
  · right
    intro hsub
    have hbgt : S.mult < b := by omega
    have hpossub : 0 < b - S.mult := by omega
    exact hprim.2.2 S.mult (b - S.mult) S.mult_mem hsub S.mult_pos hpossub
      (by omega : b = S.mult + (b - S.mult))

/-- Every element of `B` has level in `1..4`. -/
lemma Bset_lvl_mem_Icc14 {S : NS} (hq : S.q = 6) (hp5 : S.p 5 = 0)
    {b : ℕ} (hb : b ∈ Bset S) : lvlOf S b ∈ Finset.Icc 1 4 := by
  have hap := Bset_mem_apery hb
  have hin := lvlOf_inLevel hap
  have hbP : b ∈ S.Pleft := Bset_subset_Pleft S hb
  rw [Pleft_eq_biUnion_Plevel hq] at hbP
  rcases Finset.mem_biUnion.mp hbP with ⟨j, hj, hbPj⟩
  have hjle : j ≤ 5 := (Finset.mem_Icc.mp hj).2
  have hjge : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hlevj : S.inLevel j b := ((S.mem_Plevel).1 hbPj).2.1
  have hlj : lvlOf S b = j := lvlOf_eq_of_inLevel hlevj
  have hjne5 : j ≠ 5 := by
    intro hj5
    subst hj5
    have hcard : S.p 5 = (S.Plevel 5).card := rfl
    have hpos : 0 < (S.Plevel 5).card := Finset.card_pos.mpr ⟨b, hbPj⟩
    omega
  refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
  · omega
  · omega

/-- The level-`u` part of `B`. -/
def Bpart (S : NS) (u : ℕ) : Finset ℕ :=
  (Bset S).filter (fun b => lvlOf S b = u)

lemma mem_Bpart {S : NS} {u b : ℕ} :
    b ∈ Bpart S u ↔ b ∈ Bset S ∧ lvlOf S b = u := by
  unfold Bpart
  exact Finset.mem_filter

/-- Level-1 part of `B` is `X_1`. -/
lemma Bpart_one_eq_Xlevel {S : NS} (hq : S.q = 6) :
    Bpart S 1 = S.Xlevel 1 := by
  ext b
  rw [mem_Bpart]
  constructor
  · rintro ⟨hbB, hb1⟩
    have hbP := Bset_subset_Pleft S hbB
    have hbne : b ≠ S.mult := by
      intro h; subst h
      have hmem := (Finset.mem_erase.mp hbB).1
      exact hmem rfl
    have hprim := ((S.mem_Pleft).1 hbP).1
    have hbS : b ∈ S := ((S.mem_primitives).1 hprim).1
    have hlev : S.inLevel 1 b := by
      have := lvlOf_inLevel (Bset_mem_apery hbB)
      rwa [hb1] at this
    have hP1 : b ∈ S.Plevel 1 := (S.mem_Plevel).2 ⟨hbS, hlev, hprim⟩
    have hp1 := Depth5Gen.Plevel_one_eq (S := S) (by omega : 2 ≤ S.q)
    rw [hp1] at hP1
    rcases Finset.mem_insert.mp hP1 with h | h
    · exact absurd h hbne
    · exact h
  · intro hbX
    have hq2 : 2 ≤ S.q := by omega
    have hbP : b ∈ S.Pleft := Depth5Gen.Xlevel_one_subset_Pleft hq2 hbX
    have hbne : b ≠ S.mult := by
      intro h; subst h; exact mult_not_mem_Xlevel_one S hbX
    have hbB : b ∈ Bset S := by
      unfold Bset
      exact Finset.mem_erase.mpr ⟨hbne, hbP⟩
    have hlev : S.inLevel 1 b := ((S.mem_Xlevel).1 hbX).2
    have hl : lvlOf S b = 1 := lvlOf_eq_of_inLevel hlev
    exact ⟨hbB, hl⟩

lemma Bpart_eq_Plevel {S : NS} (hq : S.q = 6) {u : ℕ} (hu2 : 2 ≤ u) (hu5 : u ≤ 5) :
    Bpart S u = S.Plevel u := by
  ext b
  rw [mem_Bpart]
  constructor
  · rintro ⟨hbB, hbu⟩
    have hbP := Bset_subset_Pleft S hbB
    have hprim := ((S.mem_Pleft).1 hbP).1
    have hbS : b ∈ S := ((S.mem_primitives).1 hprim).1
    have hlev : S.inLevel u b := by
      have := lvlOf_inLevel (Bset_mem_apery hbB)
      rwa [hbu] at this
    exact (S.mem_Plevel).2 ⟨hbS, hlev, hprim⟩
  · intro hbPu
    have hb' := (S.mem_Plevel).1 hbPu
    have hbS := hb'.1
    have hlev := hb'.2.1
    have hprim := hb'.2.2
    have hbne : b ≠ S.mult := by
      intro h; subst h
      have hlevm : S.inLevel 1 S.mult := by
        unfold NS.inLevel
        have := S.rho_lt_mult; have := S.mult_pos; omega
      have := inLevel_unique hlevm hlev
      omega
    have hbc : b < S.conductor := Plevel_lt_conductor hq (by omega) hu5 hbPu
    have hbP : b ∈ S.Pleft := (S.mem_Pleft).2 ⟨hprim, hbc⟩
    have hbB : b ∈ Bset S := Finset.mem_erase.mpr ⟨hbne, hbP⟩
    exact ⟨hbB, lvlOf_eq_of_inLevel hlev⟩

lemma card_Bpart_one {S : NS} (hq : S.q = 6) :
    (Bpart S 1).card = S.p 1 - 1 := by
  have h := Bpart_one_eq_Xlevel hq
  rw [h]
  have hp1 : S.p 1 = (S.Xlevel 1).card + 1 := by
    unfold NS.p
    rw [Depth5Gen.Plevel_one_eq (S := S) (by omega : 2 ≤ S.q),
      Finset.card_insert_of_notMem (mult_not_mem_Xlevel_one S)]
  omega

lemma card_Bpart {S : NS} (hq : S.q = 6) {u : ℕ} (hu2 : 2 ≤ u) (hu4 : u ≤ 4) :
    (Bpart S u).card = S.p u := by
  rw [Bpart_eq_Plevel hq hu2 (by omega)]
  rfl

/-! ## Multiset-type fibers and their capacity -/

lemma count_map_eq_filter_card (ell : ℕ → ℕ) (m : Multiset ℕ) (u : ℕ) :
    Multiset.count u (m.map ell) = (m.filter (fun b => ell b = u)).card := by
  rw [Multiset.count_map]
  congr 1
  apply Multiset.filter_congr
  intro a _
  exact eq_comm

/-- A multiset whose elements have levels in `1..4` is the sum of its four
level filters. -/
lemma multiset_eq_sum_levelFilters (ell : ℕ → ℕ) (m : Multiset ℕ)
    (h : ∀ b ∈ m, ell b ∈ Finset.Icc 1 4) :
    m = ∑ u ∈ (Finset.Icc 1 4 : Finset ℕ), m.filter (fun b => ell b = u) := by
  classical
  apply Multiset.ext.mpr
  intro a
  have hcountsum : Multiset.count a
      (∑ u ∈ (Finset.Icc 1 4 : Finset ℕ), m.filter (fun b => ell b = u)) =
      ∑ u ∈ (Finset.Icc 1 4 : Finset ℕ),
        (if ell a = u then Multiset.count a m else 0) := by
    have : ∀ (s : Finset ℕ), Multiset.count a
        (∑ u ∈ s, m.filter (fun b => ell b = u)) =
        ∑ u ∈ s, Multiset.count a (m.filter (fun b => ell b = u)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert x xs hx ih =>
          simp [Finset.sum_insert hx, Multiset.count_add, ih]
    rw [this]
    apply Finset.sum_congr rfl
    intro u _
    rw [Multiset.count_filter]
  rw [hcountsum]
  by_cases ha : ell a ∈ Finset.Icc 1 4
  · rw [Finset.sum_eq_single (ell a)]
    · simp
    · intro u hu hne
      simp [if_neg (Ne.symm hne)]
    · intro hnot; exact absurd ha hnot
  · have hnotmem : a ∉ m := by
      intro ham
      exact ha (h a ham)
    rw [Multiset.count_eq_zero.mpr hnotmem]
    symm
    apply Finset.sum_eq_zero
    intro u hu
    have hne : ell a ≠ u := by
      intro heq
      apply ha
      rw [heq]
      exact hu
    simp [hne]

/-- The level-type fiber of `B.sym r` over a fixed level multiset `τ`. -/
def levelFiber (B : Finset ℕ) (ell : ℕ → ℕ) (r : ℕ) (τ : Sym ℕ r) :
    Finset (Sym ℕ r) :=
  (B.sym r).filter (fun m => ∀ u ∈ (Finset.Icc 1 4 : Finset ℕ),
    Multiset.count u ((m : Multiset ℕ).map ell) =
      Multiset.count u (τ : Multiset ℕ))

/-- **Multiset-type capacity bound.**  If all elements of `B` have levels in
`1..4`, then the number of multisets of size `r` from `B` with a fixed level
multiset `τ` is at most
`∏_{u=1}^4 C(b_u + n_u(τ) - 1, n_u(τ))`. -/
theorem card_levelFiber_le (B : Finset ℕ) (ell : ℕ → ℕ)
    (hBlev : ∀ b ∈ B, ell b ∈ Finset.Icc 1 4) (r : ℕ) (τ : Sym ℕ r) :
    (levelFiber B ell r τ).card ≤
      Nat.choose ((B.filter (fun b => ell b = 1)).card +
          Multiset.count 1 (τ : Multiset ℕ) - 1)
          (Multiset.count 1 (τ : Multiset ℕ)) *
        (Nat.choose ((B.filter (fun b => ell b = 2)).card +
            Multiset.count 2 (τ : Multiset ℕ) - 1)
            (Multiset.count 2 (τ : Multiset ℕ)) *
          (Nat.choose ((B.filter (fun b => ell b = 3)).card +
              Multiset.count 3 (τ : Multiset ℕ) - 1)
              (Multiset.count 3 (τ : Multiset ℕ)) *
            Nat.choose ((B.filter (fun b => ell b = 4)).card +
                Multiset.count 4 (τ : Multiset ℕ) - 1)
                (Multiset.count 4 (τ : Multiset ℕ)))) := by
  classical
  let n : ℕ → ℕ := fun u => Multiset.count u (τ : Multiset ℕ)
  let Bu : ℕ → Finset ℕ := fun u => B.filter (fun b => ell b = u)
  let Pu : ℕ → Finset (Sym ℕ (n 0)) := fun _ => ∅ -- dummy, replaced below
  -- define the four target Finsets
  let P1 : Finset (Sym ℕ (n 1)) := (Bu 1).sym (n 1)
  let P2 : Finset (Sym ℕ (n 2)) := (Bu 2).sym (n 2)
  let P3 : Finset (Sym ℕ (n 3)) := (Bu 3).sym (n 3)
  let P4 : Finset (Sym ℕ (n 4)) := (Bu 4).sym (n 4)
  let T : Finset ((Sym ℕ (n 1) × Sym ℕ (n 2)) ×
      (Sym ℕ (n 3) × Sym ℕ (n 4))) :=
    (P1 ×ˢ P2) ×ˢ (P3 ×ˢ P4)
  -- extract a part of a fiber multiset
  let part : (m : Sym ℕ r) → m ∈ levelFiber B ell r τ → (u : ℕ) → u ∈ Finset.Icc 1 4 →
      Sym ℕ (n u) :=
    fun m hm u hu =>
      ⟨(m : Multiset ℕ).filter (fun b => ell b = u), by
        have hc := (Finset.mem_filter.mp hm).2 u hu
        rw [← count_map_eq_filter_card ell (m : Multiset ℕ) u]
        exact hc⟩
  -- total map on `Sym ℕ r`, with a default outside the fiber
  let fAll : Sym ℕ r → (Sym ℕ (n 1) × Sym ℕ (n 2)) ×
      (Sym ℕ (n 3) × Sym ℕ (n 4)) :=
    fun m =>
      if hm : m ∈ levelFiber B ell r τ then
        ((part m hm 1 (by norm_num), part m hm 2 (by norm_num)),
         (part m hm 3 (by norm_num), part m hm 4 (by norm_num)))
      else
        ((Sym.replicate (n 1) 0, Sym.replicate (n 2) 0),
         (Sym.replicate (n 3) 0, Sym.replicate (n 4) 0))
  have hmaps : Set.MapsTo fAll ↑(levelFiber B ell r τ) ↑T := by
    intro m hm
    simp only [Finset.mem_coe] at hm
    have hmB : m ∈ B.sym r := (Finset.mem_filter.mp hm).1
    have hmemB : ∀ a ∈ (m : Multiset ℕ), a ∈ B := by
      intro a ha
      exact (Finset.mem_sym_iff.mp hmB) a ha
    change fAll m ∈ (P1 ×ˢ P2) ×ˢ (P3 ×ˢ P4)
    rw [Finset.mem_product, Finset.mem_product, Finset.mem_product]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · simp only [fAll, dif_pos hm, part]
      apply Finset.mem_sym_iff.mpr
      intro a ha
      rw [Finset.mem_filter]
      exact ⟨hmemB a (Multiset.mem_of_mem_filter ha), (Multiset.mem_filter.mp ha).2⟩
    · simp only [fAll, dif_pos hm, part]
      apply Finset.mem_sym_iff.mpr
      intro a ha
      rw [Finset.mem_filter]
      exact ⟨hmemB a (Multiset.mem_of_mem_filter ha), (Multiset.mem_filter.mp ha).2⟩
    · simp only [fAll, dif_pos hm, part]
      apply Finset.mem_sym_iff.mpr
      intro a ha
      rw [Finset.mem_filter]
      exact ⟨hmemB a (Multiset.mem_of_mem_filter ha), (Multiset.mem_filter.mp ha).2⟩
    · simp only [fAll, dif_pos hm, part]
      apply Finset.mem_sym_iff.mpr
      intro a ha
      rw [Finset.mem_filter]
      exact ⟨hmemB a (Multiset.mem_of_mem_filter ha), (Multiset.mem_filter.mp ha).2⟩
  have hinj : Set.InjOn fAll ↑(levelFiber B ell r τ) := by
    intro m hm m' hm' hfeq
    simp only [Finset.mem_coe] at hm hm'
    have h1 : ((m : Multiset ℕ).filter (fun b => ell b = 1)) =
        ((m' : Multiset ℕ).filter (fun b => ell b = 1)) := by
      have := congrArg (fun z =>
        ((z.1.1 : Sym ℕ (n 1)) : Multiset ℕ)) hfeq
      simpa [fAll, dif_pos hm, dif_pos hm', part] using this
    have h2 : ((m : Multiset ℕ).filter (fun b => ell b = 2)) =
        ((m' : Multiset ℕ).filter (fun b => ell b = 2)) := by
      have := congrArg (fun z =>
        ((z.1.2 : Sym ℕ (n 2)) : Multiset ℕ)) hfeq
      simpa [fAll, dif_pos hm, dif_pos hm', part] using this
    have h3 : ((m : Multiset ℕ).filter (fun b => ell b = 3)) =
        ((m' : Multiset ℕ).filter (fun b => ell b = 3)) := by
      have := congrArg (fun z =>
        ((z.2.1 : Sym ℕ (n 3)) : Multiset ℕ)) hfeq
      simpa [fAll, dif_pos hm, dif_pos hm', part] using this
    have h4 : ((m : Multiset ℕ).filter (fun b => ell b = 4)) =
        ((m' : Multiset ℕ).filter (fun b => ell b = 4)) := by
      have := congrArg (fun z =>
        ((z.2.2 : Sym ℕ (n 4)) : Multiset ℕ)) hfeq
      simpa [fAll, dif_pos hm, dif_pos hm', part] using this
    have hmB : m ∈ B.sym r := (Finset.mem_filter.mp hm).1
    have hmB' : m' ∈ B.sym r := (Finset.mem_filter.mp hm').1
    have hlevm : ∀ a ∈ (m : Multiset ℕ), ell a ∈ Finset.Icc 1 4 := by
      intro a ha
      exact hBlev a ((Finset.mem_sym_iff.mp hmB) a ha)
    have hlevm' : ∀ a ∈ (m' : Multiset ℕ), ell a ∈ Finset.Icc 1 4 := by
      intro a ha
      exact hBlev a ((Finset.mem_sym_iff.mp hmB') a ha)
    have hm_sum := multiset_eq_sum_levelFilters ell (m : Multiset ℕ) hlevm
    have hm'_sum := multiset_eq_sum_levelFilters ell (m' : Multiset ℕ) hlevm'
    apply Sym.ext
    rw [hm_sum, hm'_sum]
    apply Finset.sum_congr rfl
    intro u hu
    have hu' := Finset.mem_Icc.mp hu
    obtain ⟨hu1, hu4⟩ := hu'
    interval_cases u
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  have hle := Finset.card_le_card_of_injOn fAll hmaps hinj
  have hTcard : T.card =
      Nat.choose ((B.filter (fun b => ell b = 1)).card +
          Multiset.count 1 (τ : Multiset ℕ) - 1)
          (Multiset.count 1 (τ : Multiset ℕ)) *
        (Nat.choose ((B.filter (fun b => ell b = 2)).card +
            Multiset.count 2 (τ : Multiset ℕ) - 1)
            (Multiset.count 2 (τ : Multiset ℕ)) *
          (Nat.choose ((B.filter (fun b => ell b = 3)).card +
              Multiset.count 3 (τ : Multiset ℕ) - 1)
              (Multiset.count 3 (τ : Multiset ℕ)) *
            Nat.choose ((B.filter (fun b => ell b = 4)).card +
                Multiset.count 4 (τ : Multiset ℕ) - 1)
                (Multiset.count 4 (τ : Multiset ℕ)))) := by
    simp only [T, Finset.card_product, P1, P2, P3, P4, Bu]
    rw [Depth5Bands.card_sym, Depth5Bands.card_sym,
      Depth5Bands.card_sym, Depth5Bands.card_sym]
    ring
  exact hle.trans_eq hTcard

end

end Q6
end NumericalSemigroup
