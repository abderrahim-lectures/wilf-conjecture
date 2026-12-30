import NumericalSemigroup.Paper19TypeBound

/-!
# The small-PF bound `|PF(S) ∩ [1,m-1]| ≤ e - 2` for `q ≥ 2`

Formalizes Theorem 6.2 of `results/counterexample-construction-3.md`
(m8): for every numerical semigroup with `q ≥ 2`,
`|PF(S) ∩ [1,m-1]| ≤ e(S) - 2`.
The proof is the elementary subgroup-closure argument: if equality
`|B| = e - 1` held, the shifted set `B + m` would exhaust `P \ {m}`;
then `H = {0} ∪ B` is closed under addition modulo `m`, forcing `e = m`
and hence `P = [m, 2m-1]`, `c = m`, `q = 1`, contradiction.
-/

open scoped BigOperators

namespace NumericalSemigroup
namespace NS

open Section5

variable {S : NS}

/-- `B = PF(S) ∩ [1, m-1]`, written as the filter `f < m`. -/
noncomputable def lowPF (S : NS) : Finset ℕ :=
  S.PF.filter (fun f => f < S.mult)

lemma mem_lowPF {f : ℕ} : f ∈ S.lowPF ↔ f ∈ S.PF ∧ f < S.mult :=
  Finset.mem_filter

/-- Any positive element of `S` below `2m` is primitive. -/
lemma isPrimitive_of_mem_lt_two_mul {z : ℕ} (hzS : z ∈ S) (hzpos : 0 < z)
    (hz2 : z < 2 * S.mult) : S.IsPrimitive z := by
  refine ⟨hzS, hzpos, ?_⟩
  intro y w hy hw hy0 hw0 heq
  have hyge := S.mult_le hy hy0
  have hwge := S.mult_le hw hw0
  omega

/-- `B ↦ B + m` injects `PF ∩ [1,m-1]` into `P \ {m}`. -/
lemma lowPF_shift_subset :
    S.lowPF.image (fun b => b + S.mult) ⊆ S.primitives.erase S.mult := by
  classical
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩
  rw [mem_lowPF] at hb
  obtain ⟨hbPF, hbm⟩ := hb
  have hbnotS : b ∉ S := ((S.mem_PF).1 hbPF).1
  have hb0 : 0 < b := by
    by_contra h
    have : b = 0 := by omega
    subst this
    exact hbnotS S.zero_mem
  have hbmem : b + S.mult ∈ S :=
    ((S.mem_PF).1 hbPF).2 S.mult S.mult_mem S.mult_pos
  have hprim : S.IsPrimitive (b + S.mult) :=
    S.isPrimitive_of_mem_lt_two_mul hbmem (by omega) (by omega)
  rw [Finset.mem_erase]
  refine ⟨by omega, (S.mem_primitives).2 hprim⟩

lemma card_lowPF_le_embeddingDim_sub_one :
    S.lowPF.card ≤ S.embeddingDim - 1 := by
  classical
  have hinj : Function.Injective (fun b : ℕ => b + S.mult) := by
    intro a b hab
    exact Nat.add_right_cancel hab
  have hcard : (S.lowPF.image (fun b => b + S.mult)).card = S.lowPF.card := by
    rw [Finset.card_image_of_injective _ hinj]
  have hle := Finset.card_le_card S.lowPF_shift_subset
  rw [hcard, Finset.card_erase_of_mem S.mult_mem_primitives] at hle
  unfold embeddingDim
  exact hle

/-- Equality case: if `|B| = e - 1`, then `P = {m} ∪ (B + m)`. -/
lemma primitives_eq_of_card_lowPF_eq (hcard : S.lowPF.card = S.embeddingDim - 1) :
    S.primitives = insert S.mult (S.lowPF.image (fun b => b + S.mult)) := by
  classical
  have himgcard : (S.lowPF.image (fun b => b + S.mult)).card = S.lowPF.card := by
    apply Finset.card_image_of_injective
    intro a b hab
    exact Nat.add_right_cancel hab
  have herase : (S.primitives.erase S.mult).card = S.embeddingDim - 1 := by
    rw [Finset.card_erase_of_mem S.mult_mem_primitives]
    rfl
  have hsub := S.lowPF_shift_subset
  have heq : S.lowPF.image (fun b => b + S.mult) = S.primitives.erase S.mult := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [himgcard, herase, hcard]
  have hm := S.mult_mem_primitives
  rw [heq, Finset.insert_erase hm]

/-- Structure of primitive elements under the equality hypothesis. -/
lemma mem_primitives_iff_of_card_lowPF_eq (hcard : S.lowPF.card = S.embeddingDim - 1)
    {z : ℕ} :
    z ∈ S.primitives ↔ z = S.mult ∨ ∃ b ∈ S.lowPF, b + S.mult = z := by
  classical
  rw [S.primitives_eq_of_card_lowPF_eq hcard]
  simp only [Finset.mem_insert, Finset.mem_image]

/-- Auxiliary case `x + y < m` of closure of `{0} ∪ B` modulo `m`. -/
lemma lowPF_add_mod_of_sum_lt (hcard : S.lowPF.card = S.embeddingDim - 1)
    {x y : ℕ} (hx : x ∈ S.lowPF) (hy : y ∈ S.lowPF) (hs : x + y < S.mult) :
    (x + y) % S.mult ∈ insert 0 S.lowPF := by
  classical
  rw [mem_lowPF] at hx hy
  obtain ⟨hxPF, hxm⟩ := hx
  obtain ⟨hyPF, hym⟩ := hy
  have hxnotS : x ∉ S := ((S.mem_PF).1 hxPF).1
  have hynotS : y ∉ S := ((S.mem_PF).1 hyPF).1
  have hx0 : 0 < x := by
    by_contra h
    have : x = 0 := by omega
    subst this; exact hxnotS S.zero_mem
  have hy0 : 0 < y := by
    by_contra h
    have : y = 0 := by omega
    subst this; exact hynotS S.zero_mem
  have hyadd : y + S.mult ∈ S :=
    ((S.mem_PF).1 hyPF).2 S.mult S.mult_mem S.mult_pos
  have hxadd : x + (y + S.mult) ∈ S :=
    ((S.mem_PF).1 hxPF).2 (y + S.mult) hyadd (by omega)
  have hmem : x + y + S.mult ∈ S := by
    have : x + (y + S.mult) = x + y + S.mult := by omega
    rwa [this] at hxadd
  have hpos : 0 < x + y + S.mult := by omega
  have hlt2m : x + y + S.mult < 2 * S.mult := by omega
  have hprim : S.IsPrimitive (x + y + S.mult) :=
    S.isPrimitive_of_mem_lt_two_mul hmem hpos hlt2m
  have hprimMem : x + y + S.mult ∈ S.primitives := (S.mem_primitives).2 hprim
  have hne : x + y + S.mult ≠ S.mult := by omega
  have hstruct := (S.mem_primitives_iff_of_card_lowPF_eq hcard).1 hprimMem
  rcases hstruct with h | ⟨b, hb, hbeq⟩
  · omega
  · have hbs : b = x + y := by omega
    have hsmod : (x + y) % S.mult = x + y := Nat.mod_eq_of_lt (by omega)
    rw [hsmod, ← hbs]
    exact Finset.mem_insert_of_mem hb

/-- Closure of `H = {0} ∪ B` under addition modulo `m`, under the equality
hypothesis `|B| = e - 1`. -/
lemma lowPF_closure_mod (hcard : S.lowPF.card = S.embeddingDim - 1)
    {x y : ℕ} (hx : x ∈ insert 0 S.lowPF) (hy : y ∈ insert 0 S.lowPF) :
    (x + y) % S.mult ∈ insert 0 S.lowPF := by
  classical
  have hmpos := S.mult_pos
  rw [Finset.mem_insert] at hx hy
  rcases hx with rfl | hxB
  · rcases hy with rfl | hyB
    · simp
    · have hy_lt := (mem_lowPF.mp hyB).2
      have h0 : (0 + y) % S.mult = y := by
        rw [Nat.zero_add, Nat.mod_eq_of_lt hy_lt]
      rw [h0]
      exact Finset.mem_insert_of_mem hyB
  · rcases hy with rfl | hyB
    · have hx_lt : x < S.mult := (mem_lowPF.mp hxB).2
      have h0 : (x + 0) % S.mult = x := by
        rw [Nat.add_zero, Nat.mod_eq_of_lt hx_lt]
      rw [h0]
      exact Finset.mem_insert_of_mem hxB
    · -- both in B
      have hxB' := mem_lowPF.mp hxB
      have hyB' := mem_lowPF.mp hyB
      obtain ⟨hxPF, hxm⟩ := hxB'
      obtain ⟨hyPF, hym⟩ := hyB'
      have hxnotS : x ∉ S := ((S.mem_PF).1 hxPF).1
      have hynotS : y ∉ S := ((S.mem_PF).1 hyPF).1
      have hx0 : 0 < x := by
        by_contra h
        have : x = 0 := by omega
        subst this; exact hxnotS S.zero_mem
      have hy0 : 0 < y := by
        by_contra h
        have : y = 0 := by omega
        subst this; exact hynotS S.zero_mem
      by_cases hlt : x + y < S.mult
      · exact S.lowPF_add_mod_of_sum_lt hcard hxB hyB hlt
      · by_cases heq : x + y = S.mult
        · have : (x + y) % S.mult = 0 := by rw [heq, Nat.mod_self]
          rw [this]
          exact Finset.mem_insert_self _ _
        · -- x + y > m
          have hsgt : S.mult < x + y := by omega
          set s := x + y with hsdef
          set r := s - S.mult with hrdef
          have hr_lt : r < S.mult := by omega
          have hr_pos : 0 < r := by omega
          have hyadd : y + S.mult ∈ S :=
            ((S.mem_PF).1 hyPF).2 S.mult S.mult_mem S.mult_pos
          have hxadd : x + (y + S.mult) ∈ S :=
            ((S.mem_PF).1 hxPF).2 (y + S.mult) hyadd (by omega)
          have hzS : s + S.mult ∈ S := by
            have : x + (y + S.mult) = s + S.mult := by omega
            rwa [this] at hxadd
          have hzpos : 0 < s + S.mult := by omega
          -- `s + m` is not primitive: primitives are `m` or `b + m ≤ 2m - 1`
          have hznotprim : ¬ S.IsPrimitive (s + S.mult) := by
            intro hp
            have hpMem : s + S.mult ∈ S.primitives := (S.mem_primitives).2 hp
            rcases (S.mem_primitives_iff_of_card_lowPF_eq hcard).1 hpMem with h | ⟨b, hb, hbeq⟩
            · omega
            · have hb_lt := (mem_lowPF.mp hb).2
              omega
          have hdecomp : ∃ a b, a ∈ S ∧ b ∈ S ∧ 0 < a ∧ 0 < b ∧ s + S.mult = a + b := by
            by_contra h
            apply hznotprim
            refine ⟨hzS, hzpos, ?_⟩
            intro a b ha hb ha0 hb0 heq
            exact h ⟨a, b, ha, hb, ha0, hb0, heq⟩
          obtain ⟨a, b, haS, hbS, ha0, hb0, hsum⟩ := hdecomp
          have hage : S.mult ≤ a := S.mult_le haS ha0
          have hbge : S.mult ≤ b := S.mult_le hbS hb0
          have ha2 : a < 2 * S.mult := by omega
          have hb2 : b < 2 * S.mult := by omega
          have haprim : a ∈ S.primitives :=
            (S.mem_primitives).2 (S.isPrimitive_of_mem_lt_two_mul haS ha0 ha2)
          have hbprim : b ∈ S.primitives :=
            (S.mem_primitives).2 (S.isPrimitive_of_mem_lt_two_mul hbS hb0 hb2)
          have haH : ∃ ha ∈ insert 0 S.lowPF, S.mult + ha = a := by
            rcases (S.mem_primitives_iff_of_card_lowPF_eq hcard).1 haprim with h | ⟨ba, hba, hbaeq⟩
            · exact ⟨0, Finset.mem_insert_self _ _, by omega⟩
            · exact ⟨ba, Finset.mem_insert_of_mem hba, by omega⟩
          have hbH : ∃ hb ∈ insert 0 S.lowPF, S.mult + hb = b := by
            rcases (S.mem_primitives_iff_of_card_lowPF_eq hcard).1 hbprim with h | ⟨bb, hbb, hbbeq⟩
            · exact ⟨0, Finset.mem_insert_self _ _, by omega⟩
            · exact ⟨bb, Finset.mem_insert_of_mem hbb, by omega⟩
          obtain ⟨ha, hhaH, hhaeq⟩ := haH
          obtain ⟨hb, hhbH, hhseq⟩ := hbH
          have hsumH : ha + hb = r := by omega
          have hrH : r ∈ insert 0 S.lowPF := by
            rcases Finset.mem_insert.mp hhaH with rfl | haB
            · rw [← hsumH, Nat.zero_add]; exact hhbH
            · rcases Finset.mem_insert.mp hhbH with rfl | hbB
              · rw [← hsumH, Nat.add_zero]; exact hhaH
              · have hlt2 : ha + hb < S.mult := by omega
                have hres := S.lowPF_add_mod_of_sum_lt hcard haB hbB hlt2
                have hrlt : r < S.mult := by omega
                rw [hsumH, Nat.mod_eq_of_lt hrlt] at hres
                exact hres
          have hmod : (x + y) % S.mult = r := by
            have hs_eq : x + y = S.mult + r := by omega
            rw [hs_eq, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod,
              Nat.mod_eq_of_lt hr_lt]
          rw [hmod]
          exact hrH

/-- A sum of elements of `H = {0} ∪ B` remains in `H` modulo `m`. -/
lemma list_sum_mod_mem_insert (hcard : S.lowPF.card = S.embeddingDim - 1) :
    ∀ l : List ℕ, (∀ h ∈ l, h ∈ insert 0 S.lowPF) →
      l.sum % S.mult ∈ insert 0 S.lowPF := by
  classical
  intro l
  induction l with
  | nil =>
      intro _
      simp [Finset.mem_insert]
  | cons a t ih =>
      intro hl
      have haH : a ∈ insert 0 S.lowPF := hl a (by simp)
      have htH : ∀ h ∈ t, h ∈ insert 0 S.lowPF := by
        intro h hh; exact hl h (by simp [hh])
      have ht := ih htH
      have hcl := S.lowPF_closure_mod hcard haH ht
      have hsum : (a + t.sum) % S.mult = (a + t.sum % S.mult) % S.mult := by
        rw [Nat.add_mod_mod]
      rw [List.sum_cons, hsum]
      exact hcl

/-- Every primitive element has residue modulo `m` in `H = {0} ∪ B`
under the equality hypothesis. -/
lemma primitive_mod_mem_insert (hcard : S.lowPF.card = S.embeddingDim - 1)
    {p : ℕ} (hp : p ∈ S.primitives) : p % S.mult ∈ insert 0 S.lowPF := by
  classical
  rcases (S.mem_primitives_iff_of_card_lowPF_eq hcard).1 hp with rfl | ⟨b, hb, rfl⟩
  · simp [Finset.mem_insert]
  · have hbm := (mem_lowPF.mp hb).2
    have : (b + S.mult) % S.mult = b := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt hbm, Nat.mod_self, add_zero,
        Nat.mod_eq_of_lt hbm]
    rw [this]
    exact Finset.mem_insert_of_mem hb

/-- A list of primitives has sum residue in `H = {0} ∪ B`. -/
lemma list_primitives_sum_mod_mem_insert (hcard : S.lowPF.card = S.embeddingDim - 1)
    (l : List ℕ) (hl : ∀ p ∈ l, p ∈ S.primitives) :
    l.sum % S.mult ∈ insert 0 S.lowPF := by
  classical
  induction l with
  | nil => simp [Finset.mem_insert]
  | cons a t ih =>
      have haH : a % S.mult ∈ insert 0 S.lowPF :=
        S.primitive_mod_mem_insert hcard (hl a (by simp))
      have htH : t.sum % S.mult ∈ insert 0 S.lowPF :=
        ih (fun p hp => hl p (by simp [hp]))
      have hcl := S.lowPF_closure_mod hcard haH htH
      have hsum : (a + t.sum) % S.mult = (a % S.mult + t.sum % S.mult) % S.mult := by
        rw [Nat.add_mod]
      rw [List.sum_cons, hsum]
      exact hcl

/-- **Theorem 6.2 (m8), formalized:** if `q ≥ 2`, then
`|PF(S) ∩ [1,m-1]| ≤ e(S) - 2`. -/
theorem card_lowPF_le_embeddingDim_sub_two (hq2 : 2 ≤ S.q) :
    S.lowPF.card ≤ S.embeddingDim - 2 := by
  classical
  have hmpos : 0 < S.mult := S.mult_pos
  by_contra hcon
  push Not at hcon
  -- From `|B| ≤ e - 1` and `not |B| ≤ e - 2`, we get equality.
  have hle1 := S.card_lowPF_le_embeddingDim_sub_one
  have he2 : 2 ≤ S.embeddingDim := by omega
  have hcard : S.lowPF.card = S.embeddingDim - 1 := by omega
  -- `H = {0} ∪ B` is contained in `range m`.
  set H := insert 0 S.lowPF with hHdef
  have hHsub : H ⊆ Finset.range S.mult := by
    intro x hx
    rw [Finset.mem_range]
    rcases Finset.mem_insert.mp hx with rfl | hxB
    · exact S.mult_pos
    · exact (mem_lowPF.mp hxB).2
  have hHcard : H.card = S.embeddingDim := by
    have h0not : (0 : ℕ) ∉ S.lowPF := by
      rw [mem_lowPF]
      intro h
      exact ((S.mem_PF).1 h.1).1 S.zero_mem
    rw [hHdef, Finset.card_insert_of_notMem h0not, hcard]
    have hepos : 1 ≤ S.embeddingDim := by omega
    omega
  -- If `e < m`, pick a residue `r < m` outside `H`; all `r + km` are gaps.
  have hHfull : H = Finset.range S.mult := by
    by_contra hne
    have hle : H.card ≤ S.mult := by
      simpa [Finset.card_range] using Finset.card_le_card hHsub
    have hnecard : H.card ≠ S.mult := by
      intro heq
      apply hne
      apply Finset.eq_of_subset_of_card_le hHsub
      rw [Finset.card_range, heq]
    have hltcard : H.card < (Finset.range S.mult).card := by
      rw [Finset.card_range]; omega
    have hnot_sub : ¬ Finset.range S.mult ⊆ H := by
      intro hsub
      have hle' : S.mult ≤ H.card := by
        simpa [Finset.card_range] using Finset.card_le_card hsub
      omega
    -- extract `r ∈ range m`, `r ∉ H`
    have hex : ∃ r ∈ Finset.range S.mult, r ∉ H := by
      by_contra h
      push Not at h
      exact hnot_sub (fun x hx => h x hx)
    obtain ⟨r, hr_range, hr_notH⟩ := hex
    rw [Finset.mem_range] at hr_range
    -- all `n = r + k*m` are gaps
    have hgap : ∀ k : ℕ, r + k * S.mult ∉ S := by
      intro k hkS
      obtain ⟨l, hlprim, hlsum⟩ := exists_list_primitives S hkS
      have hlprimMem : ∀ p ∈ l, p ∈ S.primitives := fun p hp => (S.mem_primitives).2 (hlprim p hp)
      have hres := S.list_primitives_sum_mod_mem_insert hcard l hlprimMem
      have hlmod : l.sum % S.mult = r := by
        rw [hlsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_range]
      rw [hlmod] at hres
      exact hr_notH hres
    obtain ⟨N, hN⟩ := S.mem_of_ge
    let k := N + 1
    have hkN : N ≤ r + k * S.mult := by
      have hm1 : 1 ≤ S.mult := S.mult_pos
      have : N ≤ k * S.mult := by
        calc N ≤ k := by omega
          _ = k * 1 := (Nat.mul_one k).symm
          _ ≤ k * S.mult := Nat.mul_le_mul_left k hm1
      omega
    exact hgap k (hN (r + k * S.mult) hkN)
  -- Hence `H = range m`, so `B = {1, ..., m-1}` and `P = [m, 2m-1]`.
  have hB_eq : S.lowPF = (Finset.range S.mult).erase 0 := by
    have h := hHfull
    rw [hHdef] at h
    ext x
    constructor
    · intro hx
      rw [Finset.mem_erase]
      exact ⟨by
        intro h0
        subst h0
        rw [mem_lowPF] at hx
        exact ((S.mem_PF).1 hx.1).1 S.zero_mem, by
        rw [← h]
        exact Finset.mem_insert_of_mem hx⟩
    · intro hx
      rw [Finset.mem_erase] at hx
      have hxH : x ∈ insert 0 S.lowPF := by rw [h]; exact hx.2
      rcases Finset.mem_insert.mp hxH with rfl | hxB
      · exact absurd rfl hx.1
      · exact hxB
  -- all `n ≥ m` belong to `S`
  have hall_ge : ∀ n : ℕ, S.mult ≤ n → n ∈ S := by
    intro n hn
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hlt : n < 2 * S.mult
      · -- `n ∈ [m, 2m)` is primitive, hence lies in `P`
        have hnmemPrim : n ∈ S.primitives := by
          rw [S.primitives_eq_of_card_lowPF_eq hcard, Finset.mem_insert]
          by_cases heq : n = S.mult
          · exact Or.inl heq
          · right
            rw [Finset.mem_image]
            refine ⟨n - S.mult, ?_, by omega⟩
            rw [hB_eq, Finset.mem_erase, Finset.mem_range]
            exact ⟨by omega, by omega⟩
        exact ((S.mem_primitives).1 hnmemPrim).1
      · have hnm_ge : S.mult ≤ n - S.mult := by omega
        have hnm_lt : n - S.mult < n := by omega
        have hnmS : n - S.mult ∈ S := ih (n - S.mult) hnm_lt hnm_ge
        have hsum : n = S.mult + (n - S.mult) := by omega
        rw [hsum]
        exact S.add_mem S.mult_mem hnmS
  -- contradiction: all n ≥ m in S gives `frob < m`, hence `c ≤ m`, so `q < 2`.
  have hfrob_lt : S.frob < S.mult := by
    by_contra h
    have hmem : S.frob ∈ S := hall_ge S.frob (by omega)
    exact S.frob_not_mem hmem
  have hc_le : S.conductor ≤ S.mult := by
    unfold NS.conductor
    omega
  have hq_lt : S.q < 2 := by
    unfold NS.q
    have hm2 : 2 ≤ S.mult := by
      by_contra hm
      have hm1 : S.mult = 1 := by omega
      obtain ⟨g, hg⟩ := S.exists_gap
      have hgS : g ∈ S := by
        have := S.mul_mult_mem g
        rw [hm1, mul_one] at this
        exact this
      exact hg hgS
    have hcpos : 1 ≤ S.conductor := S.conductor_pos
    have hnum : S.conductor + S.mult - 1 < 2 * S.mult := by omega
    have hnum' : S.conductor + S.mult - 1 < S.mult * 2 := by
      rw [Nat.mul_comm]; exact hnum
    exact Nat.div_lt_of_lt_mul hnum'
  omega

end NS
end NumericalSemigroup
