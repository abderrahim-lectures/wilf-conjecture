import NumericalSemigroup.AperyCertificate
import NumericalSemigroup.Paper16Maximal
import NumericalSemigroup.BoundedWilf
import NumericalSemigroup.Section5

set_option maxHeartbeats 2000000

/-!
# Paper 17: the Cohen--Macaulay family `S_d`

This module uses the project's exact generated-semigroup model.  In particular,
`cmFamily d hd` is literally `〈14,14d+8,14d+9〉 ∪ [14(3d+1),∞)`.
No finite computation is used as an axiom.
-/

open scoped BigOperators
open NumericalSemigroup
open NumericalSemigroup.AperyCertificate

namespace NumericalSemigroup.Paper17CMFamily

-- Finite filters in this module use classical propositional decidability.
attribute [local instance] Classical.propDecidable

/-- The first large generator of the family. -/
def cmA (d : ℕ) : ℕ := 14 * d + 8

/-- The second large generator of the family. -/
def cmB (d : ℕ) : ℕ := 14 * d + 9

/-- The conductor threshold of the family. -/
def cmC (d : ℕ) : ℕ := 14 * (3 * d + 1)

/-- The three displayed generators. -/
def cmGens (d : ℕ) : List ℕ := [14, cmA d, cmB d]

/-- Every displayed generator is at least the multiplicity `14`. -/
lemma cmGens_ge {d : ℕ} (hd : 2 ≤ d) : ∀ g ∈ cmGens d, 14 ≤ g := by
  -- Unfold the three-element generator list.
  intro g hg
  simp [cmGens] at hg
  -- Each disjunct is immediate from the definitions and natural arithmetic.
  rcases hg with rfl | rfl | rfl
  · omega
  · simp [cmA]
    nlinarith
  · simp [cmB]
    nlinarith

/-- The multiplicity occurs in the displayed generator list. -/
lemma cmMemGens (d : ℕ) : 14 ∈ cmGens d := by
  -- It is the head of the list.
  simp [cmGens]

/-- The conductor threshold is at least two. -/
lemma cmC_two {d : ℕ} (hd : 2 ≤ d) : 2 ≤ cmC d := by
  -- Expand the threshold and use `d ≥ 2`.
  simp only [cmC]
  omega

/-- The conductor threshold is at least the multiplicity. -/
lemma cmC_fourteen (d : ℕ) : 14 ≤ cmC d := by
  -- The threshold is positive even without the hypothesis `d ≥ 2`.
  simp only [cmC]
  omega

/-- **The semigroup in `thm:cmfamily`**, with its tail included explicitly. -/
def cmFamily (d : ℕ) (hd : 2 ≤ d) : NS :=
  ofGenerators 14 (by norm_num) (by norm_num) (cmGens d) (cmGens_ge hd)
    (cmMemGens d) (cmC d) (cmC_two hd) (cmC_fourteen d)

/-- Membership in the family is generated-membership or membership in the tail. -/
lemma mem_cmFamily {d : ℕ} {hd : 2 ≤ d} {x : ℕ} :
    x ∈ cmFamily d hd ↔ InMonoid (cmGens d) x ∨ cmC d ≤ x := Iff.rfl

/-- A sum of displayed generators has a three-coefficient representation. -/
lemma inMonoid_cmGens_repr {d x : ℕ} (hx : InMonoid (cmGens d) x) :
    ∃ t a b : ℕ, x = 14 * t + a * cmA d + b * cmB d := by
  -- Extract the list witnessing generated-membership.
  rcases hx with ⟨l, hl, rfl⟩
  -- Induct on that list, adding one coefficient at each step.
  induction l with
  | nil =>
      exact ⟨0, 0, 0, by simp⟩
  | cons g l ih =>
      have hg : g ∈ cmGens d := hl g (by simp)
      have hl' : ∀ z ∈ l, z ∈ cmGens d := by
        intro z hz
        exact hl z (by simp [hz])
      obtain ⟨t, a, b, hrepr⟩ := ih hl'
      simp [cmGens] at hg
      rcases hg with rfl | rfl | rfl
      · exact ⟨t + 1, a, b, by simp only [List.sum_cons, hrepr]; ring⟩
      · exact ⟨t, a + 1, b, by simp only [List.sum_cons, hrepr]; ring⟩
      · exact ⟨t, a, b + 1, by simp only [List.sum_cons, hrepr]; ring⟩

/-- Below the conductor, a member has a representation using at most two large generators. -/
lemma repr_of_mem_lt_cmC {d : ℕ} {hd : 2 ≤ d} {x : ℕ}
    (hx : x ∈ cmFamily d hd) (hxc : x < cmC d) :
    ∃ t a b : ℕ, x = 14 * t + a * cmA d + b * cmB d ∧ a + b ≤ 2 := by
  -- The tail alternative contradicts the assumed upper bound.
  rcases (mem_cmFamily.mp hx) with hx | hx
  · obtain ⟨t, a, b, hrepr⟩ := inMonoid_cmGens_repr hx
    refine ⟨t, a, b, hrepr, ?_⟩
    -- Three large generators already exceed the conductor.
    by_contra hab
    have hab3 : 3 ≤ a + b := by omega
    have hA_le_B : cmA d ≤ cmB d := by simp [cmA, cmB]
    have hthree : 3 * cmA d ≤ a * cmA d + b * cmB d := by
      -- Use `a+b ≥ 3`, `A ≤ B`, and positivity to bound the large-generator sum.
      have ha : (a : ℤ) ≥ 0 := by positivity
      have hb : (b : ℤ) ≥ 0 := by positivity
      have habZ : (3 : ℤ) ≤ (a : ℤ) + (b : ℤ) := by exact_mod_cast hab3
      have hABZ : (cmA d : ℤ) ≤ (cmB d : ℤ) := by exact_mod_cast hA_le_B
      have hAZ : (0 : ℤ) ≤ (cmA d : ℤ) := by positivity
      have hBZ : (0 : ℤ) ≤ (cmB d : ℤ) := by positivity
      have hthreeZ : (3 : ℤ) * (cmA d : ℤ) ≤
          (a : ℤ) * (cmA d : ℤ) + (b : ℤ) * (cmB d : ℤ) := by nlinarith
      exact_mod_cast hthreeZ
    -- The displayed arithmetic gives `3A > C`.
    have hgt : cmC d < 3 * cmA d := by simp [cmC, cmA]; nlinarith
    omega
  · exact False.elim ((Nat.not_le_of_gt hxc) hx)

/-- The integer immediately before the displayed threshold is not in the family. -/
lemma cmC_pred_not_mem {d : ℕ} (hd : 2 ≤ d) : cmC d - 1 ∉ cmFamily d hd := by
  intro hx
  -- The strict bound needed for the three-coefficient representation is clear.
  have hxc : cmC d - 1 < cmC d := by
    have := cmC_two hd
    omega
  obtain ⟨t, a, b, hrepr, hab⟩ := repr_of_mem_lt_cmC hx hxc
  -- The coefficient bound leaves only six possibilities for `(a,b)`.
  have ha : a ≤ 2 := by omega
  have hb : b ≤ 2 := by omega
  interval_cases a <;> interval_cases b <;>
    simp [cmA, cmB, cmC] at hrepr <;> omega

/-- **Multiplicity in `thm:cmfamily`.** -/
theorem cmFamily_mult {d : ℕ} (hd : 2 ≤ d) : (cmFamily d hd).mult = 14 := by
  -- Apply the general multiplicity theorem for `ofGenerators`.
  exact mult_ofGenerators 14 (by norm_num) (by norm_num) (cmGens d) (cmGens_ge hd)
    (cmMemGens d) (cmC d) (cmC_two hd) (cmC_fourteen d)

/-- **Conductor in `thm:cmfamily`.** -/
theorem cmFamily_conductor {d : ℕ} (hd : 2 ≤ d) :
    (cmFamily d hd).conductor = cmC d := by
  -- The generic theorem needs exactly the gap proved above.
  exact conductor_ofGenerators 14 (by norm_num) (by norm_num) (cmGens d)
    (cmGens_ge hd) (cmMemGens d) (cmC d) (cmC_two hd) (cmC_fourteen d)
    (cmC_pred_not_mem hd)

/-- **Depth in `thm:cmfamily`: `q = 3d+1`.** -/
theorem cmFamily_q {d : ℕ} (hd : 2 ≤ d) : (cmFamily d hd).q = 3 * d + 1 := by
  -- Rewrite the ceiling expression using the proved conductor and multiplicity.
  unfold NS.q
  rw [cmFamily_conductor hd, cmFamily_mult hd]
  -- The numerator is exactly `14*(3d+1) + 13`.
  simp only [cmC]
  omega

/-- **Top-box deficit in `thm:cmfamily`: `ρ = 0`.** -/
theorem cmFamily_rho {d : ℕ} (hd : 2 ≤ d) : (cmFamily d hd).rho = 0 := by
  -- Use `q`, `m`, and `c`; the conductor is exactly `q*m`.
  unfold NS.rho
  rw [cmFamily_q hd, cmFamily_mult hd, cmFamily_conductor hd]
  simp only [cmC]
  omega

/-- The Apéry representative in each residue class modulo `14`.
The default branch is irrelevant; only residues below `14` are used. -/
def cmW (d : ℕ) (r : ℕ) : ℕ :=
  match r with
  | 0 => 0
  | 1 => cmC d + 1
  | 2 => 2 * cmA d
  | 3 => cmA d + cmB d
  | 4 => 2 * cmB d
  | 5 => cmC d + 5
  | 6 => cmC d + 6
  | 7 => cmC d + 7
  | 8 => cmA d
  | 9 => cmB d
  | 10 => cmC d + 10
  | 11 => cmC d + 11
  | 12 => cmC d + 12
  | 13 => cmC d + 13
  | _ => 0

/-- Every displayed Apéry representative belongs to the family. -/
lemma cmW_mem {d : ℕ} (hd : 2 ≤ d) {r : ℕ} (hr : r < 14) :
    cmW d r ∈ cmFamily d hd := by
  -- Split into the fourteen residue classes.
  interval_cases r
  -- Zero is the empty sum of generators.
  · exact Or.inl (InMonoid.zero _)
  -- The classes `1,5,6,7` lie in the tail.
  · exact Or.inr (by simp [cmW])
  -- Residue two is represented by two copies of `A`.
  · apply Or.inl
    refine ⟨[cmA d, cmA d], by simp [cmGens], ?_⟩
    simp [cmW, two_mul]
  -- Residue three is represented by `A+B`.
  · apply Or.inl
    refine ⟨[cmA d, cmB d], by simp [cmGens], ?_⟩
    simp [cmW]
  -- Residue four is represented by two copies of `B`.
  · apply Or.inl
    refine ⟨[cmB d, cmB d], by simp [cmGens], ?_⟩
    simp [cmW, two_mul]
  -- The next three classes lie in the tail.
  · exact Or.inr (by simp [cmW])
  · exact Or.inr (by simp [cmW])
  · exact Or.inr (by simp [cmW])
  -- Residues eight and nine are the large generators themselves.
  · change cmA d ∈ cmFamily d hd
    apply Or.inl
    exact InMonoid.of_mem (by simp [cmGens])
  · change cmB d ∈ cmFamily d hd
    apply Or.inl
    exact InMonoid.of_mem (by simp [cmGens])
  -- The last four classes lie in the tail.
  · exact Or.inr (by simp [cmW])
  · exact Or.inr (by simp [cmW])
  · exact Or.inr (by simp [cmW])
  · exact Or.inr (by simp [cmW])

/-- The displayed representative has the expected residue modulo `14`. -/
lemma cmW_mod {d : ℕ} {r : ℕ} (hr : r < 14) : cmW d r % 14 = r := by
  -- All fourteen residues reduce by direct exact arithmetic.
  interval_cases r <;> simp [cmW, cmA, cmB, cmC, Nat.add_mod, Nat.mul_mod]

/-- A tail member is at least the displayed representative of its residue class. -/
lemma cmW_le_of_tail {d x r : ℕ} (hxc : cmC d ≤ x)
    (hr : r < 14) (hmod : x % 14 = r) : cmW d r ≤ x := by
  -- Write `x=C+k`; divisibility of `C` by `14` then gives `k%14=r`.
  let k := x - cmC d
  have hx_eq : x = cmC d + k := by dsimp [k]; omega
  have hmod' := hmod
  rw [hx_eq] at hmod'
  have hkmod : k % 14 = r := by
    simpa [cmC, Nat.add_mod, Nat.mul_mod] using hmod'
  rw [hx_eq]
  -- The fourteen displayed inequalities are now linear modulo a constant.
  interval_cases r <;> simp [cmW, cmA, cmB, cmC] at * <;>
    (try trivial) <;> omega

/-- A member below the conductor is at least its displayed Apéry representative. -/
lemma cmW_le_of_below {d : ℕ} {hd : 2 ≤ d} {x r : ℕ}
    (hx : x ∈ cmFamily d hd) (hxc : x < cmC d)
    (hr : r < 14) (hmod : x % 14 = r) : cmW d r ≤ x := by
  -- Obtain the three-coefficient representation with at most two large generators.
  obtain ⟨t, a, b, hrepr, hab⟩ := repr_of_mem_lt_cmC hx hxc
  -- Substitute it before invoking Presburger arithmetic on the residue equation.
  rw [hrepr] at hmod ⊢
  have ha : a ≤ 2 := by omega
  have hb : b ≤ 2 := by omega
  -- Enumerate the six large-generator counts and fourteen residues.
  interval_cases r <;> interval_cases a <;> interval_cases b <;>
    simp [cmW, cmA, cmB, cmC] at * <;> (try trivial) <;> omega

/-- Every member is at least the displayed representative of its residue class. -/
lemma cmW_le_of_mem {d : ℕ} {hd : 2 ≤ d} {x r : ℕ}
    (hx : x ∈ cmFamily d hd) (hr : r < 14) (hmod : x % 14 = r) :
    cmW d r ≤ x := by
  -- The preceding two lemmas cover the tail and its complement.
  by_cases hxc : cmC d ≤ x
  · exact cmW_le_of_tail hxc hr hmod
  · exact cmW_le_of_below hx (by omega) hr hmod

/-- Every nonzero displayed Apéry representative is at least `14`. -/
lemma fourteen_le_cmW {d : ℕ} (hd : 2 ≤ d) {r : ℕ} (hr : r < 14) (hr0 : r ≠ 0) :
    14 ≤ cmW d r := by
  -- The zero residue is the only exceptional table entry.
  interval_cases r <;> simp [cmW, cmA, cmB, cmC] at hr0 ⊢ <;>
    (try trivial) <;> omega

/-- The displayed table is an Apéry table in the project's exact sense. -/
theorem cmFamily_aperyTable {d : ℕ} (hd : 2 ≤ d) :
    IsAperyTable (cmFamily d hd) (cmW d) := by
  -- Unfold the table predicate and rewrite the family's multiplicity once.
  unfold IsAperyTable
  simp only [cmFamily_mult hd]
  refine ⟨fun r hr => cmW_mem hd hr, ?_, ?_⟩
  · intro r hr
    exact cmW_mod hr
  · intro r hr
    -- Residue zero is handled by the first disjunct.
    by_cases hr0 : r = 0
    · left
      subst r
      simp [cmW]
    · right
      intro hsub
      -- Subtracting `14` preserves the residue and yields a smaller member.
      have hw14 : 14 ≤ cmW d r := fourteen_le_cmW hd hr hr0
      have hmod : (cmW d r - 14) % 14 = r := by
        have h := Nat.mod_eq_sub_mod hw14
        rw [← h, cmW_mod hr]
      have hle := cmW_le_of_mem hsub hr hmod
      omega

/-- Membership in `S_d` is exactly the Apéry-table inequality. -/
theorem mem_cmFamily_iff_table {d : ℕ} {hd : 2 ≤ d} (x : ℕ) :
    x ∈ cmFamily d hd ↔ cmW d (x % 14) ≤ x := by
  -- Transport the generic membership test along the proved multiplicity.
  have h := mem_iff_table (cmFamily_aperyTable hd) x
  rwa [cmFamily_mult hd] at h

/-- **Left-part cardinality in `thm:cmfamily`: `|L|=10d+3`.** -/
theorem cmFamily_L_card {d : ℕ} (hd : 2 ≤ d) :
    (cmFamily d hd).L.card = 10 * d + 3 := by
  -- Apply the general Apéry-table formula for the cardinality of `L`.
  rw [L_card_eq_table' (cmFamily_aperyTable hd)]
  -- Replace the semigroup invariants by their proved numerical values.
  simp only [cmFamily_mult hd, cmFamily_conductor hd]
  -- Expand the fourteen-term sum and evaluate every division exactly.
  norm_num [Finset.sum_range_succ, cmW, cmA, cmB, cmC]
  omega

/-- **Genus auxiliary formula for `thm:cmfamily`: `g=32d+11`.** -/
theorem cmFamily_genus {d : ℕ} (hd : 2 ≤ d) :
    (cmFamily d hd).genus = 32 * d + 11 := by
  -- The left elements and gaps partition the integers below the conductor.
  have h := BoundedWilf.L_card_add_genus_eq_conductor (cmFamily d hd)
  rw [cmFamily_L_card hd, cmFamily_conductor hd] at h
  simp only [cmC] at h
  omega

/-- The seven candidates for primitive elements of the family. -/
def cmPrimitiveSet (d : ℕ) : Finset ℕ :=
  {14, cmA d, cmB d, cmC d + 1, cmC d + 5, cmC d + 6, cmC d + 7}

/-- Every candidate primitive is a positive member below `C+14`. -/
lemma cmPrimitiveSet_spec {d : ℕ} (hd : 2 ≤ d) {x : ℕ}
    (hx : x ∈ cmPrimitiveSet d) : x ∈ cmFamily d hd ∧ 0 < x ∧ x < cmC d + 14 := by
  -- Unpack the seven displayed candidates.
  simp only [cmPrimitiveSet, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  -- The multiplicity is a generator.
  · refine ⟨Or.inl (InMonoid.of_mem (cmMemGens d)), by norm_num, ?_⟩
    have := cmC_fourteen d
    omega
  -- The two large generators are Apéry entries eight and nine.
  · have h := cmW_mem hd (r := 8) (by norm_num)
    change cmA d ∈ cmFamily d hd at h
    refine ⟨h, by simp [cmA], ?_⟩
    simp only [cmA, cmC]
    omega
  · have h := cmW_mem hd (r := 9) (by norm_num)
    change cmB d ∈ cmFamily d hd at h
    refine ⟨h, by simp [cmB], ?_⟩
    simp only [cmB, cmC]
    omega
  -- The remaining four candidates lie in the tail.
  · have h := cmW_mem hd (r := 1) (by norm_num)
    change cmC d + 1 ∈ cmFamily d hd at h
    exact ⟨h, by omega, by omega⟩
  · have h := cmW_mem hd (r := 5) (by norm_num)
    change cmC d + 5 ∈ cmFamily d hd at h
    exact ⟨h, by omega, by omega⟩
  · have h := cmW_mem hd (r := 6) (by norm_num)
    change cmC d + 6 ∈ cmFamily d hd at h
    exact ⟨h, by omega, by omega⟩
  · have h := cmW_mem hd (r := 7) (by norm_num)
    change cmC d + 7 ∈ cmFamily d hd at h
    exact ⟨h, by omega, by omega⟩

/-- Every displayed candidate is primitive. -/
lemma cmPrimitiveSet_isPrimitive {d : ℕ} (hd : 2 ≤ d) {x : ℕ}
    (hx : x ∈ cmPrimitiveSet d) : (cmFamily d hd).IsPrimitive x := by
  -- Membership, positivity, and the upper bound come from the candidate specification.
  have hxspec := cmPrimitiveSet_spec hd hx
  refine ⟨hxspec.1, hxspec.2.1, ?_⟩
  -- Suppose a candidate splits into two positive semigroup elements.
  intro y z hy hz hypos hzpos heq
  have hy14 := (cmFamily d hd).mult_le hy hypos
  have hz14 := (cmFamily d hd).mult_le hz hzpos
  rw [cmFamily_mult hd] at hy14 hz14
  -- Both summands are below `C`, since the other summand is at least `14`.
  have hyC : y < cmC d := by omega
  have hzC : z < cmC d := by omega
  obtain ⟨ty, ay, cy, hyrepr, hacy⟩ := repr_of_mem_lt_cmC hy hyC
  obtain ⟨tz, az, cz, hzrepr, habz⟩ := repr_of_mem_lt_cmC hz hzC
  -- Substitute both representations into the hypothetical decomposition.
  rw [hyrepr, hzrepr] at heq
  -- Only the seven candidate values and six coefficient pairs per summand remain.
  simp only [cmPrimitiveSet, Finset.mem_insert, Finset.mem_singleton] at hx
  have hay : ay ≤ 2 := by omega
  have hcy : cy ≤ 2 := by omega
  have haz : az ≤ 2 := by omega
  have hcz : cz ≤ 2 := by omega
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    interval_cases ay <;> interval_cases cy <;> interval_cases az <;> interval_cases cz <;>
    simp [cmA, cmB, cmC] at heq <;> omega

/-- A primitive element below the conductor is one of the three input generators. -/
lemma cm_primitive_below {d : ℕ} {hd : 2 ≤ d} {x : ℕ}
    (hx : (cmFamily d hd).IsPrimitive x) (hxc : x < cmC d) :
    x = 14 ∨ x = cmA d ∨ x = cmB d := by
  -- The tail cannot occur below `C`, so use a generator-list representation.
  rcases (mem_cmFamily.mp hx.1) with ⟨l, hl, hsum⟩ | htail
  · cases l with
    | nil =>
        -- The empty sum is zero, contradicting primitivity.
        simp at hsum
        have := hx.2.1
        omega
    | cons g t =>
        cases t with
        | nil =>
            -- A one-term list is exactly one of the three displayed generators.
            have hg := hl g (by simp)
            simp at hsum
            have hxg : x = g := by omega
            subst x
            simpa [cmGens] using hg
        | cons b u =>
            -- A list of length at least two gives a forbidden nontrivial decomposition.
            exfalso
            apply hx.2.2 g (b :: u).sum
            · exact Or.inl (InMonoid.of_mem (hl g (by simp)))
            · apply Or.inl
              refine ⟨b :: u, ?_, rfl⟩
              intro z hz
              exact hl z (by simp [hz])
            · have hg := cmGens_ge hd g (hl g (by simp))
              omega
            · have hb := cmGens_ge hd b (hl b (by simp))
              simp only [List.sum_cons]
              omega
            · simp only [List.sum_cons] at hsum ⊢
              omega
  · omega

/-- **The full primitive set in `thm:cmfamily`.** -/
theorem cmFamily_primitives {d : ℕ} (hd : 2 ≤ d) :
    (cmFamily d hd).primitives = cmPrimitiveSet d := by
  -- Prove the two inclusions separately.
  apply Finset.Subset.antisymm
  · intro x hxmem
    have hx := (cmFamily d hd).mem_primitives.mp hxmem
    -- Every primitive lies below `C+14`.
    have hlt := (cmFamily d hd).primitive_lt_conductor_add_mult hx
    rw [cmFamily_conductor hd, cmFamily_mult hd] at hlt
    by_cases hxc : x < cmC d
    · -- Below `C`, the preceding lemma gives the three input generators.
      rcases cm_primitive_below hx hxc with rfl | rfl | rfl <;>
        simp [cmPrimitiveSet]
    · -- In `[C,C+14)`, write `x=C+j` and inspect the fourteen offsets.
      have hCx : cmC d ≤ x := by omega
      let j := x - cmC d
      have hxj : x = cmC d + j := by dsimp [j]; omega
      have hj : j < 14 := by dsimp [j]; omega
      -- Frequently used memberships and positivity facts for the ten decompositions.
      have h14 : 14 ∈ cmFamily d hd := Or.inl (InMonoid.of_mem (cmMemGens d))
      have hA : cmA d ∈ cmFamily d hd := by
        have h := cmW_mem hd (r := 8) (by norm_num)
        exact h
      have hB : cmB d ∈ cmFamily d hd := by
        have h := cmW_mem hd (r := 9) (by norm_num)
        exact h
      have h2A : 2 * cmA d ∈ cmFamily d hd := by
        have h := cmW_mem hd (r := 2) (by norm_num)
        exact h
      have h2B : 2 * cmB d ∈ cmFamily d hd := by
        have h := cmW_mem hd (r := 4) (by norm_num)
        exact h
      have hAB : cmA d + cmB d ∈ cmFamily d hd := by
        have h := cmW_mem hd (r := 3) (by norm_num)
        exact h
      have hmul : ∀ k : ℕ, 14 * k ∈ cmFamily d hd := by
        intro k
        have h := (cmFamily d hd).mul_mult_mem k
        rw [cmFamily_mult hd] at h
        simpa [Nat.mul_comm] using h
      have hApos : 0 < cmA d := by simp [cmA]
      have hBpos : 0 < cmB d := by simp [cmB]
      have h2Apos : 0 < 2 * cmA d := by omega
      have h2Bpos : 0 < 2 * cmB d := by omega
      have hABpos : 0 < cmA d + cmB d := by omega
      rw [hxj] at hx ⊢
      interval_cases j
      -- `C` decomposes as `14 + 14*(3d)`.
      · exfalso
        exact hx.2.2 14 (14 * (3 * d)) h14 (hmul _) (by norm_num)
          (by positivity) (by simp only [cmC]; ring)
      -- The four primitive tail classes are accepted immediately.
      · simp [cmPrimitiveSet]
      -- `C+2 = 2A + 14d`.
      · exfalso
        exact hx.2.2 (2 * cmA d) (14 * d) h2A (hmul _) h2Apos
          (by positivity) (by simp only [cmC, cmA]; ring)
      -- `C+3 = (A+B) + 14d`.
      · exfalso
        exact hx.2.2 (cmA d + cmB d) (14 * d) hAB (hmul _) hABpos
          (by positivity) (by simp only [cmC, cmA, cmB]; ring)
      -- `C+4 = 2B + 14d`.
      · exfalso
        exact hx.2.2 (2 * cmB d) (14 * d) h2B (hmul _) h2Bpos
          (by positivity) (by simp only [cmC, cmB]; ring)
      · simp [cmPrimitiveSet]
      · simp [cmPrimitiveSet]
      · simp [cmPrimitiveSet]
      -- `C+8 = A + 14*(2d+1)`.
      · exfalso
        exact hx.2.2 (cmA d) (14 * (2 * d + 1)) hA (hmul _) hApos
          (by positivity) (by simp only [cmC, cmA]; ring)
      -- `C+9 = B + 14*(2d+1)`.
      · exfalso
        exact hx.2.2 (cmB d) (14 * (2 * d + 1)) hB (hmul _) hBpos
          (by positivity) (by simp only [cmC, cmB]; ring)
      -- `C+10 = A + 2A`.
      · exfalso
        exact hx.2.2 (cmA d) (2 * cmA d) hA h2A hApos h2Apos
          (by simp only [cmC, cmA]; ring)
      -- `C+11 = A + (A+B)`.
      · exfalso
        exact hx.2.2 (cmA d) (cmA d + cmB d) hA hAB hApos hABpos
          (by simp only [cmC, cmA, cmB]; ring)
      -- `C+12 = B + (A+B)`.
      · exfalso
        exact hx.2.2 (cmB d) (cmA d + cmB d) hB hAB hBpos hABpos
          (by simp only [cmC, cmA, cmB]; ring)
      -- `C+13 = B + 2B`.
      · exfalso
        exact hx.2.2 (cmB d) (2 * cmB d) hB h2B hBpos h2Bpos
          (by simp only [cmC, cmB]; ring)
  · intro x hx
    exact (cmFamily d hd).mem_primitives.mpr (cmPrimitiveSet_isPrimitive hd hx)

/-- **Left-primitive set: exactly `14,A,B`.** -/
theorem cmFamily_Pleft {d : ℕ} (hd : 2 ≤ d) :
    (cmFamily d hd).Pleft = {14, cmA d, cmB d} := by
  -- Filter the seven primitives by the conductor inequality.
  ext x
  rw [NS.mem_Pleft, cmFamily_primitives hd, cmFamily_conductor hd]
  simp only [cmPrimitiveSet, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hx, hxc⟩
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp
    · simp
    · simp
    all_goals simp only [cmC] at hxc <;> omega
  · intro hx
    rcases hx with rfl | rfl | rfl
    · refine ⟨by simp, ?_⟩
      have hC := cmC_fourteen d
      simp only [cmC] at hC ⊢
      omega
    · refine ⟨by simp, ?_⟩
      simp only [cmA, cmC]
      omega
    · refine ⟨by simp, ?_⟩
      simp only [cmB, cmC]
      omega

/-- **The four primitives in the top level.** -/
theorem cmFamily_Plevel_q {d : ℕ} (hd : 2 ≤ d) :
    (cmFamily d hd).Plevel (cmFamily d hd).q =
      {cmC d + 1, cmC d + 5, cmC d + 6, cmC d + 7} := by
  -- Use the standard characterization of the top interval `[C,C+14)`.
  ext x
  rw [NS.mem_Plevel, NS.inLevel_q_iff, cmFamily_conductor hd, cmFamily_mult hd,
    cmFamily_primitives hd]
  simp only [cmPrimitiveSet, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hxS, ⟨hCx, hxlt⟩, hx⟩
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    -- The three generators below `C` contradict the lower bound.
    · have hA := cmC_fourteen d
      simp only [cmC] at hA hCx
      omega
    · simp only [cmA, cmC] at hCx
      omega
    · simp only [cmB, cmC] at hCx
      omega
    · simp
    · simp
    · simp
    · simp
  · intro hx
    rcases hx with rfl | rfl | rfl | rfl
    -- Each displayed tail primitive lies in the required interval.
    · exact ⟨cmPrimitiveSet_spec hd (by simp [cmPrimitiveSet]) |>.1,
        ⟨by omega, by omega⟩, by simp [cmPrimitiveSet]⟩
    · exact ⟨cmPrimitiveSet_spec hd (by simp [cmPrimitiveSet]) |>.1,
        ⟨by omega, by omega⟩, by simp [cmPrimitiveSet]⟩
    · exact ⟨cmPrimitiveSet_spec hd (by simp [cmPrimitiveSet]) |>.1,
        ⟨by omega, by omega⟩, by simp [cmPrimitiveSet]⟩
    · exact ⟨cmPrimitiveSet_spec hd (by simp [cmPrimitiveSet]) |>.1,
        ⟨by omega, by omega⟩, by simp [cmPrimitiveSet]⟩

/-- **Embedding dimension and left-primitive count in `thm:cmfamily`.** -/
theorem cmFamily_embeddingDim_and_n {d : ℕ} (hd : 2 ≤ d) :
    (cmFamily d hd).embeddingDim = 7 ∧ (cmFamily d hd).Pleft.card = 3 := by
  -- The two displayed finite sets have three and four elements respectively.
  have hP : (cmFamily d hd).Pleft.card = 3 := by
    rw [cmFamily_Pleft hd]
    -- Distinctness follows from the arithmetic of the generators.
    have hA : 14 ≠ cmA d := by simp [cmA]; omega
    have hB : 14 ≠ cmB d := by simp [cmB]; omega
    have hAB : cmA d ≠ cmB d := by simp [cmA, cmB]
    simp [Finset.card_insert_of_notMem, hA, hB, hAB]
  have hp : (cmFamily d hd).p (cmFamily d hd).q = 4 := by
    unfold NS.p
    rw [cmFamily_Plevel_q hd]
    -- The four tail values are pairwise distinct.
    simp only [cmC]
    norm_num [Finset.card_insert_of_notMem]
  -- Use the project's decomposition `e=|P∩L|+p_q`.
  refine ⟨?_, hP⟩
  rw [(cmFamily d hd).embeddingDim_eq_Pleft_add_pq, hP, hp]

/-- **Top decomposable count in `thm:cmfamily`: `d_q=10`.** -/
theorem cmFamily_dq {d : ℕ} (hd : 2 ≤ d) : (cmFamily d hd).dq = 10 := by
  -- Compute `p_q=4` from the explicit top primitive set and use `p_q+d_q=14`.
  have hp : (cmFamily d hd).p (cmFamily d hd).q = 4 := by
    unfold NS.p
    rw [cmFamily_Plevel_q hd]
    simp only [cmC]
    norm_num [Finset.card_insert_of_notMem]
  have h := (cmFamily d hd).p_q_add_dq
  rw [hp, cmFamily_mult hd] at h
  omega

/-- Every displayed Apéry representative belongs to the project's Apéry finset. -/
lemma cmW_apery {d : ℕ} (hd : 2 ≤ d) {r : ℕ} (hr : r < 14) :
    cmW d r ∈ (cmFamily d hd).apery := by
  -- Combine membership and minimality from the Apéry-table certificate.
  rw [NS.mem_apery]
  refine ⟨cmW_mem hd hr, ?_⟩
  have ht := cmFamily_aperyTable hd
  have hr' : r < (cmFamily d hd).mult := by rwa [cmFamily_mult hd]
  exact ht.2.2 r hr'

/-- Every nonzero displayed Apéry representative belongs to `Q(S)`. -/
lemma cmW_mem_Q {d : ℕ} (hd : 2 ≤ d) {r : ℕ} (hr : r < 14) (hr0 : r ≠ 0) :
    cmW d r ∈ (cmFamily d hd).Q := by
  -- The lower bound `14≤w_r` excludes zero.
  apply NS.mem_Q.mpr
  refine ⟨cmW_apery hd hr, ?_⟩
  have := fourteen_le_cmW hd hr hr0
  omega

/-- A strict Apéry relation with a semigroup-element difference witnesses nonmaximality. -/
lemma cmW_nonmax_of_diff {d : ℕ} {hd : 2 ≤ d} {r s u : ℕ}
    (hs : s < 14) (hs0 : s ≠ 0) (hlt : cmW d r < cmW d s)
    (hdiff : cmW d s - cmW d r = u) (hu : u ∈ cmFamily d hd) :
    (cmFamily d hd).IsNonMaximalQ (cmW d r) := by
  -- Package the target, strict inequality, and difference in the required form.
  refine ⟨cmW d s, cmW_mem_Q hd hs hs0, hlt, ?_⟩
  rwa [hdiff]

/-- The eight maximal Apéry candidates. -/
def cmMaximalSet (d : ℕ) : Finset ℕ :=
  {cmC d + 1, cmC d + 5, cmC d + 6, cmC d + 7,
    cmC d + 10, cmC d + 11, cmC d + 12, cmC d + 13}

/-- A tail residue from the distinguished eight gives a maximal Apéry element. -/
lemma cmW_tail_maximal {d : ℕ} (hd : 2 ≤ d) {r : ℕ} (hr : r < 14)
    (hr0 : r ≠ 0)
    (hrgood : r = 1 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨
      r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13) :
    cmW d r ∈ (cmFamily d hd).maximalQ := by
  -- First put the displayed element into `Q`.
  rw [NS.maximalQ]
  apply Finset.mem_filter.mpr
  refine ⟨cmW_mem_Q hd hr hr0, ?_⟩
  -- Suppose a strictly larger Apéry element differs by a semigroup element.
  rintro ⟨z, hzQ, hxz, hzmem⟩
  have hzAp := (NS.mem_Q.mp hzQ).1
  rw [apery_eq_image (cmFamily_aperyTable hd)] at hzAp
  rcases Finset.mem_image.mp hzAp with ⟨s, hs, rfl⟩
  simp only [Finset.mem_range, cmFamily_mult hd] at hs
  -- The positive difference must be at least the multiplicity `14`.
  have hdiffpos : 0 < cmW d s - cmW d r := by omega
  have h14 := (cmFamily d hd).mult_le hzmem hdiffpos
  rw [cmFamily_mult hd] at h14
  -- All eight source entries and all possible larger targets are covered by exact arithmetic.
  rcases hrgood with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    interval_cases s <;> simp [cmW, cmA, cmB, cmC] at * <;> omega

/-- **The maximal Apéry set, hence the pseudo-Frobenius count.** -/
theorem cmFamily_maximalQ {d : ℕ} (hd : 2 ≤ d) :
    (cmFamily d hd).maximalQ = cmMaximalSet d := by
  -- Expand maximality and prove both inclusions.
  apply Finset.Subset.antisymm
  · intro x hx
    rw [NS.maximalQ] at hx
    have hxQ := (Finset.mem_filter.mp hx).1
    have hxnon := (Finset.mem_filter.mp hx).2
    have hxAp := (NS.mem_Q.mp hxQ).1
    rw [apery_eq_image (cmFamily_aperyTable hd)] at hxAp
    rcases Finset.mem_image.mp hxAp with ⟨r, hr, rfl⟩
    simp only [Finset.mem_range, cmFamily_mult hd] at hr
    -- Prepare the two large-generator memberships used by the six nonmaximal classes.
    have hA : cmA d ∈ cmFamily d hd := by
      have h := cmW_mem hd (r := 8) (by norm_num)
      exact h
    have h2A : 2 * cmA d ∈ cmFamily d hd := by
      have h := cmW_mem hd (r := 2) (by norm_num)
      exact h
    interval_cases r
    -- Zero is not in `Q`.
    · have h0 := (NS.mem_Q.mp hxQ).2
      simp [cmW] at h0
    -- The eight good residues are exactly the displayed maximal candidates.
    · simp [cmW, cmMaximalSet]
    -- `w_2 < w_10`, with difference `A`.
    · exfalso
      apply hxnon
      exact cmW_nonmax_of_diff (s := 10) (u := cmA d) (by norm_num) (by norm_num)
        (by simp only [cmW, cmA, cmB, cmC]; omega)
        (by simp only [cmW, cmA, cmB, cmC]; omega) hA
    -- `w_3 < w_11`, with difference `A`.
    · exfalso
      apply hxnon
      exact cmW_nonmax_of_diff (s := 11) (u := cmA d) (by norm_num) (by norm_num)
        (by simp only [cmW, cmA, cmB, cmC]; omega)
        (by simp only [cmW, cmA, cmB, cmC]; omega) hA
    -- `w_4 < w_12`, with difference `A`.
    · exfalso
      apply hxnon
      exact cmW_nonmax_of_diff (s := 12) (u := cmA d) (by norm_num) (by norm_num)
        (by simp only [cmW, cmA, cmB, cmC]; omega)
        (by simp only [cmW, cmA, cmB, cmC]; omega) hA
    · simp [cmW, cmMaximalSet]
    · simp [cmW, cmMaximalSet]
    · simp [cmW, cmMaximalSet]
    -- `w_8 < w_10`, with difference `2A`.
    · exfalso
      apply hxnon
      exact cmW_nonmax_of_diff (s := 10) (u := 2 * cmA d) (by norm_num) (by norm_num)
        (by simp only [cmW, cmA, cmB, cmC]; omega)
        (by simp only [cmW, cmA, cmB, cmC]; omega) h2A
    -- `w_9 < w_11`, with difference `2A`.
    · exfalso
      apply hxnon
      exact cmW_nonmax_of_diff (s := 11) (u := 2 * cmA d) (by norm_num) (by norm_num)
        (by simp only [cmW, cmA, cmB, cmC]; omega)
        (by simp only [cmW, cmA, cmB, cmC]; omega) h2A
    · simp [cmW, cmMaximalSet]
    · simp [cmW, cmMaximalSet]
    · simp [cmW, cmMaximalSet]
    · simp [cmW, cmMaximalSet]
  · intro x hx
    -- Unpack the eight candidates and invoke the preceding maximality lemma.
    simp only [cmMaximalSet, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cmW_tail_maximal hd (r := 1) (by norm_num) (by norm_num) (by simp)
    · exact cmW_tail_maximal hd (r := 5) (by norm_num) (by norm_num) (by simp)
    · exact cmW_tail_maximal hd (r := 6) (by norm_num) (by norm_num) (by simp)
    · exact cmW_tail_maximal hd (r := 7) (by norm_num) (by norm_num) (by simp)
    · exact cmW_tail_maximal hd (r := 10) (by norm_num) (by norm_num) (by simp)
    · exact cmW_tail_maximal hd (r := 11) (by norm_num) (by norm_num) (by simp)
    · exact cmW_tail_maximal hd (r := 12) (by norm_num) (by norm_num) (by simp)
    · exact cmW_tail_maximal hd (r := 13) (by norm_num) (by norm_num) (by simp)

/-- **Type in `thm:cmfamily`: `t=8`.** -/
theorem cmFamily_type {d : ℕ} (hd : 2 ≤ d) :
    Paper16.type (cmFamily d hd) = 8 := by
  -- Transport the cardinality of the explicit eight-element maximal Apéry set.
  rw [← Paper16.card_maximalQ_eq_type, cmFamily_maximalQ hd]
  simp only [cmMaximalSet, cmC]
  norm_num [Finset.card_insert_of_notMem]

/-- **Wilf constants in `thm:cmfamily`: `W₀=-1` and `W=28d+7`.** -/
theorem cmFamily_W0_W {d : ℕ} (hd : 2 ≤ d) :
    (cmFamily d hd).W0 = -1 ∧ (cmFamily d hd).W = 28 * (d : ℤ) + 7 := by
  -- Substitute all previously proved numerical invariants into the definitions.
  have he_n := cmFamily_embeddingDim_and_n hd
  constructor
  · unfold NS.W0
    rw [he_n.2, cmFamily_L_card hd, cmFamily_q hd, cmFamily_dq hd, cmFamily_rho hd]
    push_cast
    ring
  · unfold NS.W
    rw [he_n.1, cmFamily_L_card hd, cmFamily_conductor hd]
    simp only [cmC]
    push_cast
    ring

/-- **All numerical conclusions of `thm:cmfamily`.** -/
theorem thm_cmfamily {d : ℕ} (hd : 2 ≤ d) :
    (cmFamily d hd).mult = 14 ∧
    (cmFamily d hd).conductor = 42 * d + 14 ∧
    (cmFamily d hd).q = 3 * d + 1 ∧
    (cmFamily d hd).rho = 0 ∧
    (cmFamily d hd).embeddingDim = 7 ∧
    (cmFamily d hd).Pleft.card = 3 ∧
    (cmFamily d hd).L.card = 10 * d + 3 ∧
    (cmFamily d hd).dq = 10 ∧
    Paper16.type (cmFamily d hd) = 8 ∧
    (cmFamily d hd).W0 = -1 ∧
    (cmFamily d hd).W = 28 * (d : ℤ) + 7 := by
  -- Assemble the individually proved components; `42d+14` is definitionally `C`.
  have he_n := cmFamily_embeddingDim_and_n hd
  have hW := cmFamily_W0_W hd
  refine ⟨cmFamily_mult hd, ?_, cmFamily_q hd, cmFamily_rho hd,
    he_n.1, he_n.2, cmFamily_L_card hd, cmFamily_dq hd,
    cmFamily_type hd, hW.1, hW.2⟩
  rw [cmFamily_conductor hd]
  simp only [cmC]
  ring

open Section5

/-- `cmHasFactorization S s k` says that `s` is a sum of exactly `k`
primitive elements of `S`; repetition and order of the summands are allowed. -/
def cmHasFactorization (S : NS) (s k : ℕ) : Prop :=
  s ∈ sumExact S.primitives k

/-- Every primitive element is at least the multiplicity. -/
lemma cm_primitive_ge_mult {S : NS} {a : ℕ} (ha : a ∈ S.primitives) :
    S.mult ≤ a := by
  -- Unpack primitivity and apply minimality of the multiplicity.
  exact S.mult_le ((S.mem_primitives).1 ha).1 ((S.mem_primitives).1 ha).2.1

/-- Every exact primitive factorization of length `k` has sum at least `k*m`. -/
lemma cm_factorization_ge {S : NS} {s k : ℕ} (h : cmHasFactorization S s k) :
    k * S.mult ≤ s := by
  -- Apply the general exact-sum lower bound to the primitive generators.
  exact sumExact_ge (fun _ ha => cm_primitive_ge_mult ha) h

/-- Every exact primitive factorization lies in the semigroup. -/
lemma cm_mem_of_factorization {S : NS} {s k : ℕ} (h : cmHasFactorization S s k) :
    s ∈ S := by
  -- Each primitive belongs to `S`, and `S` is closed under addition.
  exact sumExact_subset_of_subset
    (fun _ ha => ((S.mem_primitives).1 ha).1) h

/-- `cmOrd S s` is the greatest length of a primitive factorization of `s`.
The finite search bound `s/m` is valid because every summand is at least `m`.
For an element outside `S`, the value is the conventional default `0`. -/
noncomputable def cmOrd (S : NS) (s : ℕ) : ℕ :=
  Nat.findGreatest (cmHasFactorization S s) (s / S.mult)

/-- A factorization of any length bounded by `s/m` gives a lower bound on `cmOrd`. -/
lemma cm_le_ord_of_factorization {S : NS} {s k : ℕ}
    (h : cmHasFactorization S s k) : k ≤ cmOrd S s := by
  -- Bound the proposed length by the finite search interval.
  have hk : k ≤ s / S.mult :=
    (Nat.le_div_iff_mul_le S.mult_pos).2
      (by simpa [Nat.mul_comm] using cm_factorization_ge h)
  -- `findGreatest` dominates every feasible length in that interval.
  exact Nat.le_findGreatest hk h

/-- The defining upper bound for the factorization order. -/
lemma cmOrd_le (S : NS) (s : ℕ) : cmOrd S s ≤ s / S.mult := by
  -- This is the generic upper bound of `Nat.findGreatest`.
  exact Nat.findGreatest_le _

/-- For an element of `S`, the maximum is attained by an actual factorization. -/
lemma cmOrd_spec {S : NS} {s : ℕ} (hs : s ∈ S) :
    cmHasFactorization S s (cmOrd S s) := by
  -- Choose a primitive factorization supplied by the existing Section 5 API.
  obtain ⟨l, hl, hsum⟩ := exists_list_primitives S hs
  -- Convert its primitive proof to membership in the primitive finset.
  have hlP : ∀ a ∈ l, a ∈ S.primitives :=
    fun a ha => (S.mem_primitives).2 (hl a ha)
  -- Regard the list as an exact factorization of length `l.length`.
  have hfac : cmHasFactorization S s l.length := by
    rw [← hsum]
    exact list_sum_mem_sumExact hlP
  -- Its length is a feasible point in the finite search interval.
  have hlen : l.length ≤ s / S.mult :=
    (Nat.le_div_iff_mul_le S.mult_pos).2
      (by simpa [Nat.mul_comm] using cm_factorization_ge hfac)
  -- Maximality at a feasible point implies realization at the maximum.
  exact Nat.findGreatest_spec hlen hfac

/-- The order of every semigroup element satisfies `ord(s)*m ≤ s`. -/
lemma cmOrd_mul_mult_le {S : NS} {s : ℕ} (hs : s ∈ S) :
    cmOrd S s * S.mult ≤ s := by
  -- Apply the exact-sum lower bound to a maximizing factorization.
  exact cm_factorization_ge (cmOrd_spec hs)

/-- An exact factorization of length at least two is never primitive. -/
lemma cm_not_primitive_of_factorization {S : NS} {s k : ℕ}
    (hk : 2 ≤ k) (h : cmHasFactorization S s k) : ¬ S.IsPrimitive s := by
  -- Split off the last factor from the exact factorization.
  intro hs
  unfold cmHasFactorization at h
  rw [show k = (k - 1) + 1 by omega, mem_sumExact_succ] at h
  obtain ⟨y, hy, a, ha, hsum⟩ := h
  -- The remaining sum belongs to `S`.
  have hyS : y ∈ S := cm_mem_of_factorization hy
  -- The remaining sum is positive because it has positive length.
  have hyge : (k - 1) * S.mult ≤ y := cm_factorization_ge hy
  have hypos : 0 < y := by
    have hm := S.mult_pos
    have hprod : 0 < (k - 1) * S.mult := Nat.mul_pos (by omega) hm
    omega
  -- This contradicts primitivity of `s = y + a`.
  exact hs.2.2 y a hyS ((S.mem_primitives).1 ha).1 hypos
    ((S.mem_primitives).1 ha).2.1 hsum.symm

/-- A primitive element has factorization order exactly one. -/
lemma cmOrd_of_primitive {S : NS} {s : ℕ} (hs : s ∈ S.primitives) :
    cmOrd S s = 1 := by
  -- The singleton factorization gives the lower bound.
  have hone : cmHasFactorization S s 1 := mem_sumExact_one.mpr hs
  have hlo : 1 ≤ cmOrd S s := cm_le_ord_of_factorization hone
  -- A value at least two would contradict primitivity.
  have hhi : cmOrd S s < 2 := by
    by_contra hnot
    exact cm_not_primitive_of_factorization (by omega)
      (cmOrd_spec ((S.mem_primitives).1 hs).1) ((S.mem_primitives).1 hs)
  omega

/-- Among semigroup elements, order one characterizes primitivity. -/
lemma cmOrd_eq_one_iff {S : NS} {s : ℕ} (hs : s ∈ S) :
    cmOrd S s = 1 ↔ s ∈ S.primitives := by
  constructor
  · -- A maximizing factorization of length one is just a primitive element.
    intro hord
    have hfac := cmOrd_spec hs
    unfold cmHasFactorization at hfac
    rw [hord, mem_sumExact_one] at hfac
    exact hfac
  · -- The forward computation was proved above.
    exact cmOrd_of_primitive

/-- The empty factorization is the unique maximal factorization of zero. -/
lemma cmOrd_zero (S : NS) : cmOrd S 0 = 0 := by
  -- A maximizing factorization would have nonnegative length times `m` at most zero.
  have hge := cmOrd_mul_mult_le (S := S) (s := 0) S.zero_mem
  have hm := S.mult_pos
  -- Positivity of `m` forces the length to vanish.
  have hzero : cmOrd S 0 * S.mult = 0 := Nat.eq_zero_of_le_zero hge
  exact (Nat.mul_eq_zero.mp hzero).resolve_right (Nat.ne_of_gt hm)

/-- Outside the semigroup there are no primitive factorizations, so the order is zero. -/
lemma cmOrd_of_not_mem {S : NS} {s : ℕ} (hs : s ∉ S) : cmOrd S s = 0 := by
  -- Rule out every positive feasible length in the search interval.
  apply Nat.findGreatest_eq_zero_iff.mpr
  intro k hk _ hfac
  -- Such a factorization would prove `s ∈ S`.
  exact hs (cm_mem_of_factorization hfac)

/-- Factorization order is superadditive on semigroup elements. -/
lemma cmOrd_add_le {S : NS} {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S) :
    cmOrd S a + cmOrd S b ≤ cmOrd S (a + b) := by
  -- Concatenate maximizing exact factorizations of the two summands.
  have hfac : cmHasFactorization S (a + b) (cmOrd S a + cmOrd S b) :=
    sumExact_add_mem (cmOrd_spec ha) (cmOrd_spec hb)
  -- Maximality of the order of the sum finishes the proof.
  exact cm_le_ord_of_factorization hfac

/-- Adding the multiplicity increases the available factorization length by at least one. -/
lemma cmOrd_add_mult {S : NS} {s : ℕ} (hs : s ∈ S) :
    cmOrd S s + 1 ≤ cmOrd S (s + S.mult) := by
  -- The multiplicity is primitive, so it supplies a one-block factorization.
  have hmP : S.mult ∈ S.primitives := (S.mem_primitives).2 S.isPrimitive_mult
  have hcm : cmOrd S S.mult = 1 := cmOrd_of_primitive hmP
  -- Apply superadditivity and rewrite the order of the multiplicity.
  have hadd := cmOrd_add_le hs S.mult_mem
  rw [hcm] at hadd
  exact hadd


/-- The residue deficit from `lem:cmdeficit`, valued in `ℤ`.
The default branch is irrelevant outside residues `0,…,13`. -/
def cmDelta (d : ℕ) (r : ℕ) : ℤ :=
  match r with
  | 0 => 0
  | 1 | 5 | 6 | 7 => 3 * (d : ℤ)
  | 2 | 3 | 4 => 2 * (d : ℤ) - 1
  | 8 | 9 => (d : ℤ) - 1
  | 10 | 11 | 12 | 13 => 3 * (d : ℤ) - 2
  | _ => 0

/-- The integer-valued function `f(x)=⌊x/14⌋-δ_(x mod 14)`. -/
def cmF (d : ℕ) (x : ℕ) : ℤ :=
  ((x / 14 : ℕ) : ℤ) - cmDelta d (x % 14)

/-- **`lem:cmdeficit`: superadditivity of the integer-valued deficit function.** -/
theorem lem_cmdeficit (d : ℕ) (hd : 2 ≤ d) (x y : ℕ) :
    cmF d x + cmF d y ≤ cmF d (x + y) := by
  -- Expand `f` and reduce the sum residue to the two input residues.
  unfold cmF
  rw [Nat.add_mod]
  let r := x % 14
  let s := y % 14
  change cmF d x + cmF d y ≤
    (((x + y) / 14 : ℕ) : ℤ) - cmDelta d ((r + s) % 14)
  -- Keep the division-with-remainder equations for the quotient comparison.
  have hx := Nat.div_add_mod x 14
  have hy := Nat.div_add_mod y 14
  have hxy := Nat.div_add_mod (x + y) 14
  have hr : r < 14 := by exact Nat.mod_lt _ (by norm_num)
  have hs : s < 14 := by exact Nat.mod_lt _ (by norm_num)
  -- Restore the unfolded input functions with the abbreviated residue names.
  change (((x / 14 : ℕ) : ℤ) - cmDelta d r) +
      (((y / 14 : ℕ) : ℤ) - cmDelta d s) ≤ _
  -- Record the exact carry formula before the finite residue enumeration.
  have hquotNat : (x + y) / 14 = x / 14 + y / 14 + (r + s) / 14 := by
    dsimp [r, s]
    omega
  have hquot : (((x + y) / 14 : ℕ) : ℤ) =
      ((x / 14 : ℕ) : ℤ) + ((y / 14 : ℕ) : ℤ) +
        (((r + s) / 14 : ℕ) : ℤ) := by
    exact_mod_cast hquotNat
  -- The 196 ordered residue pairs form the paper's exact finite table.
  interval_cases r <;> interval_cases s <;>
    simp [cmDelta] at * <;> omega

/-- Every primitive element of `S_d` has deficit-function value one. -/
lemma cmF_of_primitive {d : ℕ} (hd : 2 ≤ d) {p : ℕ}
    (hp : p ∈ (cmFamily d hd).primitives) : cmF d p = 1 := by
  -- Rewrite the primitive set and evaluate each of its seven elements exactly.
  rw [cmFamily_primitives hd] at hp
  simp only [cmPrimitiveSet, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [cmF, cmDelta, cmA, cmB, cmC] at * <;> omega

/-- The deficit function bounds the length of every exact primitive factorization. -/
lemma cmF_of_factorization {d : ℕ} (hd : 2 ≤ d) {s k : ℕ}
    (hfac : cmHasFactorization (cmFamily d hd) s k) : (k : ℤ) ≤ cmF d s := by
  -- Induct on the exact factorization length.
  unfold cmHasFactorization at hfac
  induction k generalizing s with
  | zero =>
      -- The empty sum is zero, and `f(0)=0`.
      rw [mem_sumExact_zero] at hfac
      subst s
      simp [cmF, cmDelta]
  | succ k ih =>
      -- Split off the last primitive factor.
      rw [mem_sumExact_succ] at hfac
      rcases hfac with ⟨y, hy, p, hp, rfl⟩
      have hrec := ih hy
      have hpF := cmF_of_primitive hd hp
      have hsuper := lem_cmdeficit d hd y p
      -- Add the induction inequality and `f(p)=1`, then use superadditivity.
      rw [hpF] at hsuper
      push_cast
      linarith

/-- In particular, the maximum factorization length is bounded by `f`. -/
lemma cmOrd_cast_le_cmF {d : ℕ} (hd : 2 ≤ d) {s : ℕ}
    (hs : s ∈ cmFamily d hd) : (cmOrd (cmFamily d hd) s : ℤ) ≤ cmF d s := by
  -- Apply the preceding bound to a maximizing factorization.
  exact cmF_of_factorization hd (cmOrd_spec hs)

/-- The order of each displayed Apéry representative. -/
def cmBaseOrder (r : ℕ) : ℕ :=
  match r with
  | 0 => 0
  | 2 | 3 | 4 => 2
  | 10 | 11 | 12 | 13 => 3
  | 1 | 5 | 6 | 7 | 8 | 9 => 1
  | _ => 0

/-- Convert a list of candidate primitives into an exact factorization. -/
lemma cmFactorization_list {d : ℕ} (hd : 2 ≤ d) {l : List ℕ}
    (hl : ∀ a ∈ l, a ∈ cmPrimitiveSet d) :
    cmHasFactorization (cmFamily d hd) l.sum l.length := by
  -- The candidate set is the full primitive set by the earlier theorem.
  unfold cmHasFactorization
  rw [cmFamily_primitives hd]
  exact list_sum_mem_sumExact hl

/-- Each displayed Apéry representative has a factorization of its prescribed order. -/
lemma cmBaseFactorization {d : ℕ} (hd : 2 ≤ d) {r : ℕ} (hr : r < 14) :
    cmHasFactorization (cmFamily d hd) (cmW d r) (cmBaseOrder r) := by
  -- Enumerate the residues and supply an explicit primitive list.
  interval_cases r
  · convert (cmFactorization_list (d := d) hd (l := []) (by simp)) using 1 <;>
      simp [cmW, cmBaseOrder]
  · convert (cmFactorization_list (d := d) hd (l := [cmC d + 1])
      (by simp [cmPrimitiveSet])) using 1 <;> simp [cmW, cmBaseOrder]
  · convert (cmFactorization_list (d := d) hd (l := [cmA d, cmA d])
      (by simp [cmPrimitiveSet])) using 1 <;> simp [cmW, cmBaseOrder] <;> ring
  · convert (cmFactorization_list (d := d) hd (l := [cmA d, cmB d])
      (by simp [cmPrimitiveSet])) using 1 <;> simp [cmW, cmBaseOrder] <;> ring
  · convert (cmFactorization_list (d := d) hd (l := [cmB d, cmB d])
      (by simp [cmPrimitiveSet])) using 1 <;> simp [cmW, cmBaseOrder] <;> ring
  · convert (cmFactorization_list (d := d) hd (l := [cmC d + 5])
      (by simp [cmPrimitiveSet])) using 1 <;> simp [cmW, cmBaseOrder]
  · convert (cmFactorization_list (d := d) hd (l := [cmC d + 6])
      (by simp [cmPrimitiveSet])) using 1 <;> simp [cmW, cmBaseOrder]
  · convert (cmFactorization_list (d := d) hd (l := [cmC d + 7])
      (by simp [cmPrimitiveSet])) using 1 <;> simp [cmW, cmBaseOrder]
  · convert (cmFactorization_list (d := d) hd (l := [cmA d])
      (by simp [cmPrimitiveSet])) using 1 <;> simp [cmW, cmBaseOrder]
  · convert (cmFactorization_list (d := d) hd (l := [cmB d])
      (by simp [cmPrimitiveSet])) using 1 <;> simp [cmW, cmBaseOrder]
  · convert (cmFactorization_list (d := d) hd (l := [cmA d, cmA d, cmA d])
      (by simp [cmPrimitiveSet])) using 1 <;>
      simp [cmW, cmBaseOrder, cmC, cmA] <;> ring
  · convert (cmFactorization_list (d := d) hd (l := [cmA d, cmA d, cmB d])
      (by simp [cmPrimitiveSet])) using 1 <;>
      simp [cmW, cmBaseOrder, cmC, cmA, cmB] <;> ring
  · convert (cmFactorization_list (d := d) hd (l := [cmA d, cmB d, cmB d])
      (by simp [cmPrimitiveSet])) using 1 <;>
      simp [cmW, cmBaseOrder, cmC, cmA, cmB] <;> ring
  · convert (cmFactorization_list (d := d) hd (l := [cmB d, cmB d, cmB d])
      (by simp [cmPrimitiveSet])) using 1 <;>
      simp [cmW, cmBaseOrder, cmC, cmB] <;> ring

/-- `k` copies of the multiplicity form an exact factorization of `k*14`. -/
lemma cmFactorization_mul_fourteen {d : ℕ} (hd : 2 ≤ d) (k : ℕ) :
    cmHasFactorization (cmFamily d hd) (k * 14) k := by
  -- Induct on the number of copies.
  induction k with
  | zero => simp [cmHasFactorization, mem_sumExact_zero]
  | succ k ih =>
      have h14 : 14 ∈ (cmFamily d hd).primitives := by
        rw [cmFamily_primitives hd]
        simp [cmPrimitiveSet]
      have hadd := sumExact_add_mem ih (mem_sumExact_one.mpr h14)
      change k * 14 + 14 ∈ sumExact (cmFamily d hd).primitives (k + 1) at hadd
      change (k + 1) * 14 ∈ sumExact (cmFamily d hd).primitives (k + 1)
      simpa [Nat.succ_mul] using hadd

/-- The deficit at twice the first large generator is the residue-two value. -/
lemma cmDelta_twoA (d : ℕ) : cmDelta d ((2 * cmA d) % 14) = 2 * (d : ℤ) - 1 := by
  -- Reduce the residue explicitly, then unfold `cmDelta` at `2`.
  have hmod : (2 * cmA d) % 14 = 2 := by simp only [cmA]; omega
  rw [hmod]
  simp [cmDelta]

/-- The deficit at `A+B` is the residue-three value. -/
lemma cmDelta_A_add_B (d : ℕ) :
    cmDelta d ((cmA d + cmB d) % 14) = 2 * (d : ℤ) - 1 := by
  -- Reduce the residue explicitly, then unfold `cmDelta` at `3`.
  have hmod : (cmA d + cmB d) % 14 = 3 := by simp only [cmA, cmB]; omega
  rw [hmod]
  simp [cmDelta]

/-- The deficit at twice the second large generator is the residue-four value. -/
lemma cmDelta_twoB (d : ℕ) : cmDelta d ((2 * cmB d) % 14) = 2 * (d : ℤ) - 1 := by
  -- Reduce the residue explicitly, then unfold `cmDelta` at `4`.
  have hmod : (2 * cmB d) % 14 = 4 := by simp only [cmB]; omega
  rw [hmod]
  simp [cmDelta]

/-- Evaluate `f` from a proved quotient and remainder. -/
lemma cmF_of_div_mod (d x q r : ℕ) (hdiv : x / 14 = q) (hmod : x % 14 = r) :
    cmF d x = (q : ℤ) - cmDelta d r := by
  -- Rewrite both arguments in the definition of `cmF`.
  unfold cmF
  rw [hdiv, hmod]

/-- Adding `k` copies of `14` shifts `f` by exactly `k`. -/
lemma cmF_add_mul_fourteen (d x k : ℕ) :
    cmF d (x + k * 14) = cmF d x + (k : ℤ) := by
  -- Compute the residue and quotient under addition of a multiple of `14`.
  have hmod : (x + k * 14) % 14 = x % 14 := by
    simp [Nat.add_mod, Nat.mul_mod]
  have hdiv : (x + k * 14) / 14 = x / 14 + k := by omega
  -- Substitute both identities and distribute the integer cast.
  unfold cmF
  rw [hmod, hdiv]
  push_cast
  ring

/-- The deficit function equals the prescribed order on every Apéry table entry. -/
lemma cmF_cmW {d : ℕ} (hd : 2 ≤ d) {r : ℕ} (hr : r < 14) :
    cmF d (cmW d r) = (cmBaseOrder r : ℤ) := by
  -- Treat zero, the six primitive entries, the three order-two entries,
  -- and the four order-three entries separately.
  interval_cases r
  · simp [cmW, cmBaseOrder, cmF, cmDelta]
  · have hp : cmW d 1 ∈ (cmFamily d hd).primitives := by
      rw [cmFamily_primitives hd]
      simp [cmW, cmPrimitiveSet]
    simpa [cmBaseOrder] using cmF_of_primitive hd hp
  · have hdiv : cmW d 2 / 14 = 2 * d + 1 := by simp only [cmW, cmA]; omega
    have hmod : cmW d 2 % 14 = 2 := by simp only [cmW, cmA]; omega
    rw [cmF_of_div_mod _ _ _ _ hdiv hmod]
    simp [cmBaseOrder, cmDelta]
  · have hdiv : cmW d 3 / 14 = 2 * d + 1 := by simp only [cmW, cmA, cmB]; omega
    have hmod : cmW d 3 % 14 = 3 := by simp only [cmW, cmA, cmB]; omega
    rw [cmF_of_div_mod _ _ _ _ hdiv hmod]
    simp [cmBaseOrder, cmDelta]
  · have hdiv : cmW d 4 / 14 = 2 * d + 1 := by simp only [cmW, cmB]; omega
    have hmod : cmW d 4 % 14 = 4 := by simp only [cmW, cmB]; omega
    rw [cmF_of_div_mod _ _ _ _ hdiv hmod]
    simp [cmBaseOrder, cmDelta]
  · have hp : cmW d 5 ∈ (cmFamily d hd).primitives := by
      rw [cmFamily_primitives hd]
      simp [cmW, cmPrimitiveSet]
    simpa [cmBaseOrder] using cmF_of_primitive hd hp
  · have hp : cmW d 6 ∈ (cmFamily d hd).primitives := by
      rw [cmFamily_primitives hd]
      simp [cmW, cmPrimitiveSet]
    simpa [cmBaseOrder] using cmF_of_primitive hd hp
  · have hp : cmW d 7 ∈ (cmFamily d hd).primitives := by
      rw [cmFamily_primitives hd]
      simp [cmW, cmPrimitiveSet]
    simpa [cmBaseOrder] using cmF_of_primitive hd hp
  · have hp : cmW d 8 ∈ (cmFamily d hd).primitives := by
      rw [cmFamily_primitives hd]
      simp [cmW, cmPrimitiveSet]
    simpa [cmBaseOrder] using cmF_of_primitive hd hp
  · have hp : cmW d 9 ∈ (cmFamily d hd).primitives := by
      rw [cmFamily_primitives hd]
      simp [cmW, cmPrimitiveSet]
    simpa [cmBaseOrder] using cmF_of_primitive hd hp
  · have hdiv : cmW d 10 / 14 = 3 * d + 1 := by simp only [cmW, cmC]; omega
    have hmod : cmW d 10 % 14 = 10 := by simp only [cmW, cmC]; omega
    rw [cmF_of_div_mod _ _ _ _ hdiv hmod]
    simp [cmBaseOrder, cmDelta]
  · have hdiv : cmW d 11 / 14 = 3 * d + 1 := by simp only [cmW, cmC]; omega
    have hmod : cmW d 11 % 14 = 11 := by simp only [cmW, cmC]; omega
    rw [cmF_of_div_mod _ _ _ _ hdiv hmod]
    simp [cmBaseOrder, cmDelta]
  · have hdiv : cmW d 12 / 14 = 3 * d + 1 := by simp only [cmW, cmC]; omega
    have hmod : cmW d 12 % 14 = 12 := by simp only [cmW, cmC]; omega
    rw [cmF_of_div_mod _ _ _ _ hdiv hmod]
    simp [cmBaseOrder, cmDelta]
  · have hdiv : cmW d 13 / 14 = 3 * d + 1 := by simp only [cmW, cmC]; omega
    have hmod : cmW d 13 % 14 = 13 := by simp only [cmW, cmC]; omega
    rw [cmF_of_div_mod _ _ _ _ hdiv hmod]
    simp [cmBaseOrder, cmDelta]

/-- **Exact order formula for the family: `ord(s)=f(s)` in `ℤ`.** -/
theorem cmOrd_eq_cmF {d : ℕ} (hd : 2 ≤ d) {s : ℕ}
    (hs : s ∈ cmFamily d hd) : (cmOrd (cmFamily d hd) s : ℤ) = cmF d s := by
  -- Let `w_r` be the Apéry representative in the residue class of `s`.
  let r := s % 14
  have hr : r < 14 := by exact Nat.mod_lt _ (by norm_num)
  have hwle : cmW d r ≤ s := (mem_cmFamily_iff_table s).mp hs
  have hmodEq : cmW d r ≡ s [MOD 14] := by
    unfold Nat.ModEq
    rw [cmW_mod hr]
  -- Divisibility gives `s=w_r+k*14`.
  have hdvd : 14 ∣ s - cmW d r := (Nat.modEq_iff_dvd' hwle).mp hmodEq
  rcases hdvd with ⟨k, hk⟩
  have hsrepr : s = cmW d r + k * 14 := by
    have hsub : s - cmW d r = k * 14 := by rw [hk, Nat.mul_comm]
    omega
  -- Concatenate the base factorization with `k` copies of `14`.
  have hfac := sumExact_add_mem (cmBaseFactorization hd hr)
    (cmFactorization_mul_fourteen hd k)
  have hfacS : cmHasFactorization (cmFamily d hd) s (cmBaseOrder r + k) := by
    rw [hsrepr]
    exact hfac
  have hlower := cm_le_ord_of_factorization hfacS
  -- The explicit representation also evaluates `f(s)` as `ord(w_r)+k`.
  have hFval : cmF d s = ((cmBaseOrder r + k : ℕ) : ℤ) := by
    rw [hsrepr, cmF_add_mul_fourteen, cmF_cmW hd hr]
    push_cast
    ring
  -- Compare the lower natural bound with the upper bound from deficit superadditivity.
  have hupper := cmOrd_cast_le_cmF hd hs
  rw [hFval] at hupper
  have hupperNat : cmOrd (cmFamily d hd) s ≤ cmBaseOrder r + k := by
    exact_mod_cast hupper
  have heq : cmOrd (cmFamily d hd) s = cmBaseOrder r + k :=
    Nat.le_antisymm hupperNat hlower
  rw [heq, hFval]

/-- **The Apéry order table stated in `thm:cmfamily`.** -/
theorem cmOrd_aperyTable {d : ℕ} (hd : 2 ≤ d) {r : ℕ} (hr : r < 14) :
    cmOrd (cmFamily d hd) (cmW d r) = cmBaseOrder r := by
  -- Apply the exact order formula and evaluate the fourteen base cases.
  have h := cmOrd_eq_cmF hd (cmW_mem hd hr)
  have hF : cmF d (cmW d r) = (cmBaseOrder r : ℤ) := cmF_cmW hd hr
  rw [hF] at h
  exact_mod_cast h

/-- The four h-vector entries are the counts of Apéry elements of each order. -/
def cmHVector : List ℕ :=
  [((Finset.range 14).filter (fun r => cmBaseOrder r = 0)).card,
   ((Finset.range 14).filter (fun r => cmBaseOrder r = 1)).card,
   ((Finset.range 14).filter (fun r => cmBaseOrder r = 2)).card,
   ((Finset.range 14).filter (fun r => cmBaseOrder r = 3)).card]

/-- **The h-vector computation in `thm:cmfamilycm`: `(1,6,3,4)`.** -/
theorem cmHVector_eq : cmHVector = [1, 6, 3, 4] := by
  -- This is a small exact finite computation, checked by Lean's kernel.
  decide

end NumericalSemigroup.Paper17CMFamily
