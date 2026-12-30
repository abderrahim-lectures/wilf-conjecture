import NumericalSemigroup.Paper16Hall
import NumericalSemigroup.Paper16Structure

/-!
# Paper 16: ordered factorizations and saturated chains

This module counts ordered factorizations by restricting Mathlib's finite type
`Composition d` to blocks lying in a numerical semigroup.  The empty composition
is included, which is the length-zero correction needed on the diagonal of the
printed factorization formula.
-/

open scoped BigOperators
open Finset

namespace NumericalSemigroup
namespace Paper16

noncomputable section

attribute [local instance] Classical.propDecidable

/-- Ordered factorizations of `d` into nonzero elements of `S`.  Positivity is
already part of `Composition d`. -/
abbrev OrderedFactorization (S : NS) (d : ℕ) :=
  {c : Composition d // ∀ a ∈ c.blocks, a ∈ S}

instance orderedFactorizationFintype (S : NS) (d : ℕ) :
    Fintype (OrderedFactorization S d) := by
  classical
  exact Subtype.fintype _

/-- `N S l d` is the number of ordered factorizations of `d` into `l` nonzero
elements of `S`. -/
def N (S : NS) (l d : ℕ) : ℕ :=
  Fintype.card {c : OrderedFactorization S d // c.1.length = l}

/-- The finite form of the corrected alternating factorization sum.  Lengths
above `d` are impossible because every block is positive. -/
def factorizationSum (S : NS) (d : ℕ) : ℤ :=
  ∑ l ∈ Finset.range (d + 1), (-1 : ℤ) ^ l * (N S l d : ℤ)

/-- The printed sum starts at `l = 1`; lengths above `d` again vanish. -/
def printedFactorizationSum (S : NS) (d : ℕ) : ℤ :=
  ∑ l ∈ Finset.Icc 1 d, (-1 : ℤ) ^ l * (N S l d : ℤ)

/-- A composition has no more blocks than its sum. -/
lemma N_eq_zero_of_lt {S : NS} {l d : ℕ} (hdl : d < l) : N S l d = 0 := by
  classical
  rw [N, Fintype.card_eq_zero_iff]
  exact ⟨fun c => by
    have hle : c.1.1.length ≤ d := c.1.1.length_le
    omega⟩

/-- There is exactly one length-zero factorization of zero: the empty list. -/
lemma N_zero_zero (S : NS) : N S 0 0 = 1 := by
  classical
  rw [N, Fintype.card_eq_one_iff]
  let c0 : OrderedFactorization S 0 :=
    ⟨⟨[], by simp, by simp⟩, by simp⟩
  refine ⟨⟨c0, rfl⟩, ?_⟩
  intro c
  apply Subtype.ext
  apply Subtype.ext
  have hlen : c.1.1.blocks.length = 0 := c.2
  apply Composition.ext
  exact List.length_eq_zero_iff.mp hlen

/-- Positive totals have no length-zero factorization. -/
lemma N_zero_of_pos {S : NS} {d : ℕ} (hd : 0 < d) : N S 0 d = 0 := by
  classical
  rw [N, Fintype.card_eq_zero_iff]
  refine ⟨fun c => ?_⟩
  have hnil : c.1.1.blocks = [] := List.length_eq_zero_iff.mp c.2
  have hsum := c.1.1.blocks_sum
  rw [hnil] at hsum
  simp at hsum
  omega

/-- The printed diagonal contribution is zero, unlike `muQ S x x = 1`. -/
theorem thm_factorization_diag_printed_zero (S : NS) (x : QType S) :
    printedFactorizationSum S (x.1 - x.1) = 0 := by
  simp [printedFactorizationSum]

/-- Grouping all restricted compositions by length gives the finite alternating
sum. -/
lemma factorizationSum_eq_sum_compositions (S : NS) (d : ℕ) :
    factorizationSum S d =
      ∑ c : OrderedFactorization S d, (-1 : ℤ) ^ c.1.length := by
  classical
  rw [factorizationSum]
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (OrderedFactorization S d)))
    (t := Finset.range (d + 1)) (g := fun c => c.1.length)
    (f := fun c => (-1 : ℤ) ^ c.1.length) (by
      intro c hc
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le c.1.length_le)]
  apply Finset.sum_congr rfl
  intro l hl
  symm
  calc
    (∑ i ∈ Finset.univ.filter (fun c : OrderedFactorization S d => c.1.length = l),
        (-1 : ℤ) ^ i.1.length) =
        ∑ i ∈ Finset.univ.filter (fun c : OrderedFactorization S d => c.1.length = l),
          (-1 : ℤ) ^ l := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [(Finset.mem_filter.mp hi).2]
    _ = (Finset.univ.filter (fun c : OrderedFactorization S d =>
        c.1.length = l)).card • (-1 : ℤ) ^ l := Finset.sum_const _
    _ = (-1 : ℤ) ^ l * (N S l d : ℤ) := by
      simp only [N, Fintype.card_subtype, nsmul_eq_mul]
      rw [mul_comm]

/-! ## Composition boundaries as chains -/

/-- A list whose entries lie in `S` has its sum in `S`. -/
lemma list_sum_mem (S : NS) : ∀ {l : List ℕ}, (∀ a ∈ l, a ∈ S) → l.sum ∈ S
  | [], _ => by
      change (0 : ℕ) ∈ S.carrier
      exact S.zero_mem
  | a :: l, h => by
      rw [List.sum_cons]
      exact S.add_mem (h a (by simp)) (list_sum_mem S (fun b hb => h b (by simp [hb])))

/-- The interval isomorphism supplied by `thm_interval`, chosen once. -/
noncomputable def intervalIso (S : NS) (x y : QType S) (hxy : x ≤ y) :
    sIcc S (y.1 - x.1) ((SLe_iff_sub_mem (SLe_le hxy)).mp hxy) ≃o qIcc S x y :=
  Classical.choose (thm_interval S x y hxy)

lemma intervalIso_val (S : NS) (x y : QType S) (hxy : x ≤ y)
    (s : sIcc S (y.1 - x.1) ((SLe_iff_sub_mem (SLe_le hxy)).mp hxy)) :
    (intervalIso S x y hxy s).1.1 = x.1 + s.1.1 :=
  (Classical.choose_spec (thm_interval S x y hxy)) s

/-- Every prefix sum of a restricted composition lies in `S`. -/
lemma sizeUpTo_mem {S : NS} {d : ℕ} (c : OrderedFactorization S d) (i : ℕ) :
    c.1.sizeUpTo i ∈ S := by
  apply list_sum_mem S
  intro a ha
  exact c.2 a (List.mem_of_mem_take ha)

/-- Between two prefix sums, the difference is a sum of consecutive blocks and
hence lies in `S`. -/
lemma sizeUpTo_SLe {S : NS} {d : ℕ} (c : OrderedFactorization S d)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ c.1.length) :
    SLe S (c.1.sizeUpTo i) (c.1.sizeUpTo j) := by
  revert hj
  induction j, hij using Nat.le_induction with
  | base =>
      intro hi
      exact SLe_refl S _
  | succ j hij ih =>
      intro hj
      have hjlt : j < c.1.length := by omega
      have hblock : c.1.blocks[j] ∈ S := c.2 _ (List.getElem_mem hjlt)
      rcases ih (by omega) with ⟨a, ha, hsum⟩
      refine ⟨a + c.1.blocks[j], S.add_mem ha hblock, ?_⟩
      rw [c.1.sizeUpTo_succ hjlt]
      omega

/-- Choose the boundary index representing a member of `c.boundaries`. -/
noncomputable def boundaryIndex {d : ℕ} (c : Composition d) (b : Fin (d + 1))
    (hb : b ∈ c.boundaries) : Fin (c.length + 1) :=
  Classical.choose (Finset.mem_map.mp hb)

lemma boundary_eq_boundaryIndex {d : ℕ} (c : Composition d) (b : Fin (d + 1))
    (hb : b ∈ c.boundaries) : c.boundary (boundaryIndex c b hb) = b :=
  (Classical.choose_spec (Finset.mem_map.mp hb)).2

/-- Turn a composition boundary into a point of `[0,d]_(S,≤_S)`. -/
noncomputable def boundaryToSIcc {S : NS} {x y : QType S} (hxy : x ≤ y)
    (c : OrderedFactorization S (y.1 - x.1)) (b : Fin (y.1 - x.1 + 1))
    (hb : b ∈ c.1.boundaries) :
    sIcc S (y.1 - x.1) ((SLe_iff_sub_mem (SLe_le hxy)).mp hxy) := by
  let i := boundaryIndex c.1 b hb
  have hbi : c.1.boundary i = b := boundary_eq_boundaryIndex c.1 b hb
  have hmem : b.1 ∈ S := by
    rw [← hbi]
    exact sizeUpTo_mem c i.1
  have hle : SLe S b.1 (y.1 - x.1) := by
    rw [← hbi]
    have hi : i.1 ≤ c.1.length := by omega
    have h := sizeUpTo_SLe c (i := i.1) (j := c.1.length) hi le_rfl
    change SLe S (c.1.sizeUpTo i.1) (y.1 - x.1)
    simpa only [Composition.sizeUpTo_length] using h
  exact ⟨⟨b.1, hmem⟩, hle⟩

/-- Translate a boundary into the original Q-interval and forget the interval
subtype wrapper. -/
noncomputable def factorizationPoint {S : NS} {x y : QType S} (hxy : x ≤ y)
    (c : OrderedFactorization S (y.1 - x.1)) (b : Fin (y.1 - x.1 + 1))
    (hb : b ∈ c.1.boundaries) : QType S :=
  (intervalIso S x y hxy (boundaryToSIcc hxy c b hb)).1

lemma factorizationPoint_val {S : NS} {x y : QType S} (hxy : x ≤ y)
    (c : OrderedFactorization S (y.1 - x.1)) (b : Fin (y.1 - x.1 + 1))
    (hb : b ∈ c.1.boundaries) :
    (factorizationPoint hxy c b hb).1 = x.1 + b.1 := by
  rw [factorizationPoint, intervalIso_val]
  rfl

/-- The chain of translated partial sums of an ordered factorization. -/
noncomputable def factorizationChain {S : NS} {x y : QType S} (hxy : x ≤ y)
    (c : OrderedFactorization S (y.1 - x.1)) : Finset (QType S) :=
  c.1.boundaries.attach.image (fun b => factorizationPoint hxy c b.1 b.2)

/-- Any two boundaries are comparable in the semigroup order, in their natural
order. -/
lemma boundary_SLe {S : NS} {d : ℕ} (c : OrderedFactorization S d)
    (b₁ b₂ : Fin (d + 1)) (hb₁ : b₁ ∈ c.1.boundaries) (hb₂ : b₂ ∈ c.1.boundaries)
    (hb : b₁ ≤ b₂) : SLe S b₁.1 b₂.1 := by
  let i₁ := boundaryIndex c.1 b₁ hb₁
  let i₂ := boundaryIndex c.1 b₂ hb₂
  have h₁ : c.1.boundary i₁ = b₁ := boundary_eq_boundaryIndex c.1 b₁ hb₁
  have h₂ : c.1.boundary i₂ = b₂ := boundary_eq_boundaryIndex c.1 b₂ hb₂
  have hi : i₁ ≤ i₂ := by
    apply (c.1.boundary.le_iff_le).mp
    rw [h₁, h₂]
    exact hb
  rw [← h₁, ← h₂]
  change SLe S (c.1.sizeUpTo i₁.1) (c.1.sizeUpTo i₂.1)
  exact sizeUpTo_SLe c hi (by omega)

lemma factorizationChain_card {S : NS} {x y : QType S} (hxy : x ≤ y)
    (c : OrderedFactorization S (y.1 - x.1)) :
    (factorizationChain hxy c).card = c.1.length + 1 := by
  classical
  rw [factorizationChain, Finset.card_image_of_injective]
  · simp only [Finset.card_attach, Composition.card_boundaries_eq_succ_length]
  · intro a b hab
    apply Subtype.ext
    apply Fin.ext
    have hv := congrArg (fun z : QType S => z.1) hab
    rw [factorizationPoint_val, factorizationPoint_val] at hv
    omega

/-- The partial-sum chain has the required endpoints and lies in `[x,y]`. -/
lemma factorizationChain_mem_HallFam {S : NS} {x y : QType S} (hxy : x ≤ y)
    (c : OrderedFactorization S (y.1 - x.1)) :
    factorizationChain hxy c ∈ HallFam x y := by
  classical
  have hxle : x.1 ≤ y.1 := SLe_le hxy
  have hzero : (0 : Fin (y.1 - x.1 + 1)) ∈ c.1.boundaries :=
    c.1.toCompositionAsSet.zero_mem
  have hlast : (Fin.last (y.1 - x.1)) ∈ c.1.boundaries :=
    c.1.toCompositionAsSet.getLast_mem
  have hpoint_zero : factorizationPoint hxy c 0 hzero = x := by
    apply Subtype.ext
    rw [factorizationPoint_val]
    simp
  have hpoint_last : factorizationPoint hxy c (Fin.last (y.1 - x.1)) hlast = y := by
    apply Subtype.ext
    rw [factorizationPoint_val]
    simp only [Fin.val_last]
    omega
  rw [mem_HallFam]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ha b hb
    rcases Finset.mem_image.mp ha with ⟨a', ha', rfl⟩
    rcases Finset.mem_image.mp hb with ⟨b', hb', rfl⟩
    rcases le_total a'.1 b'.1 with hab | hba
    · left
      have hs : SLe S a'.1.1 b'.1.1 := boundary_SLe c a'.1 b'.1 a'.2 b'.2 hab
      have hs' : boundaryToSIcc hxy c a'.1 a'.2 ≤ boundaryToSIcc hxy c b'.1 b'.2 := hs
      exact (intervalIso S x y hxy).le_iff_le.mpr hs'
    · right
      have hs : SLe S b'.1.1 a'.1.1 := boundary_SLe c b'.1 a'.1 b'.2 a'.2 hba
      have hs' : boundaryToSIcc hxy c b'.1 b'.2 ≤ boundaryToSIcc hxy c a'.1 a'.2 := hs
      exact (intervalIso S x y hxy).le_iff_le.mpr hs'
  · rw [factorizationChain]
    rw [Finset.mem_image]
    refine ⟨⟨0, hzero⟩, Finset.mem_attach _ _, hpoint_zero⟩
  · rw [factorizationChain]
    rw [Finset.mem_image]
    exact ⟨⟨Fin.last (y.1 - x.1), hlast⟩, Finset.mem_attach _ _, hpoint_last⟩
  · intro z hz
    rcases Finset.mem_image.mp hz with ⟨b, hb, rfl⟩
    exact Finset.mem_Icc.mpr (intervalIso S x y hxy (boundaryToSIcc hxy c b.1 b.2)).2

/-! ## From an interval chain back to a composition -/

/-- View a member of a Hall chain as a point of the interval subtype. -/
noncomputable def chainToQIcc {S : NS} {x y : QType S} {s : Finset (QType S)}
    (hs : s ∈ HallFam x y) (t : {t // t ∈ s}) : qIcc S x y :=
  ⟨t.1, Finset.mem_Icc.mp ((mem_HallFam.mp hs).2.2.2 t.2)⟩

/-- Pull an interval-chain point back to the semigroup interval. -/
noncomputable def chainToSIcc {S : NS} {x y : QType S} (hxy : x ≤ y)
    {s : Finset (QType S)} (hs : s ∈ HallFam x y) (t : {t // t ∈ s}) :
    sIcc S (y.1 - x.1) ((SLe_iff_sub_mem (SLe_le hxy)).mp hxy) :=
  (intervalIso S x y hxy).symm (chainToQIcc hs t)

lemma chainToSIcc_add_val {S : NS} {x y : QType S} (hxy : x ≤ y)
    {s : Finset (QType S)} (hs : s ∈ HallFam x y) (t : {t // t ∈ s}) :
    x.1 + (chainToSIcc hxy hs t).1.1 = t.1.1 := by
  have h := intervalIso_val S x y hxy (chainToSIcc hxy hs t)
  have he : intervalIso S x y hxy (chainToSIcc hxy hs t) = chainToQIcc hs t :=
    (intervalIso S x y hxy).apply_symm_apply _
  rw [he] at h
  exact h.symm

/-- The natural-number boundary associated with a chain point. -/
noncomputable def chainBoundary {S : NS} {x y : QType S} (hxy : x ≤ y)
    {s : Finset (QType S)} (hs : s ∈ HallFam x y) (t : {t // t ∈ s}) :
    Fin (y.1 - x.1 + 1) :=
  ⟨(chainToSIcc hxy hs t).1.1,
    Nat.lt_succ_of_le (SLe_le (chainToSIcc hxy hs t).2)⟩

/-- Boundaries of the composition determined by a chain. -/
noncomputable def chainBoundaries {S : NS} {x y : QType S} (hxy : x ≤ y)
    {s : Finset (QType S)} (hs : s ∈ HallFam x y) : Finset (Fin (y.1 - x.1 + 1)) :=
  s.attach.image (chainBoundary hxy hs)

lemma zero_mem_chainBoundaries {S : NS} {x y : QType S} (hxy : x ≤ y)
    {s : Finset (QType S)} (hs : s ∈ HallFam x y) :
    (0 : Fin (y.1 - x.1 + 1)) ∈ chainBoundaries hxy hs := by
  classical
  have hx : x ∈ s := (mem_HallFam.mp hs).2.1
  let tx : {t // t ∈ s} := ⟨x, hx⟩
  have hb : chainBoundary hxy hs tx = 0 := by
    apply Fin.ext
    have h := chainToSIcc_add_val hxy hs tx
    change x.1 + (chainToSIcc hxy hs tx).1.1 = x.1 at h
    simp only [Fin.val_zero]
    change (chainToSIcc hxy hs tx).1.1 = 0
    omega
  rw [← hb]
  exact Finset.mem_image.mpr ⟨tx, Finset.mem_attach _ _, rfl⟩

lemma last_mem_chainBoundaries {S : NS} {x y : QType S} (hxy : x ≤ y)
    {s : Finset (QType S)} (hs : s ∈ HallFam x y) :
    (Fin.last (y.1 - x.1)) ∈ chainBoundaries hxy hs := by
  classical
  have hy : y ∈ s := (mem_HallFam.mp hs).2.2.1
  let ty : {t // t ∈ s} := ⟨y, hy⟩
  have hb : chainBoundary hxy hs ty = Fin.last (y.1 - x.1) := by
    apply Fin.ext
    have h := chainToSIcc_add_val hxy hs ty
    change x.1 + (chainToSIcc hxy hs ty).1.1 = y.1 at h
    simp only [Fin.val_last]
    have hxle : x.1 ≤ y.1 := SLe_le hxy
    change (chainToSIcc hxy hs ty).1.1 = y.1 - x.1
    omega
  rw [← hb]
  exact Finset.mem_image.mpr ⟨ty, Finset.mem_attach _ _, rfl⟩

/-- Package a chain's translated elements as composition boundaries. -/
noncomputable def chainToCompositionAsSet {S : NS} {x y : QType S} (hxy : x ≤ y)
    {s : Finset (QType S)} (hs : s ∈ HallFam x y) :
    CompositionAsSet (y.1 - x.1) where
  boundaries := chainBoundaries hxy hs
  zero_mem := zero_mem_chainBoundaries hxy hs
  getLast_mem := last_mem_chainBoundaries hxy hs

/-- Every block between consecutive chain boundaries lies in `S`. -/
lemma chainToComposition_blocks_mem {S : NS} {x y : QType S} (hxy : x ≤ y)
    {s : Finset (QType S)} (hs : s ∈ HallFam x y) :
    ∀ a ∈ (chainToCompositionAsSet hxy hs).toComposition.blocks, a ∈ S := by
  classical
  let c := chainToCompositionAsSet hxy hs
  change ∀ a ∈ c.blocks, a ∈ S
  rw [CompositionAsSet.blocks, List.forall_mem_ofFn_iff]
  intro i
  let i₀ : Fin c.boundaries.card := ⟨i.1, c.lt_length' i⟩
  let i₁ : Fin c.boundaries.card := ⟨i.1 + 1, c.lt_length i⟩
  have hb₀ : c.boundary i₀ ∈ c.boundaries := by
    exact Finset.orderEmbOfFin_mem _ _ _
  have hb₁ : c.boundary i₁ ∈ c.boundaries := by
    exact Finset.orderEmbOfFin_mem _ _ _
  rcases Finset.mem_image.mp hb₀ with ⟨t₀, ht₀, he₀⟩
  rcases Finset.mem_image.mp hb₁ with ⟨t₁, ht₁, he₁⟩
  have hpos := c.blocksFun_pos i
  have hlt : (c.boundary i₀).1 < (c.boundary i₁).1 := by
    exact Nat.sub_pos_iff_lt.mp hpos
  have hlt' : (chainBoundary hxy hs t₀).1 < (chainBoundary hxy hs t₁).1 := by
    rw [he₀, he₁]
    exact hlt
  have hchain := (mem_HallFam.mp hs).1
  have hforward : chainToSIcc hxy hs t₀ ≤ chainToSIcc hxy hs t₁ := by
    rcases hchain t₀.1 t₀.2 t₁.1 t₁.2 with hle | hge
    · apply (intervalIso S x y hxy).le_iff_le.mp
      simp only [chainToSIcc, OrderIso.apply_symm_apply]
      change t₀.1 ≤ t₁.1
      exact hle
    · have hback : chainToSIcc hxy hs t₁ ≤ chainToSIcc hxy hs t₀ := by
        apply (intervalIso S x y hxy).le_iff_le.mp
        simp only [chainToSIcc, OrderIso.apply_symm_apply]
        change t₁.1 ≤ t₀.1
        exact hge
      have hleNat := SLe_le hback
      exact False.elim (by
        change (chainBoundary hxy hs t₁).1 ≤ (chainBoundary hxy hs t₀).1 at hleNat
        omega)
  change (c.boundary i₁).1 - (c.boundary i₀).1 ∈ S
  rw [← he₀, ← he₁]
  exact (SLe_iff_sub_mem (Nat.le_of_lt hlt')).mp hforward

/-- Reconstruct an ordered factorization from a Hall chain. -/
noncomputable def chainToFactorization {S : NS} {x y : QType S} (hxy : x ≤ y)
    {s : Finset (QType S)} (hs : s ∈ HallFam x y) :
    OrderedFactorization S (y.1 - x.1) :=
  ⟨(chainToCompositionAsSet hxy hs).toComposition, chainToComposition_blocks_mem hxy hs⟩

lemma factorizationPoint_mem {S : NS} {x y : QType S} (hxy : x ≤ y)
    (c : OrderedFactorization S (y.1 - x.1)) (b : Fin (y.1 - x.1 + 1))
    (hb : b ∈ c.1.boundaries) : factorizationPoint hxy c b hb ∈ factorizationChain hxy c := by
  classical
  exact Finset.mem_image.mpr ⟨⟨b, hb⟩, Finset.mem_attach _ _, rfl⟩

lemma chainBoundary_factorizationPoint {S : NS} {x y : QType S} (hxy : x ≤ y)
    (c : OrderedFactorization S (y.1 - x.1)) (b : Fin (y.1 - x.1 + 1))
    (hb : b ∈ c.1.boundaries) :
    chainBoundary hxy (factorizationChain_mem_HallFam hxy c)
      ⟨factorizationPoint hxy c b hb, factorizationPoint_mem hxy c b hb⟩ = b := by
  apply Fin.ext
  have h := chainToSIcc_add_val hxy (factorizationChain_mem_HallFam hxy c)
    ⟨factorizationPoint hxy c b hb, factorizationPoint_mem hxy c b hb⟩
  have hp := factorizationPoint_val hxy c b hb
  change x.1 + (chainToSIcc hxy (factorizationChain_mem_HallFam hxy c)
    ⟨factorizationPoint hxy c b hb, factorizationPoint_mem hxy c b hb⟩).1.1 =
      (factorizationPoint hxy c b hb).1 at h
  rw [hp] at h
  change (chainToSIcc hxy (factorizationChain_mem_HallFam hxy c)
    ⟨factorizationPoint hxy c b hb, factorizationPoint_mem hxy c b hb⟩).1.1 = b.1
  omega

/-- Reconstructing boundaries from a partial-sum chain returns the original
composition boundaries. -/
lemma chainBoundaries_factorizationChain {S : NS} {x y : QType S} (hxy : x ≤ y)
    (c : OrderedFactorization S (y.1 - x.1)) :
    chainBoundaries hxy (factorizationChain_mem_HallFam hxy c) = c.1.boundaries := by
  classical
  ext b
  constructor
  · intro hb
    rcases Finset.mem_image.mp hb with ⟨t, ht, rfl⟩
    rcases Finset.mem_image.mp t.2 with ⟨b', hb', hp⟩
    have he : chainBoundary hxy (factorizationChain_mem_HallFam hxy c) t = b'.1 := by
      apply Fin.ext
      have h := chainToSIcc_add_val hxy (factorizationChain_mem_HallFam hxy c) t
      rw [← hp] at h
      have hval := factorizationPoint_val hxy c b'.1 b'.2
      change (chainToSIcc hxy (factorizationChain_mem_HallFam hxy c) t).1.1 = b'.1.1
      omega
    rw [he]
    exact b'.2
  · intro hb
    let t : {t // t ∈ factorizationChain hxy c} :=
      ⟨factorizationPoint hxy c b hb, factorizationPoint_mem hxy c b hb⟩
    have he := chainBoundary_factorizationPoint hxy c b hb
    rw [← he]
    exact Finset.mem_image.mpr ⟨t, Finset.mem_attach _ _, rfl⟩

lemma factorizationPoint_chainBoundary {S : NS} {x y : QType S} (hxy : x ≤ y)
    {s : Finset (QType S)} (hs : s ∈ HallFam x y) (t : {t // t ∈ s})
    (hb : chainBoundary hxy hs t ∈ (chainToFactorization hxy hs).1.boundaries) :
    factorizationPoint hxy (chainToFactorization hxy hs) (chainBoundary hxy hs t) hb = t.1 := by
  apply Subtype.ext
  rw [factorizationPoint_val]
  exact chainToSIcc_add_val hxy hs t

lemma chainToFactorization_factorizationChain {S : NS} {x y : QType S} (hxy : x ≤ y)
    (c : OrderedFactorization S (y.1 - x.1)) :
    chainToFactorization hxy (factorizationChain_mem_HallFam hxy c) = c := by
  apply Subtype.ext
  apply (compositionEquiv (y.1 - x.1)).injective
  apply CompositionAsSet.ext
  change (chainToCompositionAsSet hxy (factorizationChain_mem_HallFam hxy c)).toComposition.toCompositionAsSet.boundaries =
    c.1.toCompositionAsSet.boundaries
  rw [Composition.toCompositionAsSet_boundaries, Composition.toCompositionAsSet_boundaries,
    CompositionAsSet.toComposition_boundaries]
  exact chainBoundaries_factorizationChain hxy c

lemma factorizationChain_chainToFactorization {S : NS} {x y : QType S} (hxy : x ≤ y)
    {s : Finset (QType S)} (hs : s ∈ HallFam x y) :
    factorizationChain hxy (chainToFactorization hxy hs) = s := by
  classical
  ext z
  constructor
  · intro hz
    rcases Finset.mem_image.mp hz with ⟨b, hb, rfl⟩
    have hb' : b.1 ∈ chainBoundaries hxy hs := by
      have hbb := b.2
      change b.1 ∈ (chainToCompositionAsSet hxy hs).toComposition.boundaries at hbb
      rw [CompositionAsSet.toComposition_boundaries] at hbb
      exact hbb
    rcases Finset.mem_image.mp hb' with ⟨t, ht, he⟩
    have hmem : chainBoundary hxy hs t ∈ (chainToFactorization hxy hs).1.boundaries := by
      rw [he]
      exact b.2
    have heq : b = ⟨chainBoundary hxy hs t, hmem⟩ := by
      apply Subtype.ext
      exact he.symm
    rw [heq]
    have hp := factorizationPoint_chainBoundary hxy hs t hmem
    exact hp ▸ t.2
  · intro hz
    let t : {t // t ∈ s} := ⟨z, hz⟩
    have hb : chainBoundary hxy hs t ∈ (chainToFactorization hxy hs).1.boundaries := by
      change chainBoundary hxy hs t ∈ (chainToCompositionAsSet hxy hs).toComposition.boundaries
      rw [CompositionAsSet.toComposition_boundaries]
      exact Finset.mem_image.mpr ⟨t, Finset.mem_attach _ _, rfl⟩
    have hp := factorizationPoint_chainBoundary hxy hs t hb
    change factorizationPoint hxy (chainToFactorization hxy hs) (chainBoundary hxy hs t) hb = z at hp
    rw [← hp]
    exact factorizationPoint_mem hxy (chainToFactorization hxy hs) (chainBoundary hxy hs t) hb

/-! ## The factorization formula -/

/-- Chains occurring in Hall's sum, as a finite subtype. -/
abbrev HallChain (P : Type*) [PartialOrder P] [Fintype P] (x y : P) :=
  {s : Finset P // s ∈ HallFam x y}

/-- Ordered factorizations are equivalent to Hall chains by partial sums. -/
noncomputable def factorizationChainEquiv {S : NS} {x y : QType S} (hxy : x ≤ y) :
    OrderedFactorization S (y.1 - x.1) ≃ HallChain (QType S) x y where
  toFun c := ⟨factorizationChain hxy c, factorizationChain_mem_HallFam hxy c⟩
  invFun s := chainToFactorization hxy s.2
  left_inv c := chainToFactorization_factorizationChain hxy c
  right_inv s := by
    apply Subtype.ext
    exact factorizationChain_chainToFactorization hxy s.2

lemma HallSum_eq_sum_hallChain {P : Type*} [PartialOrder P] [Fintype P] (x y : P) :
    HallSum (P := P) x y = ∑ s : HallChain P x y, (-1 : ℤ) ^ (s.1.card - 1) := by
  classical
  rw [HallSum_eq_sum_fam]
  rw [show (Finset.univ : Finset (HallChain P x y)) = (HallFam x y).attach from
    Finset.univ_eq_attach _]
  exact (Finset.sum_attach (HallFam x y) (fun s => (-1 : ℤ) ^ (s.card - 1))).symm

/-- The alternating sum over ordered factorizations is exactly Hall's chain
sum on the Q-interval. -/
lemma factorizationSum_eq_HallSum {S : NS} {x y : QType S} (hxy : x ≤ y) :
    factorizationSum S (y.1 - x.1) = HallSum (P := QType S) x y := by
  classical
  rw [factorizationSum_eq_sum_compositions, HallSum_eq_sum_hallChain]
  let e := factorizationChainEquiv hxy
  apply Fintype.sum_equiv e
  intro c
  change (-1 : ℤ) ^ c.1.length = (-1 : ℤ) ^ ((factorizationChain hxy c).card - 1)
  rw [factorizationChain_card]
  simp

/-- **Paper 16, `thm:factorization`, corrected diagonal form.**  The sum
includes `N₀(S,0)=1`; this is essential when `x=y`. -/
theorem thm_factorization (S : NS) (x y : QType S) (hxy : x ≤ y) :
    muQ S x y = factorizationSum S (y.1 - x.1) := by
  classical
  rw [show muQ S x y = muP (P := QType S) x y from rfl, hall_formula hxy]
  exact (factorizationSum_eq_HallSum hxy).symm

/-- For a positive total, deleting the zero-length term leaves the printed
sum starting at one. -/
lemma factorizationSum_eq_printed_of_pos {S : NS} {d : ℕ} (hd : 0 < d) :
    factorizationSum S d = printedFactorizationSum S d := by
  classical
  have hset : Finset.range (d + 1) = insert 0 (Finset.Icc 1 d) := by
    ext l
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [factorizationSum, printedFactorizationSum, hset]
  rw [Finset.sum_insert (by simp)]
  simp [N_zero_of_pos hd]

/-- **Paper 16, `thm:factorization`, off-diagonal printed form.** -/
theorem thm_factorization_offdiag (S : NS) (x y : QType S) (hxy : x ≤ y)
    (hne : x ≠ y) : muQ S x y = printedFactorizationSum S (y.1 - x.1) := by
  rw [thm_factorization S x y hxy]
  apply factorizationSum_eq_printed_of_pos
  have hxle : x.1 ≤ y.1 := SLe_le hxy
  have hd : y.1 - x.1 ≠ 0 := by
    intro hd
    apply hne
    apply Subtype.ext
    omega
  exact Nat.pos_of_ne_zero hd

/-! ## Covers and primitive differences -/

/-- In the Apéry poset, a cover is exactly a step by a primitive element. -/
theorem Q_isCover_iff_primitive (S : NS) (x y : QType S) :
    IsCover x y ↔ y.1 - x.1 ∈ S.primitives := by
  classical
  rw [S.mem_primitives]
  constructor
  · intro hcov
    have hxy : x < y := hcov.1
    have hle : x.1 ≤ y.1 := SLe_le (le_of_lt hxy)
    have hd : y.1 - x.1 ∈ S := (SLe_iff_sub_mem hle).mp (le_of_lt hxy)
    have hdpos : 0 < y.1 - x.1 := by
      have hxylt : x.1 < y.1 := by
        exact lt_of_le_of_ne hle (fun h => (ne_of_lt hxy) (Subtype.ext h))
      omega
    refine ⟨hd, hdpos, ?_⟩
    intro a b ha hb ha0 hb0 hdecomp
    have hzS : x.1 + a ∈ S := S.add_mem (Q_val_mem x) ha
    have hxz : SLe S x.1 (x.1 + a) := ⟨a, ha, rfl⟩
    have hzy : SLe S (x.1 + a) y.1 := by
      refine ⟨b, hb, ?_⟩
      omega
    have hzap : x.1 + a ∈ S.apery :=
      prop_convex S x.2.1 y.2.1 hzS hxz hzy
    have hzpos : 0 < x.1 + a := by omega
    let z : QType S := ⟨x.1 + a, hzap, Nat.ne_of_gt hzpos⟩
    have hxzQ : x ≤ z := hxz
    have hzyQ : z ≤ y := hzy
    rcases hcov.2 z hxzQ hzyQ with hzx | hzy'
    · have hv := congrArg (fun t : QType S => t.1) hzx
      change x.1 + a = x.1 at hv
      omega
    · have hv := congrArg (fun t : QType S => t.1) hzy'
      change x.1 + a = y.1 at hv
      omega
  · intro hd
    have hdS : y.1 - x.1 ∈ S := hd.1
    have hdpos : 0 < y.1 - x.1 := hd.2.1
    have hxyval : x.1 < y.1 := by omega
    have hxy : x ≤ y := by
      exact ⟨y.1 - x.1, hdS, by omega⟩
    refine ⟨lt_of_le_of_ne hxy (fun h => by
      have hv := congrArg (fun t : QType S => t.1) h
      omega), ?_⟩
    intro z hxz hzy
    have hxzle : x.1 ≤ z.1 := SLe_le hxz
    have hzyle : z.1 ≤ y.1 := SLe_le hzy
    have ha : z.1 - x.1 ∈ S := (SLe_iff_sub_mem hxzle).mp hxz
    have hb : y.1 - z.1 ∈ S := (SLe_iff_sub_mem hzyle).mp hzy
    by_cases hzx : z = x
    · exact Or.inl hzx
    · right
      by_contra hzyne
      have ha0 : 0 < z.1 - x.1 := by
        have hne : x.1 ≠ z.1 := fun h => hzx (Subtype.ext h.symm)
        omega
      have hb0 : 0 < y.1 - z.1 := by
        have hne : z.1 ≠ y.1 := fun h => hzyne (Subtype.ext h)
        omega
      exact hd.2.2 (z.1 - x.1) (y.1 - z.1) ha hb ha0 hb0 (by omega)

/-! ## Saturated chains and primitive factorizations -/

/-- `b` is the successor of `a` within the chain `s`: it is the least element
of `s` strictly above `a`. -/
def ChainAdjacent {P : Type*} [PartialOrder P] (s : Finset P) (a b : P) : Prop :=
  a ∈ s ∧ b ∈ s ∧ a < b ∧ ∀ z ∈ s, a < z → b ≤ z

/-- A saturated interval chain is a Hall chain whose consecutive steps are
covers in the ambient poset. -/
def IsSaturatedChain {P : Type*} [PartialOrder P] [Fintype P]
    (x y : P) (s : Finset P) : Prop :=
  s ∈ HallFam x y ∧ ∀ a b, ChainAdjacent s a b → IsCover a b

/-- The finite type of saturated chains in `[x,y]`. -/
abbrev SaturatedChain (P : Type*) [PartialOrder P] [Fintype P] (x y : P) :=
  {s : Finset P // IsSaturatedChain x y s}

/-- Ordered factorizations all of whose blocks are primitive. -/
abbrev PrimitiveFactorization (S : NS) (d : ℕ) :=
  {c : Composition d // ∀ a ∈ c.blocks, a ∈ S.primitives}

/-- Number of saturated chains in an interval. -/
def saturatedChainCount {P : Type*} [PartialOrder P] [Fintype P] (x y : P) : ℕ :=
  Fintype.card (SaturatedChain P x y)

/-- Number of ordered primitive factorizations, summed over all lengths. -/
def primitiveFactorizationCount (S : NS) (d : ℕ) : ℕ :=
  Fintype.card (PrimitiveFactorization S d)

/-- Forget primitivity of the blocks. -/
noncomputable def primitiveToOrdered {S : NS} {d : ℕ}
    (c : PrimitiveFactorization S d) : OrderedFactorization S d :=
  ⟨c.1, fun a ha => ((S.mem_primitives).mp (c.2 a ha)).1⟩

lemma chainBoundary_injective {S : NS} {x y : QType S} (hxy : x ≤ y)
    {s : Finset (QType S)} (hs : s ∈ HallFam x y) :
    Function.Injective (chainBoundary hxy hs) := by
  intro t u htu
  apply Subtype.ext
  apply Subtype.ext
  have ht := chainToSIcc_add_val hxy hs t
  have hu := chainToSIcc_add_val hxy hs u
  have hv := congrArg Fin.val htu
  change (chainToSIcc hxy hs t).1.1 = (chainToSIcc hxy hs u).1.1 at hv
  omega

lemma chainPoint_lt_iff_boundary_lt {S : NS} {x y : QType S} (hxy : x ≤ y)
    {s : Finset (QType S)} (hs : s ∈ HallFam x y) (t u : {t // t ∈ s}) :
    t.1 < u.1 ↔ chainBoundary hxy hs t < chainBoundary hxy hs u := by
  have ht := chainToSIcc_add_val hxy hs t
  have hu := chainToSIcc_add_val hxy hs u
  constructor
  · intro h
    have hle : t.1.1 ≤ u.1.1 := SLe_le (le_of_lt h)
    have hne : t.1.1 ≠ u.1.1 := fun hv => (ne_of_lt h) (Subtype.ext hv)
    apply Fin.mk_lt_mk.mpr
    change (chainToSIcc hxy hs t).1.1 < (chainToSIcc hxy hs u).1.1
    omega
  · intro h
    have hchain := (mem_HallFam.mp hs).1
    have hle : t.1 ≤ u.1 := by
      rcases hchain t.1 t.2 u.1 u.2 with htu | hut
      · exact htu
      · have hnat : u.1.1 ≤ t.1.1 := SLe_le hut
        have hb : chainBoundary hxy hs u ≤ chainBoundary hxy hs t := by
          apply Fin.mk_le_mk.mpr
          change (chainToSIcc hxy hs u).1.1 ≤ (chainToSIcc hxy hs t).1.1
          omega
        exact False.elim ((not_le_of_gt h) hb)
    apply lt_of_le_of_ne hle
    intro htu
    have hb : chainBoundary hxy hs t = chainBoundary hxy hs u := by
      apply Fin.ext
      have hv := congrArg (fun z : QType S => z.1) htu
      change (chainToSIcc hxy hs t).1.1 = (chainToSIcc hxy hs u).1.1
      omega
    exact (ne_of_lt h) hb

lemma factorizationPoint_le_of_le {S : NS} {x y : QType S} (hxy : x ≤ y)
    (c : OrderedFactorization S (y.1 - x.1)) (a b : Fin (y.1 - x.1 + 1))
    (ha : a ∈ c.1.boundaries) (hb : b ∈ c.1.boundaries) (hab : a.1 ≤ b.1) :
    factorizationPoint hxy c a ha ≤ factorizationPoint hxy c b hb := by
  have hs := boundary_SLe c a b ha hb hab
  change SLe S (factorizationPoint hxy c a ha).1 (factorizationPoint hxy c b hb).1
  rw [factorizationPoint_val, factorizationPoint_val]
  exact (SLe_add_left_iff S x.1 a.1 b.1).mpr hs

lemma factorizationPoint_lt_iff {S : NS} {x y : QType S} (hxy : x ≤ y)
    (c : OrderedFactorization S (y.1 - x.1)) (a b : Fin (y.1 - x.1 + 1))
    (ha : a ∈ c.1.boundaries) (hb : b ∈ c.1.boundaries) :
    factorizationPoint hxy c a ha < factorizationPoint hxy c b hb ↔ a.1 < b.1 := by
  constructor
  · intro h
    have hle : (factorizationPoint hxy c a ha).1 ≤ (factorizationPoint hxy c b hb).1 :=
      SLe_le (le_of_lt h)
    have hne : (factorizationPoint hxy c a ha).1 ≠ (factorizationPoint hxy c b hb).1 :=
      fun hv => (ne_of_lt h) (Subtype.ext hv)
    rw [factorizationPoint_val, factorizationPoint_val] at hle hne
    omega
  · intro h
    have hle := factorizationPoint_le_of_le hxy c a b ha hb (Nat.le_of_lt h)
    apply lt_of_le_of_ne hle
    intro heq
    have hv := congrArg (fun z : QType S => z.1) heq
    rw [factorizationPoint_val, factorizationPoint_val] at hv
    omega

lemma chainPoint_le_iff_boundary_le {S : NS} {x y : QType S} (hxy : x ≤ y)
    {s : Finset (QType S)} (hs : s ∈ HallFam x y) (t u : {t // t ∈ s}) :
    t.1 ≤ u.1 ↔ chainBoundary hxy hs t ≤ chainBoundary hxy hs u := by
  constructor
  · intro h
    have ht := chainToSIcc_add_val hxy hs t
    have hu := chainToSIcc_add_val hxy hs u
    have hnat : t.1.1 ≤ u.1.1 := SLe_le h
    apply Fin.mk_le_mk.mpr
    change (chainToSIcc hxy hs t).1.1 ≤ (chainToSIcc hxy hs u).1.1
    omega
  · intro h
    rcases lt_or_eq_of_le h with hlt | heq
    · exact le_of_lt ((chainPoint_lt_iff_boundary_lt hxy hs t u).mpr hlt)
    · have htu := chainBoundary_injective hxy hs heq
      rw [htu]

/-- Primitive factorizations map to saturated chains. -/
lemma primitive_factorizationChain_isSaturated {S : NS} {x y : QType S} (hxy : x ≤ y)
    (c : PrimitiveFactorization S (y.1 - x.1)) :
    IsSaturatedChain x y (factorizationChain hxy (primitiveToOrdered c)) := by
  classical
  refine ⟨factorizationChain_mem_HallFam hxy (primitiveToOrdered c), ?_⟩
  intro a b hab
  rcases hab with ⟨ha, hb, hablt, hleast⟩
  rcases Finset.mem_image.mp ha with ⟨a', ha', rfl⟩
  rcases Finset.mem_image.mp hb with ⟨b', hb', rfl⟩
  let co := primitiveToOrdered c
  let ia := boundaryIndex c.1 a'.1 a'.2
  let ib := boundaryIndex c.1 b'.1 b'.2
  have hia : c.1.boundary ia = a'.1 := boundary_eq_boundaryIndex c.1 a'.1 a'.2
  have hib : c.1.boundary ib = b'.1 := boundary_eq_boundaryIndex c.1 b'.1 b'.2
  have hab' : a'.1.1 < b'.1.1 :=
    (factorizationPoint_lt_iff hxy co a'.1 b'.1 a'.2 b'.2).mp hablt
  have hi : ia < ib := by
    apply (c.1.boundary.lt_iff_lt).mp
    rw [hia, hib]
    exact hab'
  have hibval : ib.1 = ia.1 + 1 := by
    by_contra hne
    have hgap : ia.1 + 1 < ib.1 := by omega
    let k : Fin (c.1.length + 1) := ⟨ia.1 + 1, by omega⟩
    have hiak : ia < k := by
      apply Fin.mk_lt_mk.mpr
      exact Nat.lt_succ_self _
    have hkib : k < ib := by
      apply Fin.mk_lt_mk.mpr
      exact hgap
    have hbk : c.1.boundary k ∈ c.1.boundaries := by
      exact Finset.mem_map.mpr ⟨k, Finset.mem_univ _, rfl⟩
    have hak : factorizationPoint hxy co a'.1 a'.2 <
        factorizationPoint hxy co (c.1.boundary k) hbk := by
      apply (factorizationPoint_lt_iff hxy co a'.1 (c.1.boundary k) a'.2 hbk).mpr
      rw [← hia]
      exact c.1.boundary.strictMono hiak
    have hkb : factorizationPoint hxy co (c.1.boundary k) hbk <
        factorizationPoint hxy co b'.1 b'.2 := by
      apply (factorizationPoint_lt_iff hxy co (c.1.boundary k) b'.1 hbk b'.2).mpr
      rw [← hib]
      exact c.1.boundary.strictMono hkib
    have hle := hleast _ (factorizationPoint_mem hxy co (c.1.boundary k) hbk) hak
    exact (not_lt_of_ge hle) hkb
  rw [Q_isCover_iff_primitive]
  have hia_lt : ia.1 < c.1.blocks.length := by
    change ia.1 < c.1.length
    omega
  have hprim := c.2 (c.1.blocks[ia.1]'hia_lt) (List.getElem_mem hia_lt)
  have hdiff :
      (factorizationPoint hxy co b'.1 b'.2).1 -
        (factorizationPoint hxy co a'.1 a'.2).1 = (c.1.blocks[ia.1]'hia_lt) := by
    rw [factorizationPoint_val, factorizationPoint_val, ← hia, ← hib]
    change x.1 + c.1.sizeUpTo ib.1 - (x.1 + c.1.sizeUpTo ia.1) = c.1.blocks[ia.1]
    rw [hibval, c.1.sizeUpTo_succ hia_lt]
    omega
  rw [hdiff]
  exact hprim

/-- A saturated Hall chain reconstructs a primitive factorization. -/
lemma chainToComposition_blocks_primitive {S : NS} {x y : QType S} (hxy : x ≤ y)
    {s : Finset (QType S)} (hs : IsSaturatedChain x y s) :
    ∀ a ∈ (chainToCompositionAsSet hxy hs.1).toComposition.blocks, a ∈ S.primitives := by
  classical
  let c := chainToCompositionAsSet hxy hs.1
  change ∀ a ∈ c.blocks, a ∈ S.primitives
  rw [CompositionAsSet.blocks, List.forall_mem_ofFn_iff]
  intro i
  let i₀ : Fin c.boundaries.card := ⟨i.1, c.lt_length' i⟩
  let i₁ : Fin c.boundaries.card := ⟨i.1 + 1, c.lt_length i⟩
  have hb₀ : c.boundary i₀ ∈ c.boundaries := Finset.orderEmbOfFin_mem _ _ _
  have hb₁ : c.boundary i₁ ∈ c.boundaries := Finset.orderEmbOfFin_mem _ _ _
  rcases Finset.mem_image.mp hb₀ with ⟨t₀, ht₀, he₀⟩
  rcases Finset.mem_image.mp hb₁ with ⟨t₁, ht₁, he₁⟩
  have hpos := c.blocksFun_pos i
  have hlt : (c.boundary i₀).1 < (c.boundary i₁).1 := Nat.sub_pos_iff_lt.mp hpos
  have hlt' : chainBoundary hxy hs.1 t₀ < chainBoundary hxy hs.1 t₁ := by
    rw [he₀, he₁]
    exact hlt
  have hadj : ChainAdjacent s t₀.1 t₁.1 := by
    refine ⟨t₀.2, t₁.2, (chainPoint_lt_iff_boundary_lt hxy hs.1 t₀ t₁).mpr hlt', ?_⟩
    intro z hz htz
    let tz : {t // t ∈ s} := ⟨z, hz⟩
    have h0z : chainBoundary hxy hs.1 t₀ < chainBoundary hxy hs.1 tz :=
      (chainPoint_lt_iff_boundary_lt hxy hs.1 t₀ tz).mp htz
    have hbz : chainBoundary hxy hs.1 tz ∈ c.boundaries := by
      exact Finset.mem_image.mpr ⟨tz, Finset.mem_attach _ _, rfl⟩
    rcases (c.boundaries.orderIsoOfFin rfl).surjective
      ⟨chainBoundary hxy hs.1 tz, hbz⟩ with ⟨k, hk⟩
    have hek : c.boundary k = chainBoundary hxy hs.1 tz :=
      congrArg (fun z : {z // z ∈ c.boundaries} => z.1) hk
    have h0k : c.boundary i₀ < c.boundary k := by
      rw [← he₀, hek]
      exact h0z
    have hik : i₀ < k := (c.boundary.lt_iff_lt).mp h0k
    have hi1k : i₁ ≤ k := by
      apply Fin.mk_le_mk.mpr
      change i.1 < k.1 at hik
      exact Nat.succ_le_of_lt hik
    have hb1k := c.boundary.monotone hi1k
    have hb1z : chainBoundary hxy hs.1 t₁ ≤ chainBoundary hxy hs.1 tz := by
      rw [he₁, ← hek]
      exact hb1k
    exact (chainPoint_le_iff_boundary_le hxy hs.1 t₁ tz).mpr hb1z
  have hcov := hs.2 t₀.1 t₁.1 hadj
  have hprim := (Q_isCover_iff_primitive S t₀.1 t₁.1).mp hcov
  change (c.boundary i₁).1 - (c.boundary i₀).1 ∈ S.primitives
  rw [← he₀, ← he₁]
  have ht₀ := chainToSIcc_add_val hxy hs.1 t₀
  have ht₁ := chainToSIcc_add_val hxy hs.1 t₁
  change (chainToSIcc hxy hs.1 t₁).1.1 - (chainToSIcc hxy hs.1 t₀).1.1 ∈ S.primitives
  have heq : (chainToSIcc hxy hs.1 t₁).1.1 - (chainToSIcc hxy hs.1 t₀).1.1 =
      t₁.1.1 - t₀.1.1 := by omega
  rw [heq]
  exact hprim

/-- Reconstruct a primitive ordered factorization from a saturated chain. -/
noncomputable def saturatedChainToPrimitive {S : NS} {x y : QType S} (hxy : x ≤ y)
    {s : Finset (QType S)} (hs : IsSaturatedChain x y s) :
    PrimitiveFactorization S (y.1 - x.1) :=
  ⟨(chainToCompositionAsSet hxy hs.1).toComposition, chainToComposition_blocks_primitive hxy hs⟩

/-! ## The saturated-chain count -/

/-- Saturated chains in a Q-interval are equivalent to ordered factorizations
into primitive elements, including the empty factorization on the diagonal. -/
noncomputable def saturatedChainEquiv {S : NS} {x y : QType S} (hxy : x ≤ y) :
    PrimitiveFactorization S (y.1 - x.1) ≃ SaturatedChain (QType S) x y where
  toFun c := ⟨factorizationChain hxy (primitiveToOrdered c),
    primitive_factorizationChain_isSaturated hxy c⟩
  invFun s := saturatedChainToPrimitive hxy s.2
  left_inv c := by
    apply Subtype.ext
    have h := congrArg (fun z : OrderedFactorization S (y.1 - x.1) => z.1)
      (chainToFactorization_factorizationChain hxy (primitiveToOrdered c))
    exact h
  right_inv s := by
    apply Subtype.ext
    change factorizationChain hxy (chainToFactorization hxy s.2.1) = s.1
    exact factorizationChain_chainToFactorization hxy s.2.1

/-- **Paper 16, `cor:saturated`.**  The right-hand side includes all lengths;
in particular, the diagonal interval has the unique length-zero chain. -/
theorem cor_saturated (S : NS) (x y : QType S) (hxy : x ≤ y) :
    saturatedChainCount x y = primitiveFactorizationCount S (y.1 - x.1) := by
  classical
  exact (Fintype.card_congr (saturatedChainEquiv hxy)).symm

lemma primitiveFactorizationCount_zero (S : NS) : primitiveFactorizationCount S 0 = 1 := by
  classical
  rw [primitiveFactorizationCount, Fintype.card_eq_one_iff]
  let c0 : PrimitiveFactorization S 0 := ⟨⟨[], by simp, by simp⟩, by simp⟩
  refine ⟨c0, ?_⟩
  intro c
  apply Subtype.ext
  apply Composition.ext
  exact c.1.blocks_eq_nil.mpr rfl

lemma saturatedChainCount_self (S : NS) (x : QType S) :
    saturatedChainCount x x = 1 := by
  rw [cor_saturated S x x le_rfl]
  simp only [Nat.sub_self]
  exact primitiveFactorizationCount_zero S

end

end Paper16
end NumericalSemigroup
