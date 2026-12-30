import NumericalSemigroup.Paper16HeightLabel
import NumericalSemigroup.Paper16GraphLabels
import NumericalSemigroup.Paper16M4Chain
import NumericalSemigroup.Paper16M2IncidenceOrderIso
import NumericalSemigroup.AperyCertificate

/-!
# Two-generated numerical semigroups and chain Apéry posets

This module proves the two-generated part of Paper 16.  The first section is
independent of residue arithmetic: embedding dimension two implies that every
Apéry element is a multiple of the non-multiplicity primitive, so `Q(S)` is a
chain.  The second section constructs `⟨a,b⟩` with an explicit Apéry table and
transports the chain Möbius function from `ℕ`.
-/

open scoped BigOperators
open Finset

namespace NumericalSemigroup
namespace Paper16

noncomputable section

attribute [local instance] Classical.propDecidable Fintype.toLocallyFiniteOrder

/-- Every semigroup element is a finite sum of primitive elements. -/
lemma exists_primitive_sum (S : NS) {n : ℕ} (hn : n ∈ S) :
    ∃ l : List ℕ, (∀ g ∈ l, g ∈ S.primitives) ∧ l.sum = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn0 : n = 0
    · subst n
      exact ⟨[], by simp, rfl⟩
    have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
    by_cases hprim : S.IsPrimitive n
    · exact ⟨[n], by simpa using (S.mem_primitives).mpr hprim, by simp⟩
    · rw [NS.IsPrimitive] at hprim
      push Not at hprim
      obtain ⟨y, z, hyS, hzS, hypos, hzpos, heq⟩ := hprim hn hnpos
      have hylt : y < n := by omega
      have hzlt : z < n := by omega
      obtain ⟨ly, hly, hsumy⟩ := ih y hylt hyS
      obtain ⟨lz, hlz, hsumz⟩ := ih z hzlt hzS
      refine ⟨ly ++ lz, ?_, ?_⟩
      · intro g hg
        rcases List.mem_append.mp hg with hg | hg
        · exact hly g hg
        · exact hlz g hg
      · simp only [List.sum_append, hsumy, hsumz, heq]

/-- A list whose entries belong to a numerical semigroup has its sum in it. -/
lemma list_sum_mem (S : NS) {l : List ℕ} (hl : ∀ g ∈ l, g ∈ S) : l.sum ∈ S := by
  induction l with
  | nil => simpa using S.zero_mem
  | cons g t ih =>
      rw [List.sum_cons]
      exact S.add_mem (hl g (by simp)) (ih (fun u hu => hl u (by simp [hu])))

/-- If all entries of a list equal `b`, its sum is its length times `b`. -/
lemma list_sum_eq_length_mul {b : ℕ} {l : List ℕ} (hl : ∀ g ∈ l, g = b) :
    l.sum = l.length * b := by
  induction l with
  | nil => simp
  | cons g t ih =>
      have hg : g = b := hl g (by simp)
      have ht : ∀ u ∈ t, u = b := fun u hu => hl u (by simp [hu])
      simp only [List.sum_cons, List.length_cons, ih ht, hg, Nat.succ_mul]
      ac_rfl

/-- When `e(S)=2`, the primitives are the multiplicity and one other element. -/
lemma exists_primitive_pair_of_embeddingDim_two (S : NS) (he : S.embeddingDim = 2) :
    ∃ b : ℕ, S.primitives = {S.mult, b} := by
  have hcard : S.primitives.card = 2 := he
  obtain ⟨u, v, huv, hset⟩ := Finset.card_eq_two.mp hcard
  have hm : S.mult ∈ S.primitives := (S.mem_primitives).mpr S.isPrimitive_mult
  rw [hset] at hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with hm | hm
  · exact ⟨v, by simpa [hm] using hset⟩
  · refine ⟨u, ?_⟩
    rw [hset, hm]
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto

/-- Every positive multiple of a semigroup element belongs to the semigroup. -/
lemma nat_mul_mem (S : NS) {b : ℕ} (hb : b ∈ S) (k : ℕ) : k * b ∈ S := by
  induction k with
  | zero => simpa using S.zero_mem
  | succ k ih =>
      rw [Nat.succ_mul]
      exact S.add_mem ih hb

/-- **Paper 16, `prop:chain`, converse.**  Embedding dimension two forces the
Apéry poset to be a chain. -/
theorem prop_chain_converse (S : NS) (he : S.embeddingDim = 2) :
    ∀ x y : QType S, x ≤ y ∨ y ≤ x := by
  obtain ⟨b, hprims⟩ := exists_primitive_pair_of_embeddingDim_two S he
  have hbprim : b ∈ S.primitives := by rw [hprims]; simp
  have hbS : b ∈ S := ((S.mem_primitives).mp hbprim).1
  have hrepr (z : QType S) : ∃ k : ℕ, z.1 = k * b := by
    obtain ⟨l, hl, hsum⟩ := exists_primitive_sum S (Q_val_mem z)
    have hzsub : z.1 - S.mult ∉ S := by
      rcases ((S.mem_apery).mp z.2.1).2 with hlt | hnot
      · have := Q_val_gt_mult z
        omega
      · exact hnot
    have hmn : S.mult ∉ l := by
      intro hm
      have hremprim : ∀ g ∈ l.erase S.mult, g ∈ S.primitives := by
        intro g hg
        exact hl g (List.mem_of_mem_erase hg)
      have hremS : (l.erase S.mult).sum ∈ S := by
        apply list_sum_mem S
        intro g hg
        exact ((S.mem_primitives).mp (hremprim g hg)).1
      have hsplit : S.mult + (l.erase S.mult).sum = z.1 :=
        (List.sum_erase hm).trans hsum
      apply hzsub
      have heq : z.1 - S.mult = (l.erase S.mult).sum := by omega
      rw [heq]
      exact hremS
    have hallb : ∀ g ∈ l, g = b := by
      intro g hg
      have hgp := hl g hg
      rw [hprims] at hgp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hgp
      rcases hgp with hgm | hgb
      · exact False.elim (hmn (hgm ▸ hg))
      · exact hgb
    exact ⟨l.length, by rw [← hsum, list_sum_eq_length_mul hallb]⟩
  intro x y
  obtain ⟨i, hi⟩ := hrepr x
  obtain ⟨j, hj⟩ := hrepr y
  rcases le_total i j with hij | hji
  · left
    change SLe S x.1 y.1
    refine ⟨(j - i) * b, nat_mul_mem S hbS (j - i), ?_⟩
    rw [hi, hj, ← Nat.add_mul]
    congr 1
    omega
  · right
    change SLe S y.1 x.1
    refine ⟨(i - j) * b, nat_mul_mem S hbS (i - j), ?_⟩
    rw [hi, hj, ← Nat.add_mul]
    congr 1
    omega

/-- **Paper 16, `cor:uniquemin`.** -/
theorem cor_uniquemin (S : NS)
    (hmin : Fintype.card (MinType (QType S)) = 1) :
    S.embeddingDim = 2 ∧ ∀ x y : QType S, x ≤ y ∨ y ≤ x := by
  have he : S.embeddingDim = 2 := by
    rw [card_minType_QType] at hmin
    have hpos := embeddingDim_pos_real S
    omega
  exact ⟨he, prop_chain_converse S he⟩

/-! ## The explicit semigroup generated by two coprime integers -/

/-- The numerical semigroup generated by `a` and `b`, completed above `a*b`.
The Apéry-table theorem below shows that the added tail does not change the
usual semigroup `⟨a,b⟩` in any degree relevant to its Apéry poset. -/
def twoGenNS (a b : ℕ) (ha : 2 ≤ a) (hab : a < b) (hcop : Nat.Coprime a b) : NS :=
  AperyCertificate.ofGenerators a (by omega) ha [a,b]
    (by
      intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact le_rfl
      · exact le_of_lt hab)
    (by simp) (a * b) (by nlinarith) (by nlinarith)

/-- Membership in the completed two-generated semigroup. -/
lemma mem_twoGenNS (a b : ℕ) (ha : 2 ≤ a) (hab : a < b)
    (hcop : Nat.Coprime a b) {n : ℕ} :
    n ∈ twoGenNS a b ha hab hcop ↔
      AperyCertificate.InMonoid [a,b] n ∨ a * b ≤ n := Iff.rfl

/-- Its multiplicity is the smaller generator. -/
@[simp] theorem twoGenNS_mult (a b : ℕ) (ha : 2 ≤ a) (hab : a < b)
    (hcop : Nat.Coprime a b) : (twoGenNS a b ha hab hcop).mult = a := by
  unfold twoGenNS
  apply AperyCertificate.mult_ofGenerators

/-- Sums of `a` and `b` have exactly the expected pair representation. -/
lemma inMonoid_pair_iff {a b n : ℕ} :
    AperyCertificate.InMonoid [a,b] n ↔ ∃ x y : ℕ, x * a + y * b = n := by
  constructor
  · rintro ⟨l, hl, rfl⟩
    induction l with
    | nil => exact ⟨0, 0, by simp⟩
    | cons g t ih =>
        have hg : g = a ∨ g = b := by
          simpa only [List.mem_cons, List.not_mem_nil, or_false] using hl g (by simp)
        have ht : ∀ u ∈ t, u ∈ [a,b] := by
          intro u hu
          exact hl u (by simp [hu])
        obtain ⟨x, y, hxy⟩ := ih ht
        rcases hg with rfl | rfl
        · refine ⟨x + 1, y, ?_⟩
          simp only [List.sum_cons, Nat.add_mul]
          omega
        · refine ⟨x, y + 1, ?_⟩
          simp only [List.sum_cons, Nat.add_mul]
          omega
  · rintro ⟨x, y, rfl⟩
    refine ⟨List.replicate x a ++ List.replicate y b, ?_, ?_⟩
    · intro g hg
      rcases List.mem_append.mp hg with hg | hg
      · have hga : g = a := List.eq_of_mem_replicate hg
        simp [hga]
      · have hgb : g = b := List.eq_of_mem_replicate hg
        simp [hgb]
    · simp only [List.sum_append, List.sum_replicate, nsmul_eq_mul, Nat.cast_id]

/-- Every multiple of `b` belongs to `twoGenNS a b`. -/
lemma mul_b_mem_twoGenNS (a b : ℕ) (ha : 2 ≤ a) (hab : a < b)
    (hcop : Nat.Coprime a b) (i : ℕ) : i * b ∈ twoGenNS a b ha hab hcop := by
  apply (mem_twoGenNS a b ha hab hcop).mpr
  left
  apply (inMonoid_pair_iff).mpr
  exact ⟨0, i, by simp⟩

/-- The residue of `i*b` modulo `a` is represented by this index in `ZMod a`. -/
def twoGenIndex (a b r : ℕ) : ℕ :=
  ((r : ZMod a) * (b : ZMod a)⁻¹).val

/-- The candidate Apéry value attached to residue `r`. -/
def twoGenAperyValue (a b r : ℕ) : ℕ := twoGenIndex a b r * b

lemma twoGenIndex_lt {a b r : ℕ} (ha : 0 < a) : twoGenIndex a b r < a := by
  letI : NeZero a := ⟨Nat.ne_of_gt ha⟩
  exact ZMod.val_lt _

/-- Multiplication by `b` undoes the modular inverse in `twoGenIndex`. -/
lemma cast_twoGenAperyValue {a b : ℕ} (ha : 0 < a) (hcop : Nat.Coprime a b) (r : ℕ) :
    (twoGenAperyValue a b r : ZMod a) = (r : ZMod a) := by
  letI : NeZero a := ⟨Nat.ne_of_gt ha⟩
  simp only [twoGenAperyValue, twoGenIndex, Nat.cast_mul, ZMod.natCast_zmod_val]
  calc
    (r : ZMod a) * (b : ZMod a)⁻¹ * (b : ZMod a) =
        (r : ZMod a) * ((b : ZMod a)⁻¹ * (b : ZMod a)) := by rw [mul_assoc]
    _ = (r : ZMod a) * ((b : ZMod a) * (b : ZMod a)⁻¹) := by
      rw [mul_comm ((b : ZMod a)⁻¹) (b : ZMod a)]
    _ = (r : ZMod a) := by rw [ZMod.coe_mul_inv_eq_one b hcop.symm, mul_one]

/-- The index of the residue of `i*b` is `i` itself when `i<a`. -/
lemma twoGenIndex_mul_mod {a b i : ℕ} (ha : 0 < a) (hcop : Nat.Coprime a b)
    (hi : i < a) : twoGenIndex a b ((i * b) % a) = i := by
  letI : NeZero a := ⟨Nat.ne_of_gt ha⟩
  have h := cast_twoGenAperyValue (b := b) ha hcop ((i * b) % a)
  have hmodcast : (((i * b) % a : ℕ) : ZMod a) = ((i * b : ℕ) : ZMod a) := by
    rw [ZMod.natCast_eq_natCast_iff]
    simp [Nat.ModEq]
  rw [hmodcast] at h
  simp only [twoGenAperyValue, Nat.cast_mul] at h
  have hcancel := congrArg (fun z : ZMod a => z * (b : ZMod a)⁻¹) h
  have hidx : (twoGenIndex a b ((i * b) % a) : ZMod a) = (i : ZMod a) := by
    simpa only [mul_assoc, ZMod.coe_mul_inv_eq_one b hcop.symm, mul_one] using hcancel
  have hmod := (ZMod.natCast_eq_natCast_iff _ _ a).mp hidx
  change twoGenIndex a b ((i * b) % a) % a = i % a at hmod
  rwa [Nat.mod_eq_of_lt (twoGenIndex_lt (b := b) ha), Nat.mod_eq_of_lt hi] at hmod

/-- The candidate values form an Apéry table for `twoGenNS`. -/
theorem twoGen_isAperyTable (a b : ℕ) (ha : 2 ≤ a) (hab : a < b)
    (hcop : Nat.Coprime a b) :
    AperyCertificate.IsAperyTable (twoGenNS a b ha hab hcop)
      (twoGenAperyValue a b) := by
  have ha0 : 0 < a := by omega
  have hb0 : 0 < b := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    rw [twoGenNS_mult] at hr
    exact mul_b_mem_twoGenNS a b ha hab hcop (twoGenIndex a b r)
  · intro r hr
    rw [twoGenNS_mult] at hr
    have hcast := cast_twoGenAperyValue (b := b) ha0 hcop r
    have hmod := (ZMod.natCast_eq_natCast_iff _ _ a).mp hcast
    change twoGenAperyValue a b r % a = r % a at hmod
    rw [twoGenNS_mult]
    simpa only [Nat.mod_eq_of_lt hr] using hmod
  · intro r hr
    rw [twoGenNS_mult] at hr
    by_cases hsmall : twoGenAperyValue a b r < a
    · exact Or.inl (by simpa only [twoGenNS_mult] using hsmall)
    · apply Or.inr
      rw [twoGenNS_mult]
      intro hmem
      have hle : a ≤ twoGenAperyValue a b r := by omega
      have hindexlt : twoGenIndex a b r < a := twoGenIndex_lt (b := b) ha0
      have hvaluel : twoGenAperyValue a b r < a * b := by
        exact (Nat.mul_lt_mul_right hb0).mpr hindexlt
      rcases (mem_twoGenNS a b ha hab hcop).mp hmem with hrep | htail
      · obtain ⟨x, y, hxy⟩ := (inMonoid_pair_iff).mp hrep
        have hylt : y < twoGenIndex a b r := by
          by_contra hnot
          have hiy : twoGenIndex a b r ≤ y := by omega
          have hmul := Nat.mul_le_mul_right b hiy
          dsimp only [twoGenAperyValue] at hxy hle
          omega
        have hnat : x * a + y * b + a = twoGenIndex a b r * b := by
          dsimp only [twoGenAperyValue] at hxy hle
          omega
        have hz := congrArg (fun n : ℕ => (n : ZMod a)) hnat
        simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero,
          zero_add] at hz
        have hcancel := congrArg (fun z : ZMod a => z * (b : ZMod a)⁻¹) hz
        have hyi : (y : ZMod a) = (twoGenIndex a b r : ZMod a) := by
          simpa only [mul_assoc, ZMod.coe_mul_inv_eq_one b hcop.symm, mul_one] using hcancel
        have hmod := (ZMod.natCast_eq_natCast_iff _ _ a).mp hyi
        change y % a = twoGenIndex a b r % a at hmod
        have hya : y < a := lt_trans hylt hindexlt
        rw [Nat.mod_eq_of_lt hya, Nat.mod_eq_of_lt hindexlt] at hmod
        omega
      · omega

/-- The Apéry set consists exactly of `0,b,…,(a-1)b`. -/
theorem twoGenNS_apery (a b : ℕ) (ha : 2 ≤ a) (hab : a < b)
    (hcop : Nat.Coprime a b) :
    (twoGenNS a b ha hab hcop).apery =
      (Finset.range a).image (fun i => i * b) := by
  have ha0 : 0 < a := by omega
  rw [AperyCertificate.apery_eq_image (twoGen_isAperyTable a b ha hab hcop),
    twoGenNS_mult]
  ext x
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨twoGenIndex a b r, twoGenIndex_lt (b := b) ha0, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    refine ⟨(i * b) % a, Nat.mod_lt _ ha0, ?_⟩
    rw [twoGenAperyValue, twoGenIndex_mul_mod ha0 hcop hi]

/-- Membership in the Apéry set in terms of the coefficient of `b`. -/
lemma mem_twoGenNS_apery_iff (a b : ℕ) (ha : 2 ≤ a) (hab : a < b)
    (hcop : Nat.Coprime a b) {x : ℕ} :
    x ∈ (twoGenNS a b ha hab hcop).apery ↔ ∃ i < a, i * b = x := by
  rw [twoGenNS_apery a b ha hab hcop]
  simp only [Finset.mem_image, Finset.mem_range]

/-! ## The Apéry chain and its Möbius function -/

/-- Indices `1,…,a-1` of the nonzero Apéry elements. -/
abbrev TwoGenIndexType (a : ℕ) := {i : ℕ // i ∈ Finset.Ico 1 a}

/-- The `i`-th nonzero Apéry element, namely `i*b`. -/
def twoGenQ (a b : ℕ) (ha : 2 ≤ a) (hab : a < b) (hcop : Nat.Coprime a b)
    (i : TwoGenIndexType a) : QType (twoGenNS a b ha hab hcop) := by
  have hb0 : 0 < b := by omega
  have hi := Finset.mem_Ico.mp i.2
  refine ⟨i.1 * b, ?_, ?_⟩
  · exact (mem_twoGenNS_apery_iff a b ha hab hcop).mpr ⟨i.1, hi.2, rfl⟩
  · exact Nat.ne_of_gt (Nat.mul_pos (by omega) hb0)

@[simp] lemma twoGenQ_val (a b : ℕ) (ha : 2 ≤ a) (hab : a < b)
    (hcop : Nat.Coprime a b) (i : TwoGenIndexType a) :
    (twoGenQ a b ha hab hcop i).1 = i.1 * b := rfl

/-- The nonzero Apéry poset is order-isomorphic to `1,…,a-1`. -/
def twoGenQOrderIso (a b : ℕ) (ha : 2 ≤ a) (hab : a < b)
    (hcop : Nat.Coprime a b) :
    TwoGenIndexType a ≃o QType (twoGenNS a b ha hab hcop) := by
  have hb0 : 0 < b := by omega
  let f := twoGenQ a b ha hab hcop
  have hf_inj : Function.Injective f := by
    intro i j hij
    apply Subtype.ext
    apply Nat.mul_right_cancel hb0
    exact congrArg (fun z : QType (twoGenNS a b ha hab hcop) => z.1) hij
  have hf_surj : Function.Surjective f := by
    intro x
    obtain ⟨i, hia, hib⟩ :=
      (mem_twoGenNS_apery_iff a b ha hab hcop).mp x.2.1
    have hi0 : 0 < i := by
      by_contra hnot
      have hi : i = 0 := by omega
      subst i
      simp only [Nat.zero_mul] at hib
      exact x.2.2 hib.symm
    let ix : TwoGenIndexType a := ⟨i, Finset.mem_Ico.mpr ⟨hi0, hia⟩⟩
    refine ⟨ix, ?_⟩
    apply Subtype.ext
    exact hib
  refine { toEquiv := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩, map_rel_iff' := ?_ }
  intro i j
  change (f i ≤ f j) ↔ i ≤ j
  constructor
  · intro hij
    apply Subtype.coe_le_coe.mp
    apply Nat.le_of_mul_le_mul_right (c := b) _ hb0
    exact SLe_le hij
  · intro hij
    change SLe (twoGenNS a b ha hab hcop) (i.1 * b) (j.1 * b)
    refine ⟨(j.1 - i.1) * b,
      mul_b_mem_twoGenNS a b ha hab hcop (j.1 - i.1), ?_⟩
    rw [← Nat.add_mul]
    congr 1
    have hij' : i.1 ≤ j.1 := Subtype.coe_le_coe.mpr hij
    omega

@[simp] lemma twoGenQOrderIso_apply (a b : ℕ) (ha : 2 ≤ a) (hab : a < b)
    (hcop : Nat.Coprime a b) (i : TwoGenIndexType a) :
    twoGenQOrderIso a b ha hab hcop i = twoGenQ a b ha hab hcop i := rfl

/-- The Apéry poset of a two-generated semigroup is a chain. -/
theorem twoGenQ_chain (a b : ℕ) (ha : 2 ≤ a) (hab : a < b)
    (hcop : Nat.Coprime a b) :
    ∀ x y : QType (twoGenNS a b ha hab hcop), x ≤ y ∨ y ≤ x := by
  intro x y
  let e := twoGenQOrderIso a b ha hab hcop
  rcases le_total (e.symm x) (e.symm y) with hxy | hyx
  · left
    have h := e.monotone hxy
    simpa only [OrderIso.apply_symm_apply] using h
  · right
    have h := e.monotone hyx
    simpa only [OrderIso.apply_symm_apply] using h

/-- Transport of `Paper16.mu_nat` to the nonzero Apéry elements. -/
theorem prop_twogen_mu (a b : ℕ) (ha : 2 ≤ a) (hab : a < b)
    (hcop : Nat.Coprime a b) (i j : TwoGenIndexType a) :
    muQ (twoGenNS a b ha hab hcop) (twoGenQ a b ha hab hcop i)
      (twoGenQ a b ha hab hcop j) =
        if i.1 = j.1 then 1 else if j.1 = i.1 + 1 then -1 else 0 := by
  classical
  have hconvex : ∀ ⦃u v x : ℕ⦄, u ≤ x → x ≤ v →
      u ∈ Finset.Ico 1 a → v ∈ Finset.Ico 1 a → x ∈ Finset.Ico 1 a := by
    intro u v x hux hxv hu hv
    simp only [Finset.mem_Ico] at hu hv ⊢
    omega
  change (IncidenceAlgebra.mu ℤ)
    (twoGenQOrderIso a b ha hab hcop i) (twoGenQOrderIso a b ha hab hcop j) = _
  rw [IncidenceAlgebra.mu_orderIso]
  rw [IncidenceAlgebra.mu_subtype_of_ordConvex
    (fun n : ℕ => n ∈ Finset.Ico 1 a) hconvex]
  exact _root_.Paper16.mu_nat i.1 j.1

/-- A chain Apéry poset has type one. -/
theorem type_eq_one_of_chain (S : NS)
    (hchain : ∀ x y : QType S, x ≤ y ∨ y ≤ x) : type S = 1 := by
  classical
  let Q := QType S
  have hnonempty : Nonempty Q := by
    have hm := S.mult_ge_two
    have hcard := Q_card S
    have : 0 < Fintype.card Q := by rw [hcard]; omega
    exact Fintype.card_pos_iff.mp this
  obtain ⟨x0⟩ := hnonempty
  obtain ⟨M, -, hMmax⟩ :=
    Finite.exists_le_maximal (p := fun _ : Q => True) (a := x0) trivial
  have hMpred : ∀ y : Q, M ≤ y → y = M := by
    intro y hy
    exact le_antisymm (hMmax.2 trivial hy) hy
  let Mmax : MaxType Q := ⟨M, hMpred⟩
  have hsub : Subsingleton (MaxType Q) := by
    constructor
    intro u v
    rcases hchain u.1 v.1 with huv | hvu
    · have h : v.1 = u.1 := u.2 v.1 huv
      exact Subtype.ext h.symm
    · have h : u.1 = v.1 := v.2 u.1 hvu
      exact Subtype.ext h
  have hcard : Fintype.card (MaxType Q) = 1 := by
    rw [Fintype.card_eq_one_iff]
    exact ⟨Mmax, fun y => Subsingleton.elim y Mmax⟩
  change type S = 1
  rw [← card_maximalQ_eq_type, ← card_maxType_QType]
  exact hcard

/-- The embedding dimension of the explicit two-generated semigroup is two. -/
@[simp] theorem twoGenNS_embeddingDim (a b : ℕ) (ha : 2 ≤ a) (hab : a < b)
    (hcop : Nat.Coprime a b) : (twoGenNS a b ha hab hcop).embeddingDim = 2 :=
  prop_chain_chain_to_two _ (twoGenQ_chain a b ha hab hcop)

/-- **Paper 16, `prop:twogen`**: the chain order, all Möbius values, and the
vanishing reduced Möbius value for `S=⟨a,b⟩`. -/
theorem prop_twogen (a b : ℕ) (ha : 2 ≤ a) (hab : a < b)
    (hcop : Nat.Coprime a b) :
    (∀ x y : QType (twoGenNS a b ha hab hcop), x ≤ y ∨ y ≤ x) ∧
    (∀ i j : TwoGenIndexType a,
      muQ (twoGenNS a b ha hab hcop) (twoGenQ a b ha hab hcop i)
        (twoGenQ a b ha hab hcop j) =
          if i.1 = j.1 then 1 else if j.1 = i.1 + 1 then -1 else 0) ∧
    muHat (P := QType (twoGenNS a b ha hab hcop)) = 0 := by
  have hchain := twoGenQ_chain a b ha hab hcop
  have htype : type (twoGenNS a b ha hab hcop) = 1 := type_eq_one_of_chain _ hchain
  exact ⟨hchain, prop_twogen_mu a b ha hab hcop,
    (thm_typeone _ htype).2.1⟩

/-- **Paper 16, `cor:two`**. -/
theorem cor_two (a b : ℕ) (ha : 2 ≤ a) (hab : a < b)
    (hcop : Nat.Coprime a b) :
    (∀ x y : QType (twoGenNS a b ha hab hcop), x ≤ y ∨ y ≤ x) ∧
    type (twoGenNS a b ha hab hcop) = 1 ∧
    (twoGenNS a b ha hab hcop).eliahouVertices.card = a - 2 := by
  have hchain := twoGenQ_chain a b ha hab hcop
  have htype : type (twoGenNS a b ha hab hcop) = 1 := type_eq_one_of_chain _ hchain
  refine ⟨hchain, htype, ?_⟩
  rw [(thm_vertices _).2, twoGenNS_mult, htype]
  omega

end

end Paper16
end NumericalSemigroup
