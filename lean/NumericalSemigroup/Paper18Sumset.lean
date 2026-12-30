import NumericalSemigroup.Paper28CarryKunz

/-!
# Paper 18: extremal sumsets, the wrap bound, and the depth-four criterion

The classical Kneser input is kept as an explicit hypothesis.  The wrap bound
is proved unconditionally.  The printed depth-four statement is false: the
correct target is the cumulative level set `Lcum S 3`; an explicit numerical
semigroup below refutes the version which excludes level zero.
-/

open scoped Pointwise

namespace NumericalSemigroup
namespace Paper18Construction

open Sumsets

/-- Coset-first enumeration of an initial segment of canonical residues. -/
def liftIndex (h g n : ℕ) : ℕ := n % h * g + n / h

lemma div_lt_of_lt_mul' {n h g : ℕ} (hn : n < h * g) : n / h < g := by
  apply Nat.div_lt_of_lt_mul
  simpa [Nat.mul_comm] using hn

lemma liftIndex_lt {h g n : ℕ} (hh : 0 < h) (hg : 0 < g)
    (hn : n < h * g) : liftIndex h g n < h * g := by
  have hmod : n % h < h := Nat.mod_lt _ hh
  have hdiv : n / h < g := div_lt_of_lt_mul' hn
  have h1 : n % h * g ≤ (h - 1) * g :=
    Nat.mul_le_mul_right g (by omega)
  have h2 : n / h ≤ g - 1 := by omega
  have hle : liftIndex h g n ≤ (h - 1) * g + (g - 1) :=
    Nat.add_le_add h1 h2
  have hid : (h - 1) * g + (g - 1) + 1 = h * g := by
    rw [Nat.sub_mul]
    have hgm : g ≤ h * g := by
      calc g = 1 * g := by simp
        _ ≤ h * g := Nat.mul_le_mul_right g hh
    omega
  omega

lemma liftIndex_div {h g n : ℕ} (_hh : 0 < h) (hg : 0 < g)
    (hn : n < h * g) : liftIndex h g n / g = n % h := by
  have hdiv : n / h < g := div_lt_of_lt_mul' hn
  unfold liftIndex
  rw [Nat.mul_comm (n % h) g, Nat.mul_add_div hg, Nat.div_eq_of_lt hdiv,
    Nat.add_zero]

lemma liftIndex_mod {h g n : ℕ} (_hh : 0 < h) (_hg : 0 < g)
    (hn : n < h * g) : liftIndex h g n % g = n / h := by
  have hdiv : n / h < g := div_lt_of_lt_mul' hn
  unfold liftIndex
  rw [Nat.mul_comm (n % h) g, Nat.mul_add_mod, Nat.mod_eq_of_lt hdiv]

lemma liftIndex_injective {h g : ℕ} (hh : 0 < h) (hg : 0 < g) :
    Set.InjOn (liftIndex h g) {n | n < h * g} := by
  intro x hx y hy heq
  have hq := congrArg (fun z => z / g) heq
  have hr := congrArg (fun z => z % g) heq
  rw [liftIndex_div hh hg hx, liftIndex_div hh hg hy] at hq
  rw [liftIndex_mod hh hg hx, liftIndex_mod hh hg hy] at hr
  calc
    x = h * (x / h) + x % h := (Nat.div_add_mod x h).symm
    _ = h * (y / h) + y % h := by rw [hq, hr]
    _ = y := Nat.div_add_mod y h

/-- The lifted finite set, before reduction modulo `m = h*g`. -/
def blockSet (h g a : ℕ) : Finset ℕ :=
  (Finset.range a).image (liftIndex h g)

lemma mem_blockSet {h g a x : ℕ} :
    x ∈ blockSet h g a ↔ ∃ n < a, liftIndex h g n = x := by
  simp [blockSet]

lemma blockSet_card {h g a : ℕ} (hh : 0 < h) (hg : 0 < g)
    (ha : a ≤ h * g) : (blockSet h g a).card = a := by
  classical
  rw [blockSet, Finset.card_image_of_injOn]
  · exact Finset.card_range a
  · exact (liftIndex_injective hh hg).mono (by
      intro x hx
      have hx' : x < a := by simpa using hx
      exact lt_of_lt_of_le hx' ha)

lemma blockSet_lt {h g a x : ℕ} (hh : 0 < h) (hg : 0 < g)
    (ha : a ≤ h * g) (hx : x ∈ blockSet h g a) : x < h * g := by
  rcases (mem_blockSet.mp hx) with ⟨n, hn, rfl⟩
  exact liftIndex_lt hh hg (lt_of_lt_of_le hn ha)

lemma ceilDiv_eq_pred_div_add_one {a h : ℕ} (ha : 1 ≤ a) (hh : 0 < h) :
    (a + h - 1) / h = (a - 1) / h + 1 := by
  have hle : h ≤ a + h - 1 := by omega
  rw [Nat.div_eq_sub_div hh hle]
  congr 2
  omega

lemma div_lt_ceilDiv {a x h : ℕ} (ha : 1 ≤ a) (hh : 0 < h) (hx : x < a) :
    x / h < (a + h - 1) / h := by
  rw [ceilDiv_eq_pred_div_add_one ha hh]
  have hle : x / h ≤ (a - 1) / h := Nat.div_le_div_right (by omega)
  omega

lemma ceilDiv_pos {a h : ℕ} (ha : 1 ≤ a) (hh : 0 < h) :
    0 < (a + h - 1) / h := by
  rw [ceilDiv_eq_pred_div_add_one ha hh]
  exact Nat.zero_lt_succ _

/-- In the non-wrapping quotient case, every lifted sum is determined by its
small quotient class and its coordinate inside a fibre of size `h`. -/
lemma card_sumsetMod_blockSet {h g a b : ℕ}
    (hh : 0 < h) (hg : 0 < g) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (_ha_le : a ≤ h * g) (_hb_le : b ≤ h * g)
    (hcase : (a + h - 1) / h + (b + h - 1) / h - 1 < g) :
    (sumsetMod (h * g) (blockSet h g a) (blockSet h g b)).card ≤
      h * ((a + h - 1) / h + (b + h - 1) / h - 1) := by
  let K := (a + h - 1) / h + (b + h - 1) / h - 1
  let F : ℕ → ℕ × ℕ := fun z => (z % g, z / g)
  have hmaps : Set.MapsTo F
      (↑(sumsetMod (h * g) (blockSet h g a) (blockSet h g b)) : Set ℕ)
      (↑((Finset.range K) ×ˢ (Finset.range h)) : Set (ℕ × ℕ)) := by
    intro z hz
    change z ∈ sumsetMod (h * g) (blockSet h g a) (blockSet h g b) at hz
    rw [mem_sumsetMod] at hz
    rcases hz with ⟨x, hx, y, hy, rfl⟩
    rcases mem_blockSet.mp hx with ⟨u, hu, rfl⟩
    rcases mem_blockSet.mp hy with ⟨v, hv, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
    dsimp [F]
    have hua : u / h < (a + h - 1) / h := div_lt_ceilDiv ha hh hu
    have hvb : v / h < (b + h - 1) / h := div_lt_ceilDiv hb hh hv
    have ha' : 0 < (a + h - 1) / h := ceilDiv_pos ha hh
    have hb' : 0 < (b + h - 1) / h := ceilDiv_pos hb hh
    have hkK : u / h + v / h < K := by
      dsimp [K]
      omega
    have hkg : u / h + v / h < g := hkK.trans hcase
    have hgdvd : g ∣ h * g := ⟨h, Nat.mul_comm h g⟩
    have hmod : (liftIndex h g u + liftIndex h g v) % (h * g) % g =
        (u / h + v / h) % g := by
      rw [Nat.mod_mod_of_dvd _ hgdvd]
      unfold liftIndex
      rw [show u % h * g + u / h + (v % h * g + v / h) =
          g * (u % h + v % h) + (u / h + v / h) by ring]
      exact Nat.mul_add_mod g (u % h + v % h) (u / h + v / h)
    constructor
    · rw [hmod, Nat.mod_eq_of_lt hkg]
      exact hkK
    · apply Nat.div_lt_of_lt_mul
      have hlt := Nat.mod_lt (liftIndex h g u + liftIndex h g v) (Nat.mul_pos hh hg)
      simpa [Nat.mul_comm] using hlt
  have hinj : Set.InjOn F
      (↑(sumsetMod (h * g) (blockSet h g a) (blockSet h g b)) : Set ℕ) := by
    intro z hz w hw heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    dsimp [F] at h1 h2
    calc
      z = g * (z / g) + z % g := (Nat.div_add_mod z g).symm
      _ = g * (w / g) + w % g := by rw [h1, h2]
      _ = w := Nat.div_add_mod w g
  have hc := Finset.card_le_card_of_injOn F hmaps hinj
  rw [Finset.card_product, Finset.card_range, Finset.card_range] at hc
  simpa [K, Nat.mul_comm] using hc

/-- The lifted construction has sumset at most the capped divisor term. -/
lemma card_sumsetMod_blockSet_le_min {h g a b : ℕ}
    (hh : 0 < h) (hg : 0 < g) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (ha_le : a ≤ h * g) (hb_le : b ≤ h * g) :
    (sumsetMod (h * g) (blockSet h g a) (blockSet h g b)).card ≤
      min (h * g) (h * ((a + h - 1) / h + (b + h - 1) / h - 1)) := by
  by_cases hcase : (a + h - 1) / h + (b + h - 1) / h - 1 < g
  · rw [min_eq_right (Nat.mul_le_mul_left h (Nat.le_of_lt hcase))]
    exact card_sumsetMod_blockSet hh hg ha hb ha_le hb_le hcase
  · have hsub : sumsetMod (h * g) (blockSet h g a) (blockSet h g b) ⊆
        Finset.range (h * g) := by
      intro z hz
      rw [mem_sumsetMod] at hz
      rcases hz with ⟨x, hx, y, hy, rfl⟩
      exact Finset.mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos hh hg))
    have hc := Finset.card_le_card hsub
    rw [Finset.card_range] at hc
    have hmle : h * g ≤ h * ((a + h - 1) / h + (b + h - 1) / h - 1) :=
      Nat.mul_le_mul_left h (by omega)
    rw [min_eq_left hmle]
    exact hc

/-- For each positive divisor `h ∣ m`, the paper's lifted-progression
construction is realized by explicit canonical residue sets. -/
lemma exists_blockSet_sumset {m a b h : ℕ}
    (hh : 0 < h) (hd : h ∣ m) (ha : 1 ≤ a) (ham : a ≤ m)
    (hb : 1 ≤ b) (hbm : b ≤ m) :
    ∃ X Y : Finset ℕ, X.card = a ∧ Y.card = b ∧
      (∀ x ∈ X, x < m) ∧ (∀ y ∈ Y, y < m) ∧
      (sumsetMod m X Y).card ≤
        min m (h * ((a + h - 1) / h + (b + h - 1) / h - 1)) := by
  let g := m / h
  have hm : 0 < m := ha.trans ham
  have hmul : h * g = m := Nat.mul_div_cancel' hd
  have hg : 0 < g := Nat.div_pos (Nat.le_of_dvd hm hd) hh
  have ha_le : a ≤ h * g := by rw [hmul]; exact ham
  have hb_le : b ≤ h * g := by rw [hmul]; exact hbm
  refine ⟨blockSet h g a, blockSet h g b,
    blockSet_card hh hg ha_le, blockSet_card hh hg hb_le, ?_, ?_, ?_⟩
  · intro x hx
    rw [← hmul]
    exact blockSet_lt hh hg ha_le hx
  · intro y hy
    rw [← hmul]
    exact blockSet_lt hh hg hb_le hy
  · rw [← hmul]
    exact card_sumsetMod_blockSet_le_min hh hg ha hb ha_le hb_le

end Paper18Construction
end NumericalSemigroup

namespace NumericalSemigroup
namespace Paper18

open AperyCertificate
open Sumsets
open Paper18Construction

attribute [local instance] Classical.propDecidable

/-! The arithmetic extremal function and its Kneser hypotheses are adapted
from `Paper28KneserLevel`; they are repeated here so this module has no stale
olean dependency. -/

/-- Positive divisors of `m`, represented by a finite set. -/
def divFinset (m : ℕ) : Finset ℕ :=
  (Finset.range (m + 1)).filter (fun d => d ∣ m)

lemma mem_divFinset {m d : ℕ} :
    d ∈ divFinset m ↔ d < m + 1 ∧ d ∣ m := by
  simp [divFinset, Finset.mem_filter, Finset.mem_range]

lemma one_mem_divFinset {m : ℕ} (hm : 0 < m) : 1 ∈ divFinset m := by
  rw [mem_divFinset]
  exact ⟨Nat.succ_lt_succ hm, one_dvd m⟩

/-- The summand indexed by a subgroup order `h`. -/
def muTerm (_m a b h : ℕ) : ℕ :=
  h * ((a + h - 1) / h + (b + h - 1) / h - 1)

/-- `min(m, min_{h ∣ m} h(⌈a/h⌉+⌈b/h⌉-1))`. -/
noncomputable def mu (m a b : ℕ) : ℕ :=
  if hm : m = 0 then 0 else
    min m (((divFinset m).image (muTerm m a b)).min'
      ⟨muTerm m a b 1,
        Finset.mem_image.mpr ⟨1, one_mem_divFinset (Nat.pos_of_ne_zero hm), rfl⟩⟩)

/-- The recalled lower-bound half of Kneser's theorem. -/
def KneserLowerZMod (m : ℕ) : Prop :=
  ∀ X Y : Finset (ZMod m), X.Nonempty → Y.Nonempty →
    mu m X.card Y.card ≤ (X + Y).card

/-- The recalled full extremal formula. -/
def KneserMinFormula (m : ℕ) : Prop :=
  ∀ a b : ℕ, 1 ≤ a → a ≤ m → 1 ≤ b → b ≤ m →
    (∀ X Y : Finset (ZMod m), X.Nonempty → Y.Nonempty →
      X.card = a → Y.card = b → mu m a b ≤ (X + Y).card) ∧
    (∃ X Y : Finset (ZMod m), X.Nonempty ∧ Y.Nonempty ∧
      X.card = a ∧ Y.card = b ∧ (X + Y).card = mu m a b)

/-- The recalled lower bound in canonical natural-number residues. -/
def KneserBoundNat (m : ℕ) : Prop :=
  ∀ X Y : Finset ℕ, (∀ x ∈ X, x < m) → (∀ y ∈ Y, y < m) →
    X.Nonempty → Y.Nonempty →
    mu m X.card Y.card ≤ (sumsetMod m X Y).card

/-- Some positive divisor attains the finite minimum defining `mu`. -/
lemma exists_muTerm_eq_mu {m a b : ℕ} (hm : 0 < m) :
    ∃ h : ℕ, 0 < h ∧ h ∣ m ∧ mu m a b = min m (muTerm m a b h) := by
  classical
  unfold mu
  rw [dif_neg (Nat.ne_of_gt hm)]
  have hne : ((divFinset m).image (muTerm m a b)).Nonempty :=
    ⟨muTerm m a b 1, Finset.mem_image.mpr
      ⟨1, one_mem_divFinset hm, rfl⟩⟩
  have hmem := Finset.min'_mem ((divFinset m).image (muTerm m a b)) hne
  rcases Finset.mem_image.mp hmem with ⟨h, hh, heq⟩
  have hd : h ∣ m := (mem_divFinset.mp hh).2
  refine ⟨h, Nat.pos_of_dvd_of_pos hd hm, hd, ?_⟩
  rw [← heq]

/-- Natural canonical residues embedded in `ZMod m`. -/
noncomputable def castResidues (m : ℕ) (X : Finset ℕ) : Finset (ZMod m) :=
  X.image (fun x : ℕ => (x : ZMod m))

lemma card_castResidues {m : ℕ} {X : Finset ℕ}
    (hX : ∀ x ∈ X, x < m) : (castResidues m X).card = X.card := by
  classical
  unfold castResidues
  apply Finset.card_image_of_injOn
  intro x hx y hy heq
  have hxm : x < m := hX x (by simpa using hx)
  have hym : y < m := hX y (by simpa using hy)
  have hv := congrArg ZMod.val heq
  rwa [ZMod.val_natCast_of_lt hxm, ZMod.val_natCast_of_lt hym] at hv

lemma castResidues_add (m : ℕ) (X Y : Finset ℕ) :
    castResidues m X + castResidues m Y =
      castResidues m (sumsetMod m X Y) := by
  classical
  ext z
  simp only [Finset.mem_add, castResidues, Finset.mem_image]
  constructor
  · rintro ⟨x, ⟨u, hu, rfl⟩, y, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨(u + v) % m, mem_sumsetMod.mpr ⟨u, hu, v, hv, rfl⟩, ?_⟩
    rw [ZMod.natCast_mod, Nat.cast_add]
  · rintro ⟨t, ht, rfl⟩
    rcases mem_sumsetMod.mp ht with ⟨u, hu, v, hv, rfl⟩
    refine ⟨u, ⟨u, hu, rfl⟩, v, ⟨v, hv, rfl⟩, ?_⟩
    rw [← Nat.cast_add, ← ZMod.natCast_mod]

lemma card_cast_sumset {m : ℕ} (hm : 0 < m) (X Y : Finset ℕ) :
    (castResidues m X + castResidues m Y).card = (sumsetMod m X Y).card := by
  rw [castResidues_add]
  apply card_castResidues
  intro z hz
  rcases mem_sumsetMod.mp hz with ⟨x, hx, y, hy, rfl⟩
  exact Nat.mod_lt _ hm

/-- **Theorem `thm:extremalsumset`**.  Only the genuine lower-bound half of
Kneser's theorem is recalled.  The upper-bound half is the explicit lifted
progression construction `blockSet`, proved above. -/
theorem thm_extremalsumset (m : ℕ) (hK : KneserLowerZMod m)
    {a b : ℕ} (ha : 1 ≤ a) (ham : a ≤ m) (hb : 1 ≤ b) (hbm : b ≤ m) :
    (∀ X Y : Finset (ZMod m), X.Nonempty → Y.Nonempty →
      X.card = a → Y.card = b → mu m a b ≤ (X + Y).card) ∧
    (∃ X Y : Finset (ZMod m), X.Nonempty ∧ Y.Nonempty ∧
      X.card = a ∧ Y.card = b ∧ (X + Y).card = mu m a b) := by
  have hm : 0 < m := ha.trans ham
  constructor
  · intro X Y hXne hYne hXcard hYcard
    rw [← hXcard, ← hYcard]
    exact hK X Y hXne hYne
  · rcases exists_muTerm_eq_mu (m := m) (a := a) (b := b) hm with
      ⟨h, hh, hd, hmu⟩
    rcases exists_blockSet_sumset hh hd ha ham hb hbm with
      ⟨X, Y, hXcard, hYcard, hXlt, hYlt, hsum⟩
    let U := castResidues m X
    let V := castResidues m Y
    have hUcard : U.card = a := by
      dsimp [U]
      rw [card_castResidues hXlt, hXcard]
    have hVcard : V.card = b := by
      dsimp [V]
      rw [card_castResidues hYlt, hYcard]
    have hUne : U.Nonempty := Finset.card_pos.mp (by rw [hUcard]; exact ha)
    have hVne : V.Nonempty := Finset.card_pos.mp (by rw [hVcard]; exact hb)
    have hcardsum : (U + V).card = (sumsetMod m X Y).card := by
      dsimp [U, V]
      exact card_cast_sumset hm X Y
    have hlow : mu m a b ≤ (sumsetMod m X Y).card := by
      rw [← hcardsum, ← hUcard, ← hVcard]
      exact hK U V hUne hVne
    have hup : (sumsetMod m X Y).card ≤ mu m a b := by
      rw [hmu]
      exact hsum
    refine ⟨U, V, hUne, hVne, hUcard, hVcard, ?_⟩
    rw [hcardsum]
    exact Nat.le_antisymm hup hlow

/-- Compatibility with the earlier Paper 28 recalled-result interface. -/
theorem kneserMinFormula_of_lower (m : ℕ) (hK : KneserLowerZMod m) :
    KneserMinFormula m := by
  intro a b ha ham hb hbm
  exact thm_extremalsumset m hK ha ham hb hbm

/-- Transport the recalled ZMod lower bound to canonical natural residues. -/
theorem kneserBoundNat_of_zmod (m : ℕ) (hK : KneserLowerZMod m) :
    KneserBoundNat m := by
  intro X Y hX hY hXne hYne
  rcases hXne with ⟨x, hx⟩
  have hm : 0 < m := by have := hX x hx; omega
  have hXne' : X.Nonempty := ⟨x, hx⟩
  have hUcard : (castResidues m X).card = X.card := card_castResidues hX
  have hVcard : (castResidues m Y).card = Y.card := card_castResidues hY
  have hUne : (castResidues m X).Nonempty := Finset.card_pos.mp (by
    rw [hUcard]
    exact Finset.card_pos.mpr hXne')
  have hVne : (castResidues m Y).Nonempty := Finset.card_pos.mp (by
    rw [hVcard]
    exact Finset.card_pos.mpr hYne)
  have hk := hK (castResidues m X) (castResidues m Y) hUne hVne
  rwa [hUcard, hVcard, card_cast_sumset hm] at hk

/-- **Corollary `cor:knesercut`**. -/
theorem cor_knesercut (S : NS) (hK : KneserLowerZMod S.mult) (a b : ℕ)
    (hab : a + b + 1 ≤ S.q - 1) :
    mu S.mult (Lcum S a).card (Lcum S b).card ≤ (Lcum S (a + b + 1)).card := by
  have hXsub : ∀ x ∈ Lcum S a, x < S.mult := fun x hx => ((mem_Lcum S a x).mp hx).1
  have hYsub : ∀ y ∈ Lcum S b, y < S.mult := fun y hy => ((mem_Lcum S b y).mp hy).1
  have hXne : (Lcum S a).Nonempty := by
    refine ⟨0, ?_⟩
    rw [mem_Lcum]
    exact ⟨S.mult_pos, by rw [ell_zero]; omega⟩
  have hYne : (Lcum S b).Nonempty := by
    refine ⟨0, ?_⟩
    rw [mem_Lcum]
    exact ⟨S.mult_pos, by rw [ell_zero]; omega⟩
  have h1 := kneserBoundNat_of_zmod S.mult hK (Lcum S a) (Lcum S b)
    hXsub hYsub hXne hYne
  have h2 : (sumsetMod S.mult (Lcum S a) (Lcum S b)).card ≤
      (Lcum S (a + b + 1)).card :=
    Finset.card_le_card (carrykunz_Lcum_subset S a b hab)
  exact h1.trans h2

/-- The residue sumset is the modulo image of the ordinary natural sumset. -/
lemma sumsetMod_eq_image_mod (m : ℕ) (A B : Finset ℕ) :
    sumsetMod m A B = (A + B).image (fun x => x % m) := by
  ext z
  rw [mem_sumsetMod]
  simp only [Finset.mem_image, Finset.mem_add]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨x + y, ⟨x, hx, y, hy, rfl⟩, rfl⟩
  · rintro ⟨t, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨x, hx, y, hy, rfl⟩

/-- Reduction modulo `m` loses at most `(2*N+1-m)` elements from a sumset
whose summands are bounded by `N`. -/
lemma card_pointwise_add_le_card_sumsetMod_add (m N : ℕ) (A : Finset ℕ)
    (hA : ∀ x ∈ A, x ≤ N) :
    (A + A).card ≤ (sumsetMod m A A).card + (2 * N + 1 - m) := by
  classical
  let T : Finset ℕ := A + A
  let low : Finset ℕ := T.filter (fun x => x < m)
  let high : Finset ℕ := T.filter (fun x => ¬ x < m)
  have hpartition : low.card + high.card = T.card := by
    exact Finset.card_filter_add_card_filter_not (fun x => x < m)
  have hlow : low ⊆ (T.image (fun x => x % m)) := by
    intro x hx
    have hx' := Finset.mem_filter.mp hx
    exact Finset.mem_image.mpr ⟨x, hx'.1, Nat.mod_eq_of_lt hx'.2⟩
  have hhigh : high ⊆ Finset.Ico m (2 * N + 1) := by
    intro x hx
    have hx' := Finset.mem_filter.mp hx
    have hxT : x ∈ A + A := hx'.1
    rcases Finset.mem_add.mp hxT with ⟨a, ha, b, hb, rfl⟩
    exact Finset.mem_Ico.mpr ⟨by omega, by have := hA a ha; have := hA b hb; omega⟩
  have hlowcard : low.card ≤ (T.image (fun x => x % m)).card :=
    Finset.card_le_card hlow
  have hhighcard : high.card ≤ 2 * N + 1 - m := by
    have h := Finset.card_le_card hhigh
    simpa using h
  rw [sumsetMod_eq_image_mod]
  change T.card ≤ (T.image (fun x => x % m)).card + (2 * N + 1 - m)
  omega

/-- General finite-set form of the wrap estimate. -/
lemma card_sumsetMod_wrap (m N : ℕ) (A : Finset ℕ) (hAne : A.Nonempty)
    (hA : ∀ x ∈ A, x ≤ N) :
    2 * A.card - 1 ≤ (sumsetMod m A A).card + (2 * N + 1 - m) := by
  have hcd := cauchy_davenport_add_of_linearOrder_isCancelAdd hAne hAne
  have hmod := card_pointwise_add_le_card_sumsetMod_add m N A hA
  simpa only [two_mul] using hcd.trans hmod

/-- Natural-number form of `w_i = (i mod m) + m(ℓ_i-ε_i)`, adapted from
`Paper18Core`. -/
lemma wRes_eq_mod_add_p18 (S : NS) (i : ℕ) :
    wRes S i = i % S.mult + S.mult * (ell S i - eps S i) := by
  have hle : eps S i ≤ ell S i := by
    by_contra hnot
    have hle' : ell S i < eps S i := Nat.lt_of_not_le hnot
    have heps : eps S i ≤ 1 := eps_le_one S i
    have heps1 : eps S i = 1 := by omega
    have hell0 : ell S i = 0 := by omega
    have hint := wRes_int_eq S i
    rw [heps1, hell0] at hint
    have hmod : ((i % S.mult : ℕ) : ℤ) < (S.mult : ℤ) := by
      exact_mod_cast Nat.mod_lt i S.mult_pos
    have hnonneg : (0 : ℤ) ≤ (wRes S i : ℤ) := by positivity
    omega
  have hint := wRes_int_eq S i
  have hcast : ((wRes S i : ℕ) : ℤ) =
      ((i % S.mult + S.mult * (ell S i - eps S i) : ℕ) : ℤ) := by
    rw [hint, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hle]
  exact_mod_cast hcast

/-- The lower level condition `1+ε_i ≤ ℓ_i` for a nonzero residue. -/
lemma one_add_eps_le_ell (S : NS) {i : ℕ} (hi1 : 1 ≤ i) (him : i < S.mult) :
    1 + eps S i ≤ ell S i := by
  have hEq := wRes_eq_mod_add_p18 S i
  rw [Nat.mod_eq_of_lt him] at hEq
  have hw_ge : S.mult ≤ wRes S i := by
    have hpos : 0 < wRes S i := by
      by_contra hzero
      have hz : wRes S i = 0 := by omega
      have hmod := wRes_mod S i
      rw [hz, Nat.zero_mod, Nat.mod_eq_of_lt him] at hmod
      omega
    exact S.mult_le (wRes_mem S i) hpos
  have hxpos : 1 ≤ ell S i - eps S i := by
    by_contra hlt
    have hx0 : ell S i - eps S i = 0 := by omega
    rw [hEq, hx0] at hw_ge
    simp at hw_ge
    omega
  have heps : eps S i ≤ ell S i := by omega
  omega

/-- Every residue of level at most one lies in `[0,N]`, `N = rstar S`. -/
lemma mem_Lcum_one_le_rstar (S : NS) {x : ℕ} (hx : x ∈ Lcum S 1) :
    x ≤ rstar S := by
  have hx' := (mem_Lcum S 1 x).mp hx
  by_cases hx0 : x = 0
  · simp [hx0]
  have hlower := one_add_eps_le_ell S (Nat.one_le_iff_ne_zero.mpr hx0) hx'.1
  have heps : eps S x = 0 := by omega
  have hlt : x + S.rho < S.mult := (eps_eq_zero_iff_of_lt S hx'.1).mp heps
  unfold rstar
  omega

/-- **Proposition `prop:wrapbound`**, written without truncated subtraction.
The statement is valid at every depth; for `q < 4`, `L_3` is the whole
residue set. -/
theorem prop_wrapbound (S : NS) :
    2 * (Lcum S 1).card ≤
      (Lcum S 3).card + 1 + (S.mult - 2 * S.rho - 1) := by
  have hne : (Lcum S 1).Nonempty := by
    refine ⟨0, ?_⟩
    rw [mem_Lcum]
    exact ⟨S.mult_pos, by rw [ell_zero]; omega⟩
  have hwrap := card_sumsetMod_wrap S.mult (rstar S) (Lcum S 1) hne
    (fun x hx => mem_Lcum_one_le_rstar S hx)
  have hK : 2 * rstar S + 1 - S.mult = S.mult - 2 * S.rho - 1 := by
    have hN := rstar_add_rho S
    have hρ := S.rho_lt_mult
    have hm := S.mult_pos
    omega
  rw [hK] at hwrap
  have hsub : sumsetMod S.mult (Lcum S 1) (Lcum S 1) ⊆ Lcum S 3 := by
    by_cases hq : 4 ≤ S.q
    · exact carrykunz_Lcum_subset S 1 1 (by omega)
    · intro x hx
      rw [mem_sumsetMod] at hx
      rcases hx with ⟨a, ha, b, hb, rfl⟩
      rw [mem_Lcum]
      refine ⟨Nat.mod_lt _ S.mult_pos, ?_⟩
      have hle := ell_le_q S ((a + b) % S.mult)
      omega
  have hcard := Finset.card_le_card hsub
  have hpos : 0 < (Lcum S 1).card := Finset.card_pos.mpr hne
  omega

/-- Corrected form of **Proposition `prop:q4criterion`**: the target is the
cumulative level set `L_3`, including the zero residue. -/
theorem prop_q4criterion_corrected (S : NS) (_hq : S.q = 4)
    {i j : ℕ} (hi : i ∈ Ares S 2) (hj : j ∈ Ares S 2)
    (hk : kappaRes S i j = -1) :
    (i + j) % S.mult ∈ Lcum S 3 := by
  have hi' := (mem_Ares S 2 i).mp hi
  have hj' := (mem_Ares S 2 j).mp hj
  have hle := carrykunz_res_ineq S hi'.1 hj'.1
  rw [hi'.2, hj'.2, hk] at hle
  rw [mem_Lcum]
  refine ⟨Nat.mod_lt _ S.mult_pos, ?_⟩
  norm_num at hle
  exact hle

/-- The printed (too strong) target of `prop:q4criterion`. -/
def PrintedQ4Criterion (S : NS) : Prop :=
  ∀ {i j : ℕ}, i ∈ Ares S 2 → j ∈ Ares S 2 → kappaRes S i j = -1 →
    (i + j) % S.mult ∈ Ares S 1 ∪ Ares S 2 ∪ Ares S 3

/-- Integer form of `prop:wrapbound`, with the paper's explicit `max`. -/
theorem prop_wrapbound_int (S : NS) :
    2 * ((Lcum S 1).card : ℤ) - 1 -
        max 0 ((S.mult : ℤ) - 2 * (S.rho : ℤ) - 1) ≤
      ((Lcum S 3).card : ℤ) := by
  have h := prop_wrapbound S
  have hm := S.mult_pos
  have hρ := S.rho_lt_mult
  have hne : (Lcum S 1).Nonempty := by
    refine ⟨0, ?_⟩
    rw [mem_Lcum]
    exact ⟨S.mult_pos, by rw [ell_zero]; omega⟩
  have hpos : 0 < (Lcum S 1).card := Finset.card_pos.mpr hne
  have hZ : 2 * ((Lcum S 1).card : ℤ) ≤
      ((Lcum S 3).card : ℤ) + 1 + ((S.mult - 2 * S.rho - 1 : ℕ) : ℤ) := by
    exact_mod_cast h
  by_cases hK : 0 ≤ (S.mult : ℤ) - 2 * (S.rho : ℤ) - 1
  · rw [max_eq_right hK]
    have hcast : ((S.mult - 2 * S.rho - 1 : ℕ) : ℤ) =
        (S.mult : ℤ) - 2 * (S.rho : ℤ) - 1 := by omega
    rw [hcast] at hZ
    linarith
  · rw [max_eq_left (le_of_not_ge hK)]
    have hK' : S.mult - 2 * S.rho - 1 = 0 := by omega
    rw [hK'] at hZ
    simp at hZ
    linarith

namespace Q4Erratum

/-- Apéry table `[0,17,6,11]` for the counterexample. -/
def w : List ℕ := [0, 17, 6, 11]

/-- Generator representations for entries below the conductor bound. -/
def reps : List (List ℕ) := [[], [], [6], [11]]

/-- `S = ⟨4,6,11⟩ ∪ [14,∞)`; in fact its conductor is exactly `14`. -/
def S : NS :=
  ofGenerators 4 (by norm_num) (by norm_num) [4, 6, 11]
    (by decide) (by decide) 14 (by norm_num) (by norm_num)

lemma checkS : checkApery 4 [4, 6, 11] 14 w reps = true := by decide

/-- The Apéry table is certified by kernel reduction. -/
theorem aperyTableS : IsAperyTable S (fun r => w.getD r 0) :=
  checkApery_sound 4 (by norm_num) (by norm_num) [4, 6, 11]
    (by decide) (by decide) 14 (by norm_num) (by norm_num)
    w reps checkS

lemma multS : S.mult = 4 :=
  mult_ofGenerators 4 (by norm_num) (by norm_num) [4, 6, 11]
    (by decide) (by decide) 14 (by norm_num) (by norm_num)

lemma conductorS : S.conductor = 14 := by
  rw [conductor_eq_table_sup aperyTableS, multS]
  decide

lemma qS : S.q = 4 := by
  unfold NS.q
  rw [conductorS, multS]

lemma rhoS : S.rho = 2 := by
  unfold NS.rho
  rw [qS, multS, conductorS]

lemma wRes_eq_w {i : ℕ} (hi : i < S.mult) : wRes S i = w.getD i 0 := by
  rw [wRes_eq_aperyRep S hi]
  exact (aperyTable_eq_aperyRep aperyTableS hi).symm

lemma ell_eq_w {i : ℕ} (hi : i < S.mult) :
    ell S i = (w.getD i 0 + S.rho) / S.mult := by
  unfold ell
  rw [wRes_eq_w hi]

lemma two_mem_level_two : 2 ∈ Ares S 2 := by
  rw [mem_Ares]
  constructor
  · rw [multS]; norm_num
  · have hi : 2 < S.mult := by rw [multS]; norm_num
    rw [ell_eq_w hi, rhoS, multS]
    decide

lemma carry_two_two : kappaRes S 2 2 = -1 := by
  unfold kappaRes eps
  rw [multS, rhoS]
  decide

/-- **Erratum to `prop:q4criterion`**: the printed target
`X₁ ∪ X₂ ∪ X₃` is false.  The pair `(2,2)` has carry `-1`, but its residue
is `0`, whose level is zero. -/
theorem not_printed_q4criterion : ¬ PrintedQ4Criterion S := by
  intro h
  have hh := h two_mem_level_two two_mem_level_two carry_two_two
  have hmod : (2 + 2) % S.mult = 0 := by rw [multS]
  rw [hmod] at hh
  simp [mem_Ares, ell_zero] at hh

/-- The same pair does satisfy the corrected cumulative-level conclusion. -/
example : (2 + 2) % S.mult ∈ Lcum S 3 :=
  prop_q4criterion_corrected S qS two_mem_level_two two_mem_level_two carry_two_two

end Q4Erratum

end Paper18
end NumericalSemigroup
