import Mathlib
import NumericalSemigroup.Basic

/-!
# Level-freezing lemmas for primitive decompositions

Machine-checked formalisation of the arithmetic core of Lemmas 2.1--2.2 of
`results/topheavy-beyond.md` (swarm `smxwy3dhm`): the level of a sum of at
least two primitive elements is at least `max level + 1`; hence every
decomposable Apéry element at level `t` is a sum of primitives of levels
`< t`, and level-`ℓ` primitives (`p ≠ m`) do not produce elements at levels
`≤ ℓ`.

All arithmetic is exact `ℕ`/`ℤ` arithmetic; axioms are audited in
`AuditAxiomsLevel.lean`.
-/

namespace NumericalSemigroup
namespace LevelFreezing

lemma inLevel_unique' {S : NS} {i j x : ℕ}
    (hi : S.inLevel i x) (hj : S.inLevel j x) : i = j := by
  unfold NS.inLevel at hi hj
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hij | hji
  · have hstep : i + 1 ≤ j := by omega
    have hupper : (i + 1) * S.mult - S.rho ≤ j * S.mult - S.rho :=
      Nat.sub_le_sub_right (Nat.mul_le_mul_right S.mult hstep) S.rho
    omega
  · have hstep : j + 1 ≤ i := by omega
    have hupper : (j + 1) * S.mult - S.rho ≤ i * S.mult - S.rho :=
      Nat.sub_le_sub_right (Nat.mul_le_mul_right S.mult hstep) S.rho
    omega

lemma inLevel_div' (S : NS) (ν : ℕ) : S.inLevel ((ν + S.rho) / S.mult) ν := by
  unfold NS.inLevel
  have hm := S.mult_pos
  set j := (ν + S.rho) / S.mult with hj
  have hdecomp : j * S.mult + (ν + S.rho) % S.mult = ν + S.rho := by
    rw [hj]
    simpa [mul_comm] using Nat.div_add_mod (ν + S.rho) S.mult
  have hmod : (ν + S.rho) % S.mult < S.mult := Nat.mod_lt _ hm
  constructor
  · have : j * S.mult ≤ ν + S.rho := by omega
    omega
  · have : ν + S.rho < (j + 1) * S.mult := by
      rw [Nat.add_mul, one_mul]
      omega
    omega

/-- The level `(x + ρ) / m` of an integer `x`. -/
noncomputable def lev (S : NS) (x : ℕ) : ℕ := (x + S.rho) / S.mult

lemma inLevel_iff_lev {S : NS} {j x : ℕ} : S.inLevel j x ↔ lev S x = j := by
  constructor
  · intro h
    exact (inLevel_unique' (S := S) (i := j) (j := lev S x) (x := x) h
      (inLevel_div' S x)).symm
  · intro h
    rw [← h]
    exact inLevel_div' S x

lemma lev_spec (S : NS) (x : ℕ) : S.inLevel (lev S x) x := inLevel_div' S x

/-- Maximum of `f` over a list (`0` on the empty list). -/
def listMax (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: t => max (f a) (listMax f t)

lemma le_listMax {f : ℕ → ℕ} {l : List ℕ} {a : ℕ} (ha : a ∈ l) :
    f a ≤ listMax f l := by
  induction l with
  | nil => simp at ha
  | cons b t ih =>
      simp only [listMax]
      rcases List.mem_cons.mp ha with rfl | hmem
      · exact le_max_left _ _
      · exact le_trans (ih hmem) (le_max_right _ _)

lemma exists_listMax (f : ℕ → ℕ) : ∀ (l : List ℕ), l ≠ [] →
    ∃ a ∈ l, f a = listMax f l := by
  intro l
  induction l with
  | nil => intro h; exact absurd rfl h
  | cons a t ih =>
      intro _
      cases t with
      | nil => exact ⟨a, by simp, by simp [listMax]⟩
      | cons b t' =>
        by_cases h : listMax f (b :: t') ≤ f a
        · refine ⟨a, by simp, ?_⟩
          simp only [listMax]
          exact (max_eq_left h).symm
        · have hne : (b :: t') ≠ [] := by simp
          rcases ih hne with ⟨c, hc, hfc⟩
          have hlt : f a < listMax f (b :: t') := Nat.lt_of_not_le h
          have hmax : max (f a) (listMax f (b :: t')) = listMax f (b :: t') :=
            max_eq_right hlt.le
          refine ⟨c, by simp [hc], ?_⟩
          show f c = max (f a) (listMax f (b :: t'))
          rw [hmax, ← hfc]

/-- Every positive element of `S` is a sum of primitive elements. -/
lemma exists_list_primitives (S : NS) {x : ℕ} (hx : x ∈ S) :
    ∃ l : List ℕ, (∀ p ∈ l, S.IsPrimitive p) ∧ l.sum = x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
      by_cases hx0 : x = 0
      · subst hx0
        exact ⟨[], by simp, by simp⟩
      · have hpos : 0 < x := Nat.pos_of_ne_zero hx0
        by_cases hp : S.IsPrimitive x
        · exact ⟨[x], by simp [hp], by simp⟩
        · have hdec : ∃ y z, y ∈ S ∧ z ∈ S ∧ 0 < y ∧ 0 < z ∧ x = y + z := by
            by_contra h
            apply hp
            refine ⟨hx, hpos, ?_⟩
            intro y z hy hz hypos hzpos hxy
            exact h ⟨y, z, hy, hz, hypos, hzpos, hxy⟩
          rcases hdec with ⟨y, z, hy, hz, hypos, hzpos, hxy⟩
          have hyx : y < x := by omega
          have hzx : z < x := by omega
          rcases ih y hyx hy with ⟨ly, hly, hsumy⟩
          rcases ih z hzx hz with ⟨lz, hlz, hsumz⟩
          refine ⟨ly ++ lz, ?_, ?_⟩
          · intro p hp'
            rw [List.mem_append] at hp'
            rcases hp' with hp' | hp'
            · exact hly p hp'
            · exact hlz p hp'
          · simp [List.sum_append, hsumy, hsumz, hxy]

lemma list_sum_mem_S {S : NS} {l : List ℕ} (hl : ∀ a ∈ l, a ∈ S) :
    l.sum ∈ S := by
  induction l with
  | nil => exact S.zero_mem
  | cons a t ih =>
      have ha : a ∈ S := hl a (by simp)
      have ht : ∀ b ∈ t, b ∈ S := fun b hb => hl b (by simp [hb])
      have hmem : a + t.sum ∈ S := S.add_mem ha (ih ht)
      simpa [List.sum_cons] using hmem

lemma list_sum_ge_mult {S : NS} {l : List ℕ}
    (hl : ∀ p ∈ l, p ∈ S.primitives) :
    l.length * S.mult ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
      have ha := (S.mem_primitives).1 (hl a (by simp))
      have hle : S.mult ≤ a := S.mult_le ha.1 ha.2.1
      have ht : ∀ p ∈ t, p ∈ S.primitives := fun p hp => hl p (by simp [hp])
      have hih := ih ht
      simp [List.sum_cons, List.length_cons, Nat.add_mul]
      omega

lemma sum_eq_add_sum_erase' (l : List ℕ) (p : ℕ) (hp : p ∈ l) :
    l.sum = p + (l.erase p).sum := by
  induction l with
  | nil => simp at hp
  | cons a t ih =>
      by_cases hap : a = p
      · subst hap
        simp [List.erase_cons_head]
      · have hp' : p ∈ t := by
          rcases List.mem_cons.mp hp with h | h
          · exact absurd h.symm hap
          · exact h
        have h := ih hp'
        have herase : (a :: t).erase p = a :: t.erase p := by
          simp [List.erase_cons_tail, hap]
        rw [List.sum_cons, herase, List.sum_cons, h]
        omega

lemma length_erase_eq' (l : List ℕ) (p : ℕ) (hp : p ∈ l) :
    (l.erase p).length + 1 = l.length := by
  simpa using List.length_erase_add_one (l := l) (a := p) hp

/-- **Level of a sum of at least two primitives.**  If `l` is a list of at
least two primitive elements and `l.sum` lies in level `t`, then every
element of `l` has level at most `t - 1`.  Equivalently, the level of a sum
of `r ≥ 2` primitives is at least `max level + 1` (Lemma 2.1 and the
strict part of Lemma 2.2(1) of `results/topheavy-beyond.md`). -/
theorem primitive_sum_level_le {S : NS} {l : List ℕ}
    (hl : ∀ p ∈ l, p ∈ S.primitives)
    (hlen : 2 ≤ l.length)
    {t : ℕ} (ht : S.inLevel t l.sum) :
    ∀ p ∈ l, ∃ a, S.inLevel a p ∧ a + 1 ≤ t := by
  have hne : l ≠ [] := by intro h; simp [h] at hlen
  set M := listMax (fun p => lev S p) l with hM
  have hlev_ge1 : ∀ p ∈ l, 1 ≤ lev S p := by
    intro p hp
    have hpS : p ∈ S := ((S.mem_primitives).1 (hl p hp)).1
    have hppos : 0 < p := ((S.mem_primitives).1 (hl p hp)).2.1
    have hpm : S.mult ≤ p := S.mult_le hpS hppos
    have hdiv : 0 < (p + S.rho) / S.mult :=
      Nat.div_pos (by omega) S.mult_pos
    have : lev S p = (p + S.rho) / S.mult := rfl
    omega
  have hmain : (M + 1) * S.mult ≤ l.sum + S.rho := by
    by_cases hM1 : M = 1
    · have hsum_ge : l.length * S.mult ≤ l.sum := list_sum_ge_mult hl
      have h2 : 2 * S.mult ≤ l.length * S.mult :=
        Nat.mul_le_mul_right S.mult hlen
      rw [hM1]
      omega
    · have hMge2 : 2 ≤ M := by
        cases l with
        | nil => exact absurd rfl hne
        | cons p t =>
            have h1 : 1 ≤ lev S p := hlev_ge1 p (by simp)
            have hle : lev S p ≤ listMax (fun p => lev S p) (p :: t) :=
              le_listMax (f := fun p => lev S p) (by simp)
            omega
      rcases exists_listMax (fun p => lev S p) l hne with ⟨p0, hp0mem, hp0lev⟩
      have hp0level : S.inLevel M p0 := by
        have hMlev : M = lev S p0 := by rw [hM, ← hp0lev]
        rw [hMlev]
        exact inLevel_div' S p0
      have hp0low : M * S.mult - S.rho ≤ p0 := hp0level.1
      have hrest_ge : (l.erase p0).length * S.mult ≤ (l.erase p0).sum :=
        list_sum_ge_mult (fun p hp => hl p (List.mem_of_mem_erase hp))
      have hlen_erase : (l.erase p0).length + 1 = l.length :=
        length_erase_eq' l p0 hp0mem
      have hsum_erase : l.sum = p0 + (l.erase p0).sum :=
        sum_eq_add_sum_erase' l p0 hp0mem
      have hrest_len : 1 ≤ (l.erase p0).length := by omega
      have hmul : S.mult ≤ (l.erase p0).length * S.mult := by
        simpa using Nat.mul_le_mul_right S.mult hrest_len
      have hp0plus : M * S.mult ≤ p0 + S.rho := by omega
      have h1 : S.mult ≤ (l.erase p0).sum := le_trans hmul hrest_ge
      have hgoal : M * S.mult + S.mult ≤ p0 + (l.erase p0).sum + S.rho := by
        omega
      calc (M + 1) * S.mult = M * S.mult + S.mult := by ring
        _ ≤ p0 + (l.erase p0).sum + S.rho := hgoal
        _ = l.sum + S.rho := by rw [hsum_erase]
  have ht_upper : l.sum + S.rho < (t + 1) * S.mult := by
    have h := ht.2
    have hr : S.rho ≤ (t + 1) * S.mult := by
      have hlt := S.rho_lt_mult
      have : S.mult ≤ (t + 1) * S.mult := by
        simpa using Nat.mul_le_mul_right S.mult (show 1 ≤ t + 1 by omega)
      omega
    omega
  have hMt : M + 1 ≤ t := by
    by_contra h
    have hle : t + 1 ≤ M + 1 := by omega
    have hlt : (t + 1) * S.mult ≤ (M + 1) * S.mult :=
      Nat.mul_le_mul_right S.mult hle
    omega
  intro p hp
  refine ⟨lev S p, inLevel_div' S p, ?_⟩
  have := le_listMax (f := fun p => lev S p) hp
  omega

/-- Primitive elements different from `m` are Apéry. -/
lemma primitive_isApery_of_ne_mult {S : NS} {p : ℕ}
    (hp : p ∈ S.primitives) (hpm : p ≠ S.mult) : S.IsApery p := by
  rcases (S.mem_primitives).1 hp with ⟨hpS, hppos, hnodec⟩
  refine ⟨hpS, ?_⟩
  have hge : S.mult ≤ p := S.mult_le hpS hppos
  have hgt : S.mult < p := lt_of_le_of_ne hge (Ne.symm hpm)
  right
  intro hsub
  have hsubpos : 0 < p - S.mult := by omega
  exact hnodec S.mult (p - S.mult) S.mult_mem hsub S.mult_pos hsubpos
    (by omega)

/-- **Lemma 2.2(1), formal form.**  A decomposable Apéry element at level `t`
is a sum of at least two primitives, all of level `< t`; none of them equals
`m`. -/
theorem decomposable_apery_primitive_decomp {S : NS} {x t : ℕ}
    (hAp : S.IsApery x) (ht : S.inLevel t x)
    (hdec : ∃ a b, a ∈ S ∧ b ∈ S ∧ 0 < a ∧ 0 < b ∧ x = a + b) :
    ∃ l : List ℕ, l.sum = x ∧ 2 ≤ l.length ∧
      ∀ p ∈ l, p ∈ S.primitives ∧ p ≠ S.mult ∧
        ∃ a, S.inLevel a p ∧ a + 1 ≤ t := by
  rcases hdec with ⟨a, b, haS, hbS, hapos, hbpos, hxab⟩
  rcases exists_list_primitives S haS with ⟨la, hla, hsuma⟩
  rcases exists_list_primitives S hbS with ⟨lb, hlb, hsumb⟩
  have hne_a : la ≠ [] := by
    intro h; rw [h] at hsuma; simp at hsuma; omega
  have hne_b : lb ≠ [] := by
    intro h; rw [h] at hsumb; simp at hsumb; omega
  have hla_len : 1 ≤ la.length := by
    have := List.length_pos_of_ne_nil hne_a; omega
  have hlb_len : 1 ≤ lb.length := by
    have := List.length_pos_of_ne_nil hne_b; omega
  have hlen2 : 2 ≤ (la ++ lb).length := by
    simp [List.length_append]; omega
  have hmem : ∀ q ∈ la ++ lb, q ∈ S.primitives := by
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact (S.mem_primitives).2 (hla q hq)
    · exact (S.mem_primitives).2 (hlb q hq)
  have hsum : (la ++ lb).sum = x := by
    simp [List.sum_append, hsuma, hsumb, hxab]
  have ht' : S.inLevel t (la ++ lb).sum := by rw [hsum]; exact ht
  have hlevs := primitive_sum_level_le hmem hlen2 ht'
  refine ⟨la ++ lb, hsum, hlen2, ?_⟩
  intro p hp
  have hpprim : p ∈ S.primitives := hmem p hp
  refine ⟨hpprim, ?_, hlevs p hp⟩
  -- p ≠ m
  intro hpm
  rcases List.mem_append.mp hp with hp | hp
  · have hrest : ∀ q ∈ (la.erase p), q ∈ S := by
      intro q hq
      exact (hla q (List.mem_of_mem_erase hq)).1
    have hrestS : (la.erase p).sum ∈ S := list_sum_mem_S hrest
    have hlbS : lb.sum ∈ S := list_sum_mem_S (fun q hq =>
      (hlb q hq).1)
    have hsum_split : x = p + (la.erase p).sum + lb.sum := by
      have h := sum_eq_add_sum_erase' la p hp
      have hxab' : x = la.sum + lb.sum := by
        rw [hsuma, hsumb]; exact hxab
      omega
    have hxge : S.mult ≤ x := by
      have hxp : x ∈ S := hAp.1
      have hxpos : 0 < x := by omega
      exact S.mult_le hxp hxpos
    have hsubmem : x - S.mult ∈ S := by
      have hrest2 : (la.erase p).sum + lb.sum ∈ S := S.add_mem hrestS hlbS
      have : x - S.mult = (la.erase p).sum + lb.sum := by omega
      rw [this]
      exact hrest2
    rcases hAp.2 with hlt | hnot
    · omega
    · exact hnot hsubmem
  · have hrest : ∀ q ∈ (lb.erase p), q ∈ S := by
      intro q hq
      exact (hlb q (List.mem_of_mem_erase hq)).1
    have hrestS : (lb.erase p).sum ∈ S := list_sum_mem_S hrest
    have hlaS : la.sum ∈ S := list_sum_mem_S (fun q hq =>
      (hla q hq).1)
    have hsum_split : x = la.sum + p + (lb.erase p).sum := by
      have h := sum_eq_add_sum_erase' lb p hp
      have hxab' : x = la.sum + lb.sum := by
        rw [hsuma, hsumb]; exact hxab
      omega
    have hxge : S.mult ≤ x := by
      have hxp : x ∈ S := hAp.1
      have hxpos : 0 < x := by omega
      exact S.mult_le hxp hxpos
    have hsubmem : x - S.mult ∈ S := by
      have hrest2 : la.sum + (lb.erase p).sum ∈ S := S.add_mem hlaS hrestS
      have : x - S.mult = la.sum + (lb.erase p).sum := by omega
      rw [this]
      exact hrest2
    rcases hAp.2 with hlt | hnot
    · omega
    · exact hnot hsubmem

/-- **Lemma 2.2(2), first consequence.**  A primitive `p ≠ m` at level `ℓ`
adding any positive `y ∈ S` gives level at least `ℓ + 1`. -/
theorem primitive_add_level_gt {S : NS} {p y t : ℕ}
    (hp : p ∈ S.primitives) (hpm : p ≠ S.mult)
    (hy : y ∈ S) (hypos : 0 < y)
    (hlev : S.inLevel (lev S p) p)
    (ht : S.inLevel t (p + y)) :
    lev S p + 1 ≤ t := by
  rcases exists_list_primitives S hy with ⟨ly, hly, hsumy⟩
  have hne : ly ≠ [] := by
    intro h; rw [h] at hsumy; simp at hsumy; omega
  have hlen : 2 ≤ (p :: ly).length := by
    have := List.length_pos_of_ne_nil hne; simp; omega
  have hmem : ∀ q ∈ p :: ly, q ∈ S.primitives := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hp
    · exact (S.mem_primitives).2 (hly q hq)
  have hsum : (p :: ly).sum = p + y := by simp [hsumy]
  have ht' : S.inLevel t (p :: ly).sum := by rw [hsum]; exact ht
  rcases primitive_sum_level_le hmem hlen ht' p (by simp) with ⟨a, ha, hat⟩
  have : a = lev S p := inLevel_unique' ha hlev
  omega

/-- **Lemma 2.2(2), multiples.**  For a primitive `p ≠ m` at level `ℓ` and
`k ≥ 2`, the multiple `k p` has level at least `ℓ + 1`. -/
theorem primitive_mul_level_gt {S : NS} {p k t : ℕ}
    (hp : p ∈ S.primitives) (hpm : p ≠ S.mult)
    (hk : 2 ≤ k) (hlev : S.inLevel (lev S p) p)
    (ht : S.inLevel t (k * p)) :
    lev S p + 1 ≤ t := by
  have hsum : (List.replicate k p).sum = k * p := by
    induction k with
    | zero => simp
    | succ k _ =>
        simp [List.replicate_succ, List.sum_cons, Nat.succ_mul, Nat.add_comm]
  have hlen : 2 ≤ (List.replicate k p).length := by
    simp [List.length_replicate]; exact hk
  have hmem : ∀ q ∈ List.replicate k p, q ∈ S.primitives := by
    intro q hq
    rw [List.mem_replicate] at hq
    rcases hq with ⟨_, rfl⟩
    exact hp
  have ht' : S.inLevel t (List.replicate k p).sum := by rw [hsum]; exact ht
  have hp_mem : p ∈ List.replicate k p := by
    rw [List.mem_replicate]
    exact ⟨by omega, rfl⟩
  rcases primitive_sum_level_le hmem hlen ht' p hp_mem with ⟨a, ha, hat⟩
  have : a = lev S p := inLevel_unique' ha hlev
  omega

/-- **Lemma 2.1(1).**  A sum of at least two primitives all of level
`≥ ℓ+1` has level `≥ ℓ+1`. -/
theorem primitive_sum_level_ge_of_all_ge {S : NS} {l : List ℕ}
    (hl : ∀ p ∈ l, p ∈ S.primitives)
    (hlen : 2 ≤ l.length)
    {t ℓ : ℕ} (ht : S.inLevel t l.sum)
    (hge : ∀ p ∈ l, ℓ + 1 ≤ lev S p) :
    ℓ + 1 ≤ t := by
  have hne : l ≠ [] := by intro h; simp [h] at hlen
  have hmem : ∃ p, p ∈ l := by
    cases l with
    | nil => exact absurd rfl hne
    | cons p t => exact ⟨p, by simp⟩
  rcases hmem with ⟨p0, hp0⟩
  rcases primitive_sum_level_le hl hlen ht p0 hp0 with ⟨a, ha, hat⟩
  have halev : a = lev S p0 :=
    inLevel_unique' (S := S) (i := a) (j := lev S p0) (x := p0) ha (inLevel_div' S p0)
  have := hge p0 hp0
  omega

/-- **Lemma 2.1(2) / Lemma 2.2(1), max form.**  The level of a sum of at
least two primitives is at least `max level + 1`. -/
theorem level_sum_ge_listMax_add_one {S : NS} {l : List ℕ}
    (hl : ∀ p ∈ l, p ∈ S.primitives)
    (hlen : 2 ≤ l.length)
    {t : ℕ} (ht : S.inLevel t l.sum) :
    listMax (fun p => lev S p) l + 1 ≤ t := by
  have hne : l ≠ [] := by intro h; simp [h] at hlen
  rcases exists_listMax (fun p => lev S p) l hne with ⟨p0, hp0mem, hp0lev⟩
  rcases primitive_sum_level_le hl hlen ht p0 hp0mem with ⟨a, ha, hat⟩
  have halev : a = lev S p0 :=
    inLevel_unique' (S := S) (i := a) (j := lev S p0) (x := p0) ha (inLevel_div' S p0)
  omega

/-- A primitive `p ≠ m` at level `ℓ` is an Apéry element of level `ℓ`. -/
lemma primitive_mem_Xlevel {S : NS} {p ℓ : ℕ}
    (hp : p ∈ S.primitives) (hpm : p ≠ S.mult) (hlev : S.inLevel ℓ p) :
    p ∈ S.Xlevel ℓ := by
  rw [S.mem_Xlevel]
  exact ⟨(S.mem_apery).2 (primitive_isApery_of_ne_mult hp hpm), hlev⟩

/-- A primitive at level `ℓ` belongs to `Plevel ℓ`. -/
lemma primitive_mem_Plevel {S : NS} {p ℓ : ℕ}
    (hp : p ∈ S.primitives) (hlev : S.inLevel ℓ p) :
    p ∈ S.Plevel ℓ := by
  rw [S.mem_Plevel]
  exact ⟨((S.mem_primitives).1 hp).1, hlev, hp⟩

/-- For `j ≥ 2`, level-`j` primitives are Apéry, so `Plevel j ⊆ Xlevel j`. -/
lemma Plevel_subset_Xlevel {S : NS} {j : ℕ} (hj : 2 ≤ j) :
    S.Plevel j ⊆ S.Xlevel j := by
  intro p hp
  rcases (S.mem_Plevel).1 hp with ⟨hpS, hlev, hprim⟩
  have hpm : p ≠ S.mult := by
    intro hpm
    rw [hpm] at hlev
    have hmlev : S.inLevel 1 S.mult := by
      unfold NS.inLevel
      have hr := S.rho_lt_mult
      have hm := S.mult_pos
      constructor <;> omega
    have hEq : j = 1 :=
      inLevel_unique' (S := S) (i := j) (j := 1) (x := S.mult) hlev hmlev
    omega
  rw [S.mem_Xlevel]
  exact ⟨(S.mem_apery).2 (primitive_isApery_of_ne_mult hprim hpm), hlev⟩

/-- The decomposable part of `Xlevel j` (`j ≥ 2`) has cardinality
`α_j - p_j`. -/
lemma card_Xlevel_sdiff_Plevel {S : NS} {j : ℕ} (hj : 2 ≤ j) :
    ((S.Xlevel j) \ (S.Plevel j)).card = (S.Xlevel j).card - (S.Plevel j).card := by
  exact Finset.card_sdiff_of_subset (Plevel_subset_Xlevel hj)

lemma list_le_sum_of_mem {l : List ℕ} {p : ℕ} (hp : p ∈ l) : p ≤ l.sum := by
  induction l with
  | nil => simp at hp
  | cons a t ih =>
      simp only [List.sum_cons]
      rcases List.mem_cons.mp hp with rfl | hmem
      · omega
      · have := ih hmem
        omega

/-- A non-primitive positive element of `S` is a sum of two positive elements. -/
lemma exists_decomp_of_not_primitive {S : NS} {x : ℕ}
    (hxS : x ∈ S) (hxpos : 0 < x) (hnp : ¬ S.IsPrimitive x) :
    ∃ a b, a ∈ S ∧ b ∈ S ∧ 0 < a ∧ 0 < b ∧ x = a + b := by
  by_contra h
  apply hnp
  refine ⟨hxS, hxpos, ?_⟩
  intro y z hy hz hypos hzpos hxyz
  exact h ⟨y, z, hy, hz, hypos, hzpos, hxyz⟩

/-- **Lemma 2.2(1)/(3).**  Every element of `Xlevel j \ Plevel j` with
`2 ≤ j < q` is a sum of at least two primitives in `Pleft \ {m}`, all of
levels `< j`. -/
theorem decomposable_Xlevel_decomp {S : NS} {j x : ℕ}
    (hj : 2 ≤ j) (hjq : j < S.q)
    (hx : x ∈ S.Xlevel j) (hnP : x ∉ S.Plevel j) :
    ∃ l : List ℕ, l.sum = x ∧ 2 ≤ l.length ∧
      ∀ p ∈ l, p ∈ S.Pleft ∧ p ≠ S.mult ∧
        ∃ a, S.inLevel a p ∧ a + 1 ≤ j := by
  have hxAp : S.IsApery x := (S.mem_apery).1 ((S.mem_Xlevel).1 hx).1
  have ht : S.inLevel j x := ((S.mem_Xlevel).1 hx).2
  have hxS : x ∈ S := hxAp.1
  have hxpos : 0 < x := by
    have hlow := ht.1
    have hlt : S.rho < j * S.mult := by
      have h1 := S.rho_lt_mult
      have h2 : S.mult ≤ j * S.mult := by
        simpa using Nat.mul_le_mul_right S.mult (show 1 ≤ j by omega)
      omega
    omega
  have hnprim : x ∉ S.primitives := by
    intro hp
    exact hnP (primitive_mem_Plevel hp ht)
  have hnp : ¬ S.IsPrimitive x := by
    intro hp
    exact hnprim ((S.mem_primitives).2 hp)
  rcases exists_decomp_of_not_primitive hxS hxpos hnp with
    ⟨a, b, haS, hbS, hapos, hbpos, hxab⟩
  rcases decomposable_apery_primitive_decomp hxAp ht ⟨a, b, haS, hbS, hapos, hbpos, hxab⟩ with
    ⟨l, hsum, hlen, hprops⟩
  refine ⟨l, hsum, hlen, ?_⟩
  intro p hp
  rcases hprops p hp with ⟨hpprim, hpm, ha⟩
  refine ⟨?_, hpm, ha⟩
  rw [S.mem_Pleft]
  refine ⟨hpprim, ?_⟩
  have hpx : p ≤ x := by
    rw [← hsum]
    exact list_le_sum_of_mem hp
  have hxc : x < S.conductor := by
    have hup := ht.2
    rw [S.conductor_eq_q_mul_sub_rho]
    have hstep : j + 1 ≤ S.q := by omega
    have hmul : (j + 1) * S.mult ≤ S.q * S.mult :=
      Nat.mul_le_mul_right S.mult hstep
    omega
  omega

end LevelFreezing
end NumericalSemigroup
