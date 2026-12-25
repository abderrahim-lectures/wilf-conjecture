import NumericalSemigroup.Paper32Core
import NumericalSemigroup.Paper32Residue

/-!
# Paper 32, Section 7 (residue/Kunz part), continued:
half-position involution (`lem:half-position`) and the q25 kill
(`thm:q25-kill`).
-/

namespace NumericalSemigroup
namespace Paper32

open Paper28Section2 Paper28MatchingBound

noncomputable section

variable (S : NS)

/-- Multiplicity of a value in a list. -/
def countVal : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a :: t, d => (if a = d then 1 else 0) + countVal t d

lemma countVal_pos_mem {l : List ℕ} {d : ℕ} (h : 0 < countVal l d) : d ∈ l := by
  induction l with
  | nil => simp [countVal] at h
  | cons a t ih =>
      simp only [countVal] at h
      by_cases had : a = d
      · rw [List.mem_cons]; exact Or.inl had.symm
      · simp only [if_neg had, zero_add] at h
        rw [List.mem_cons]; exact Or.inr (ih h)

/-- Profile of positive deficits for the multiplicity-20 wall. -/
def profile20 (q : ℕ) : List ℕ :=
  [q - 2, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]

/-- Profile of positive deficits for the multiplicity-21 wall. -/
def profile21 (q : ℕ) : List ℕ :=
  [q - 2, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]

lemma countVal_profile20 (q : ℕ) (hq : 26 ≤ q) :
    countVal (profile20 q) (q - 2) = 1 ∧
    countVal (profile20 q) 3 = 3 ∧
    countVal (profile20 q) 2 = 5 ∧
    countVal (profile20 q) 1 = 5 := by
  have h3 : q - 2 ≠ 3 := by omega
  have h2 : q - 2 ≠ 2 := by omega
  have h1 : q - 2 ≠ 1 := by omega
  have h3' : (3:ℕ) ≠ q - 2 := by omega
  have h2' : (2:ℕ) ≠ q - 2 := by omega
  have h1' : (1:ℕ) ≠ q - 2 := by omega
  simp [profile20, countVal, h3, h2, h1, h3', h2', h1']

lemma countVal_profile21 (q : ℕ) (hq : 26 ≤ q) :
    countVal (profile21 q) (q - 2) = 1 ∧
    countVal (profile21 q) 3 = 4 ∧
    countVal (profile21 q) 2 = 5 ∧
    countVal (profile21 q) 1 = 5 := by
  have h3 : q - 2 ≠ 3 := by omega
  have h2 : q - 2 ≠ 2 := by omega
  have h1 : q - 2 ≠ 1 := by omega
  have h3' : (3:ℕ) ≠ q - 2 := by omega
  have h2' : (2:ℕ) ≠ q - 2 := by omega
  have h1' : (1:ℕ) ≠ q - 2 := by omega
  simp [profile21, countVal, h3, h2, h1, h3', h2', h1']

/-- Number of nonzero residues with deficit `d`. -/
def deficitCount (d : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin S.mult => i.1 ≠ 0 ∧ deficit S i = d)).card

/-- The positive deficits of `S` equal the list `μ` (as a multiset). -/
def PosDeficitsEq (μ : List ℕ) : Prop :=
  ∀ d : ℕ, 0 < d → deficitCount S d = countVal μ d

lemma deficitCount_pos_iff (d : ℕ) :
    0 < deficitCount S d ↔ ∃ i : Fin S.mult, i.1 ≠ 0 ∧ deficit S i = d := by
  unfold deficitCount
  rw [Finset.card_pos]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, (Finset.mem_filter.mp hi).2.1, (Finset.mem_filter.mp hi).2.2⟩
  · rintro ⟨i, h0, hd⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0, hd⟩⟩

lemma deficitCount_eq_one_iff (d : ℕ) :
    deficitCount S d = 1 ↔ ∃! i : Fin S.mult, i.1 ≠ 0 ∧ deficit S i = d := by
  unfold deficitCount
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨i, hi⟩
    have hmem : i ∈ Finset.univ.filter
        (fun i : Fin S.mult => i.1 ≠ 0 ∧ deficit S i = d) := by
      rw [hi]; simp
    have hi' : i.1 ≠ 0 ∧ deficit S i = d := (Finset.mem_filter.mp hmem).2
    refine ⟨i, hi', ?_⟩
    intro j hj
    have hjm : j ∈ Finset.univ.filter
        (fun i : Fin S.mult => i.1 ≠ 0 ∧ deficit S i = d) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    rw [hi] at hjm
    exact Finset.mem_singleton.mp hjm
  · rintro ⟨i, hi, huniq⟩
    refine ⟨i, ?_⟩
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hj; exact huniq j hj
    · intro hj; subst hj; exact hi

lemma deficit_small_of_profile (hq : 26 ≤ S.q) (hprof : PosDeficitsEq S (profile20 S.q))
    {j : Fin S.mult} (hj0 : j.1 ≠ 0) (hjpos : 0 < deficit S j)
    (hjne : deficit S j ≠ S.q - 2) : deficit S j ≤ 3 := by
  have hposc : 0 < countVal (profile20 S.q) (deficit S j) := by
    have h := hprof (deficit S j) hjpos
    rw [← h]
    exact (deficitCount_pos_iff S (deficit S j)).mpr ⟨j, hj0, rfl⟩
  have hmem := countVal_pos_mem hposc
  simp [profile20] at hmem
  rcases hmem with h | h | h | h
  · exact absurd h hjne
  · omega
  · omega
  · omega

/-- Apéry-set characterization of the canonical `X ∩ D`. -/
lemma mem_XcapD_apery {x : ℕ} :
    x ∈ XcapD S ↔ x ∈ S.apery ∧ x ≠ 0 ∧
      ∃ y ∈ S.apery, y ≠ 0 ∧ ∃ z ∈ S.apery, z ≠ 0 ∧ y + z = x := by
  rw [mem_XcapD_iff_exists_X S]
  constructor
  · rintro ⟨hxap, y, z, hyX, hzX, hsum⟩
    have hx := (mem_Xap S).mp hxap
    have hy := (mem_Xap S).mp hyX
    have hz := (mem_Xap S).mp hzX
    exact ⟨hx.1, hx.2, y, hy.1, hy.2, z, hz.1, hz.2, hsum.symm⟩
  · rintro ⟨hxap, hx0, y, hyap, hy0, z, hzap, hz0, hsum⟩
    exact ⟨(mem_Xap S).mpr ⟨hxap, hx0⟩, y, z,
      (mem_Xap S).mpr ⟨hyap, hy0⟩, (mem_Xap S).mpr ⟨hzap, hz0⟩, hsum.symm⟩

lemma aperyRep_inj {r s : Fin S.mult} (h : S.aperyRep r = S.aperyRep s) : r = s := by
  apply Fin.ext
  rw [← S.aperyRep_mod r, ← S.aperyRep_mod s, h]

lemma aperyRep_ne_zero {r : Fin S.mult} (hr : r.1 ≠ 0) : S.aperyRep r ≠ 0 := by
  intro h
  have hm := S.aperyRep_mod r
  rw [h, Nat.zero_mod] at hm
  exact hr hm.symm

lemma aperyRep_pos {r : Fin S.mult} (hr : r.1 ≠ 0) : 0 < S.aperyRep r := by
  have hle : r.1 ≤ S.aperyRep r := S.aperyRep_ge_residue r
  have hpos : 0 < r.1 := Nat.pos_of_ne_zero hr
  omega

lemma apery_mod_ne_zero {y : ℕ} (hy : y ∈ S.apery) (hy0 : y ≠ 0) :
    y % S.mult ≠ 0 := by
  intro h
  let r : Fin S.mult := ⟨y % S.mult, Nat.mod_lt _ S.mult_pos⟩
  have hr : r = ⟨0, S.mult_pos⟩ := Fin.ext h
  have hyeq : y = S.aperyRep r := S.eq_aperyRep_of_mem_apery hy
  rw [hyeq, hr, S.aperyRep_zero] at hy0
  exact hy0 rfl

lemma aperyRep_of_mem {y : ℕ} (hy : y ∈ S.apery) :
    S.aperyRep ⟨y % S.mult, Nat.mod_lt _ S.mult_pos⟩ = y :=
  (S.eq_aperyRep_of_mem_apery hy).symm

/-- If `w_a + w_b = w_r` then the Kunz equality is tight. -/
lemma tight_of_sum_aperyRep {a b r : Fin S.mult}
    (h : S.aperyRep a + S.aperyRep b = S.aperyRep r) :
    S.kunzCoord r = S.kunzCoord a + S.kunzCoord b +
      (if S.mult ≤ a.1 + b.1 then 1 else 0) := by
  have hm := S.mult_pos
  have ha := a.2
  have hb := b.2
  have hr := r.2
  have hmod : (a.1 + b.1) % S.mult = r.1 := by
    have := congrArg (fun n : ℕ => n % S.mult) h
    rw [Nat.add_mod, S.aperyRep_mod, S.aperyRep_mod, S.aperyRep_mod] at this
    exact this
  let ε : ℕ := if S.mult ≤ a.1 + b.1 then 1 else 0
  have hab : a.1 + b.1 = r.1 + ε * S.mult := by
    by_cases hlt : a.1 + b.1 < S.mult
    · have hε0 : ε = 0 := by unfold ε; simp [Nat.not_le.mpr hlt]
      have hmod' : (a.1 + b.1) % S.mult = a.1 + b.1 := Nat.mod_eq_of_lt hlt
      rw [hmod'] at hmod
      rw [hε0, Nat.zero_mul, add_zero]
      exact hmod
    · have hge : S.mult ≤ a.1 + b.1 := Nat.le_of_not_gt hlt
      have hε1 : ε = 1 := by unfold ε; simp [hge]
      have hmod' : (a.1 + b.1) % S.mult = a.1 + b.1 - S.mult := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      rw [hmod'] at hmod
      rw [hε1, Nat.one_mul]
      omega
  have hka := S.aperyRep_eq_residue_add_mul_kunz a
  have hkb := S.aperyRep_eq_residue_add_mul_kunz b
  have hkr := S.aperyRep_eq_residue_add_mul_kunz r
  have hcast : (a.1 : ℤ) + (S.mult : ℤ) * S.kunzCoord a +
      ((b.1 : ℤ) + (S.mult : ℤ) * S.kunzCoord b) =
      (r.1 : ℤ) + (S.mult : ℤ) * S.kunzCoord r := by
    have h' := congrArg (fun n : ℕ => (n : ℤ)) h
    rw [hka, hkb, hkr] at h'
    push_cast at h'
    linarith [h']
  have habZ : (a.1 : ℤ) + (b.1 : ℤ) = (r.1 : ℤ) + (ε : ℤ) * (S.mult : ℤ) := by
    have h' := congrArg (fun n : ℕ => (n : ℤ)) hab
    push_cast at h'
    linarith [h']
  have hgoalZ : (S.mult : ℤ) * ((S.kunzCoord a : ℤ) + S.kunzCoord b + (ε : ℤ)) =
      (S.mult : ℤ) * (S.kunzCoord r : ℤ) := by
    linear_combination hcast - habZ
  have hmZ : (S.mult : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have hcancel : (S.kunzCoord a : ℤ) + S.kunzCoord b + (ε : ℤ) = (S.kunzCoord r : ℤ) :=
    mul_left_cancel₀ hmZ hgoalZ
  have hfin : S.kunzCoord r = S.kunzCoord a + S.kunzCoord b + ε := by
    exact_mod_cast hcancel.symm
  simpa [ε] using hfin

/-- A tight sum forces the sum of the two source deficits to be at least `q-2`. -/
lemma deficit_sum_ge_of_tight (hq : 2 ≤ S.q) {a b r : Fin S.mult}
    (h : S.aperyRep a + S.aperyRep b = S.aperyRep r) :
    S.q - 2 ≤ deficit S a + deficit S b := by
  have hkr := tight_of_sum_aperyRep S h
  let ε : ℕ := if S.mult ≤ a.1 + b.1 then 1 else 0
  have hkr' : S.kunzCoord r = S.kunzCoord a + S.kunzCoord b + ε := by
    simpa [ε] using hkr
  have hle_a := kunzCoord_le_bCoord S a
  have hle_b := kunzCoord_le_bCoord S b
  have hda : (deficit S a : ℤ) = (bCoord S a : ℤ) - (S.kunzCoord a : ℤ) := by
    unfold deficit
    exact Nat.cast_sub hle_a
  have hdb : (deficit S b : ℤ) = (bCoord S b : ℤ) - (S.kunzCoord b : ℤ) := by
    unfold deficit
    exact Nat.cast_sub hle_b
  have hdr : (deficit S r : ℤ) = (bCoord S r : ℤ) - (S.kunzCoord r : ℤ) := by
    unfold deficit
    exact Nat.cast_sub (kunzCoord_le_bCoord S r)
  have hkrZ : (S.kunzCoord r : ℤ) = (S.kunzCoord a : ℤ) + S.kunzCoord b + (ε : ℤ) := by
    exact_mod_cast hkr'
  have hba : (S.q : ℤ) - 1 ≤ (bCoord S a : ℤ) := by
    unfold bCoord; split_ifs <;> omega
  have hbb : (S.q : ℤ) - 1 ≤ (bCoord S b : ℤ) := by
    unfold bCoord; split_ifs <;> omega
  have hbr : (bCoord S r : ℤ) ≤ (S.q : ℤ) := by
    unfold bCoord; split_ifs <;> omega
  have hsumZ : ((deficit S a : ℤ) + (deficit S b : ℤ)) =
      (deficit S r : ℤ) +
        ((bCoord S a : ℤ) + (bCoord S b : ℤ) - (bCoord S r : ℤ)) + (ε : ℤ) := by
    rw [hda, hdb, hdr, hkrZ]
    ring
  have hcast : ((S.q - 2 : ℕ) : ℤ) = (S.q : ℤ) - 2 := by omega
  have hboundZ : ((S.q - 2 : ℕ) : ℤ) ≤ ((deficit S a + deficit S b : ℕ) : ℤ) := by
    have hdr_nonneg : (0 : ℤ) ≤ (deficit S r : ℤ) := by
      exact_mod_cast Nat.zero_le (deficit S r)
    have hε_nonneg : (0 : ℤ) ≤ (ε : ℤ) := by
      exact_mod_cast Nat.zero_le ε
    have hsum' : ((deficit S a + deficit S b : ℕ) : ℤ) =
        (deficit S a : ℤ) + (deficit S b : ℤ) := by push_cast; ring
    rw [hsum', hcast, hsumZ]
    linarith
  exact_mod_cast hboundZ

/-- Target residues (nonzero residues whose Apéry element is in `X ∩ D`). -/
def targetRes : Finset (Fin S.mult) :=
  Finset.univ.filter (fun r => r.1 ≠ 0 ∧ S.aperyRep r ∈ XcapD S)

lemma mem_targetRes {r : Fin S.mult} :
    r ∈ targetRes S ↔ r.1 ≠ 0 ∧ S.aperyRep r ∈ XcapD S := by
  unfold targetRes; simp

lemma card_targetRes : (targetRes S).card = (XcapD S).card := by
  classical
  refine Finset.card_bij (fun r _ => S.aperyRep r) ?_ ?_ ?_
  · intro r hr
    exact ((mem_targetRes S).mp hr).2
  · intro r1 hr1 r2 hr2 h
    exact aperyRep_inj S h
  · intro x hx
    have hx' := (mem_XcapD_apery S).mp hx
    let r : Fin S.mult := ⟨x % S.mult, Nat.mod_lt _ S.mult_pos⟩
    have hrval : S.aperyRep r = x := aperyRep_of_mem S hx'.1
    have hr0 : r.1 ≠ 0 := apery_mod_ne_zero S hx'.1 hx'.2.1
    refine ⟨r, ?_, hrval⟩
    rw [mem_targetRes S]
    exact ⟨hr0, hrval ▸ hx⟩

lemma mod20_add10_add10 (x : ℕ) (hx : x < 20) :
    ((x + 10) % 20 + 10) % 20 = x := by
  by_cases h : x < 10
  · have hx10 : x + 10 < 20 := by omega
    rw [Nat.mod_eq_of_lt hx10]
    have hx20 : x + 10 + 10 = x + 20 := by omega
    rw [hx20, Nat.add_mod, Nat.mod_eq_of_lt hx, Nat.mod_self, add_zero,
      Nat.mod_eq_of_lt hx]
  · have hge : 10 ≤ x := by omega
    have hge20 : 20 ≤ x + 10 := by omega
    rw [Nat.mod_eq_sub_mod hge20]
    have hsub : x + 10 - 20 < 20 := by omega
    rw [Nat.mod_eq_of_lt hsub]
    have hxeq : x + 10 - 20 + 10 = x := by omega
    rw [hxeq, Nat.mod_eq_of_lt hx]

lemma half_step {a b r : ℕ} (ha : a < 20) (hb : b < 20) (hr : r < 20)
    (h : r = (a + b) % 20) (h10 : a = 10 ∨ b = 10) :
    (r + 10) % 20 = (if a = 10 then b else a) := by
  by_cases ha10 : a = 10
  · rw [if_pos ha10]
    have h' : r = (b + 10) % 20 := by rw [h, ha10, Nat.add_comm]
    rw [h']
    exact mod20_add10_add10 b hb
  · rw [if_neg ha10]
    have hb10 : b = 10 := by rcases h10 with h | h; exact absurd h ha10; exact h
    rw [hb10] at h
    rw [h]
    exact mod20_add10_add10 a ha

/-- Paper 32, Lemma `lem:half-position`. -/
theorem lem_half_position (hm : S.mult = 20) (hq : 26 ≤ S.q)
    (hprof : PosDeficitsEq S (profile20 S.q)) :
    (XcapD S).card ≤ 9 := by
  have hmod20 : ∀ a : ℕ, a % S.mult = a % 20 := by
    intro a; rw [hm]
  obtain ⟨hc1, hc3, hc2, hc1'⟩ := countVal_profile20 S.q hq
  -- unique residue with deficit q-2
  have hcount1 : deficitCount S (S.q - 2) = 1 := by
    have h := hprof (S.q - 2) (by omega)
    rw [h]; exact hc1
  obtain ⟨i, hi_prop, hi_uniq⟩ := (deficitCount_eq_one_iff S (S.q - 2)).mp hcount1
  have hi0 : i.1 ≠ 0 := hi_prop.1
  have hdi : deficit S i = S.q - 2 := hi_prop.2
  have hother3 : ∀ j : Fin S.mult, j.1 ≠ 0 → j ≠ i → 0 < deficit S j →
      deficit S j ≤ 3 := by
    intro j hj0 hji hjpos
    apply deficit_small_of_profile S hq hprof hj0 hjpos
    intro hd
    exact hji (hi_uniq j ⟨hj0, hd⟩)
  have hdouble : (2 * i.1) % S.mult = 0 :=
    lem_residue_doubling S hq i hi0 hdi hother3
  have hd20 : (2 * i.1) % 20 = 0 := by
    rw [← hmod20 (2 * i.1)]; exact hdouble
  have hi_lt : i.1 < 20 := by omega
  have hi_pos : 0 < i.1 := Nat.pos_of_ne_zero hi0
  have hi10 : i.1 = 10 := by
    interval_cases i.1 <;> simp_all
  -- partner residue r + 10 mod m
  let partner : Fin S.mult → Fin S.mult := fun r =>
    ⟨(r.1 + 10) % S.mult, Nat.mod_lt _ S.mult_pos⟩
  have partner_val : ∀ r : Fin S.mult, (partner r).1 = (r.1 + 10) % 20 := by
    intro r
    change (r.1 + 10) % S.mult = (r.1 + 10) % 20
    exact hmod20 (r.1 + 10)
  have r_lt20 : ∀ r : Fin S.mult, r.1 < 20 := by
    intro r; have := r.2; omega
  have partner_invol : ∀ r : Fin S.mult, partner (partner r) = r := by
    intro r
    apply Fin.ext
    change (((r.1 + 10) % S.mult) + 10) % S.mult = r.1
    rw [hmod20 (r.1 + 10), hmod20 (((r.1 + 10) % 20) + 10)]
    exact mod20_add10_add10 r.1 (r_lt20 r)
  have target_decomp : ∀ r : Fin S.mult, r ∈ targetRes S →
      S.aperyRep r = S.aperyRep i + S.aperyRep (partner r) ∧
        (partner r).1 ≠ 0 := by
    intro r hr
    have hr' := (mem_targetRes S).mp hr
    have hr0 : r.1 ≠ 0 := hr'.1
    obtain ⟨hrap, hrne0, y, hyap, hy0, z, hzap, hz0, hsum⟩ :=
      (mem_XcapD_apery S).mp hr'.2
    let a : Fin S.mult := ⟨y % S.mult, Nat.mod_lt _ S.mult_pos⟩
    let b : Fin S.mult := ⟨z % S.mult, Nat.mod_lt _ S.mult_pos⟩
    have harep : S.aperyRep a = y := aperyRep_of_mem S hyap
    have hbrep : S.aperyRep b = z := aperyRep_of_mem S hzap
    have ha0 : a.1 ≠ 0 := apery_mod_ne_zero S hyap hy0
    have hb0 : b.1 ≠ 0 := apery_mod_ne_zero S hzap hz0
    have hsum' : S.aperyRep a + S.aperyRep b = S.aperyRep r := by
      rw [harep, hbrep]; exact hsum
    have hdeficit := deficit_sum_ge_of_tight S (by omega : 2 ≤ S.q) hsum'
    have hda_or : deficit S a = S.q - 2 ∨ deficit S b = S.q - 2 := by
      by_contra hcon
      push_neg at hcon
      have ha_le : deficit S a ≤ 3 := by
        by_cases hpos : 0 < deficit S a
        · exact deficit_small_of_profile S hq hprof ha0 hpos hcon.1
        · omega
      have hb_le : deficit S b ≤ 3 := by
        by_cases hpos : 0 < deficit S b
        · exact deficit_small_of_profile S hq hprof hb0 hpos hcon.2
        · omega
      omega
    have ha_or : a = i ∨ b = i := by
      rcases hda_or with hda | hda
      · left; exact hi_uniq a ⟨ha0, hda⟩
      · right; exact hi_uniq b ⟨hb0, hda⟩
    have hrmod : r.1 = (a.1 + b.1) % S.mult := by
      have hmod := congrArg (fun n : ℕ => n % S.mult) hsum'
      rw [Nat.add_mod, S.aperyRep_mod, S.aperyRep_mod, S.aperyRep_mod] at hmod
      exact hmod.symm
    have hrmod20 : r.1 = (a.1 + b.1) % 20 := by
      rw [← hmod20 (a.1 + b.1)]
      exact hrmod
    let j : Fin S.mult := if a = i then b else a
    have hj_val : j.1 = (partner r).1 := by
      rw [partner_val r]
      have hstepp := half_step (r_lt20 a) (r_lt20 b) (r_lt20 r)
        hrmod20 (by
          rcases ha_or with h | h
          · left; rw [h]; exact hi10
          · right; rw [h]; exact hi10)
      by_cases hai : a = i
      · have hjeq : j = b := by simp [j, hai]
        rw [hjeq]
        have hai' : a.1 = 10 := by rw [hai]; exact hi10
        rw [hstepp, if_pos hai']
      · have hjeq : j = a := by simp [j, hai]
        rw [hjeq]
        have hai' : a.1 ≠ 10 := by
          intro h10
          apply hai
          exact Fin.ext (by rw [h10, hi10])
        rw [hstepp, if_neg hai']
    have hj0 : j.1 ≠ 0 := by
      unfold j
      by_cases hai : a = i
      · simp only [if_pos hai]; exact hb0
      · simp only [if_neg hai]; exact ha0
    have hj_eq : j = partner r := Fin.ext hj_val
    have hwr : S.aperyRep r = S.aperyRep i + S.aperyRep j := by
      unfold j
      by_cases hai : a = i
      · simp only [if_pos hai]
        rw [← hsum', hai]
      · simp only [if_neg hai]
        have hbi : b = i := by
          rcases ha_or with h | h
          · exact absurd h hai
          · exact h
        rw [← hsum', hbi, add_comm]
    have hwr' : S.aperyRep r = S.aperyRep i + S.aperyRep (partner r) := by
      rwa [hj_eq] at hwr
    exact ⟨hwr', by rw [← hj_val]; exact hj0⟩
  have no_partner : ∀ r : Fin S.mult, r ∈ targetRes S → partner r ∉ targetRes S := by
    intro r hr hpr
    have h1 := (target_decomp r hr).1
    have h2 := (target_decomp (partner r) hpr).1
    have hpinv := partner_invol r
    have hsub : S.aperyRep r = S.aperyRep i + (S.aperyRep i + S.aperyRep r) := by
      calc S.aperyRep r = S.aperyRep i + S.aperyRep (partner r) := h1
        _ = S.aperyRep i + (S.aperyRep i + S.aperyRep (partner (partner r))) := by
              rw [h2]
        _ = S.aperyRep i + (S.aperyRep i + S.aperyRep r) := by rw [hpinv]
    have hpos : 0 < S.aperyRep i := aperyRep_pos S hi0
    omega
  have target_ne_i : ∀ r : Fin S.mult, r ∈ targetRes S → r ≠ i := by
    intro r hr hri
    have h1 := target_decomp r hr
    have hpos : 0 < S.aperyRep i := aperyRep_pos S hi0
    have hpn : (partner i).1 ≠ 0 := by
      rw [← hri]; exact h1.2
    have hpos2 : 0 < S.aperyRep (partner i) := aperyRep_pos S hpn
    have heq : S.aperyRep i = S.aperyRep i + S.aperyRep (partner i) := by
      simpa [hri] using h1.1
    omega
  let f : Fin S.mult → ℕ := fun r => if r.1 < 10 then r.1 else r.1 - 10
  have hf_mem : ∀ r ∈ targetRes S, f r ∈ Finset.Ico 1 10 := by
    intro r hr
    have hr' := (mem_targetRes S).mp hr
    have hr0 : r.1 ≠ 0 := hr'.1
    have hne : r ≠ i := target_ne_i r hr
    have hlt : r.1 < 20 := r_lt20 r
    have h10 : r.1 ≠ 10 := by
      intro h10v
      apply hne
      exact Fin.ext (by rw [hi10, h10v])
    simp only [Finset.mem_Ico]
    unfold f
    split_ifs <;> omega
  have hf_inj : ∀ r ∈ targetRes S, ∀ s ∈ targetRes S, f r = f s → r = s := by
    intro r hr s hs heq
    have hlt_r : r.1 < 20 := r_lt20 r
    have hlt_s : s.1 < 20 := r_lt20 s
    unfold f at heq
    by_cases hr10 : r.1 < 10 <;> by_cases hs10 : s.1 < 10
    · simp only [if_pos hr10, if_pos hs10] at heq
      exact Fin.ext heq
    · simp only [if_pos hr10, if_neg hs10] at heq
      have hsval : s.1 = r.1 + 10 := by omega
      have hpv : (partner r).1 = s.1 := by
        rw [partner_val r]
        have hlt : r.1 + 10 < 20 := by omega
        rw [Nat.mod_eq_of_lt hlt]
        exact hsval.symm
      have hs_eq : s = partner r := Fin.ext hpv.symm
      exact absurd (hs_eq ▸ hs) (no_partner r hr)
    · simp only [if_neg hr10, if_pos hs10] at heq
      have hrval : r.1 = s.1 + 10 := by omega
      have hpv : (partner s).1 = r.1 := by
        rw [partner_val s]
        have hlt : s.1 + 10 < 20 := by omega
        rw [Nat.mod_eq_of_lt hlt]
        exact hrval.symm
      have hr_eq : r = partner s := Fin.ext hpv.symm
      exact absurd (hr_eq ▸ hr) (no_partner s hs)
    · simp only [if_neg hr10, if_neg hs10] at heq
      have : r.1 = s.1 := by omega
      exact Fin.ext this
  have hcard : (targetRes S).card ≤ (Finset.Ico 1 10).card :=
    Finset.card_le_card_of_injOn f hf_mem hf_inj
  have h9 : (Finset.Ico 1 10).card = 9 := by decide
  rw [h9] at hcard
  rw [← card_targetRes S]
  exact hcard

/-- Total depth equals the sum of the positive deficits. -/
lemma tau_eq_sum_deficit :
    tau S = ∑ r : Fin S.mult, (if r.1 = 0 then 0 else deficit S r) := by
  classical
  let sf : Finset (Fin S.mult) := Finset.univ.filter (fun r => r.1 ≠ 0)
  have hsum : ∑ r ∈ sf, deficit S r =
      ∑ x ∈ Xap S, Paper28MatchingBound.depth S x := by
    refine Finset.sum_bij (s := sf) (t := Xap S)
      (f := fun r : Fin S.mult => deficit S r)
      (g := fun x : ℕ => Paper28MatchingBound.depth S x)
      (fun r _ => S.aperyRep r) ?_ ?_ ?_ ?_
    · intro r hr
      have hr0 : r.1 ≠ 0 := (Finset.mem_filter.mp hr).2
      exact (mem_Xap S).mpr ⟨(S.mem_apery).mpr (S.aperyRep_apery r),
        aperyRep_ne_zero S hr0⟩
    · intro r1 _ r2 _ h
      exact aperyRep_inj S h
    · intro x hx
      have hx' := (mem_Xap S).mp hx
      let r : Fin S.mult := ⟨x % S.mult, Nat.mod_lt _ S.mult_pos⟩
      have hrval : S.aperyRep r = x := aperyRep_of_mem S hx'.1
      have hr0 : r.1 ≠ 0 := apery_mod_ne_zero S hx'.1 hx'.2
      refine ⟨r, ?_, hrval⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr0⟩
    · intro r _
      unfold Paper28MatchingBound.depth
      exact deficit_eq_depth S r
  have hdepth : ∀ r ∈ sf, Paper28MatchingBound.depth S (S.aperyRep r) = deficit S r := by
    intro r _
    unfold Paper28MatchingBound.depth
    rw [deficit_eq_depth S r]
  have hsum2 : ∑ r ∈ sf, deficit S r =
      ∑ r ∈ sf, Paper28MatchingBound.depth S (S.aperyRep r) := by
    apply Finset.sum_congr rfl
    intro r hr
    exact (hdepth r hr).symm
  calc tau S = ∑ x ∈ Xap S, Paper28MatchingBound.depth S x := rfl
    _ = ∑ r ∈ sf, deficit S r := hsum.symm
    _ = ∑ r ∈ sf, Paper28MatchingBound.depth S (S.aperyRep r) := hsum2
    _ = ∑ r ∈ sf, deficit S r := by
        apply Finset.sum_congr rfl; intro r hr; exact hdepth r hr
    _ = ∑ r : Fin S.mult, (if r.1 = 0 then 0 else deficit S r) := by
        dsimp only [sf]
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro r _
        by_cases h : r.1 = 0 <;> simp [h]

lemma L_card_eq_q_add_sum_deficit :
    S.L.card = S.q +
      ∑ r : Fin S.mult, (if r.1 = 0 then 0 else deficit S r) := by
  rw [L_card_eq_q_add_tau S, tau_eq_sum_deficit S]

/-- A fibre-wise sum formula. -/
lemma sum_fiber_eq {α : Type*} [DecidableEq α] (s : Finset α) (g : α → ℕ) (T : Finset ℕ)
    (hT : ∀ a ∈ s, g a ∈ T) :
    ∑ a ∈ s, g a = ∑ d ∈ T, d * (s.filter (fun a => g a = d)).card := by
  classical
  calc
    ∑ a ∈ s, g a
        = ∑ a ∈ s, ∑ d ∈ T, (if g a = d then d else 0) := by
          apply Finset.sum_congr rfl
          intro a ha
          rw [Finset.sum_eq_single (g a)]
          · simp
          · intro b _ hb; simp [Ne.symm hb]
          · intro h; exact absurd (hT a ha) h
    _ = ∑ d ∈ T, ∑ a ∈ s, (if g a = d then d else 0) := Finset.sum_comm
    _ = ∑ d ∈ T, d * (s.filter (fun a => g a = d)).card := by
          apply Finset.sum_congr rfl
          intro d _
          rw [← Finset.sum_filter]
          simp [Finset.sum_const, Nat.mul_comm]

/-- Sum of positive deficits from the profile `profile20 q`. -/
lemma sum_positive_deficits_profile20 (hq : 26 ≤ S.q)
    (hprof : PosDeficitsEq S (profile20 S.q)) :
    ∑ r : Fin S.mult, (if r.1 = 0 then 0 else deficit S r) = S.q + 22 := by
  classical
  obtain ⟨hcq, hc3, hc2, hc1⟩ := countVal_profile20 S.q hq
  let s : Finset (Fin S.mult) := Finset.univ.filter (fun r => r.1 ≠ 0)
  have hs_sum : ∑ r : Fin S.mult, (if r.1 = 0 then 0 else deficit S r) =
      ∑ r ∈ s, deficit S r := by
    have h1 : (∑ r : Fin S.mult, (if r.1 = 0 then 0 else deficit S r)) =
        ∑ r : Fin S.mult, (if r.1 ≠ 0 then deficit S r else 0) := by
      apply Finset.sum_congr rfl
      intro r _
      by_cases h : r.1 = 0 <;> simp [h]
    rw [h1]
    dsimp only [s]
    rw [Finset.sum_filter]
  rw [hs_sum]
  have hsplit : ∑ r ∈ s, deficit S r =
      ∑ r ∈ s.filter (fun r => 0 < deficit S r), deficit S r := by
    rw [← Finset.sum_filter_add_sum_filter_not s (fun r => 0 < deficit S r)
      (fun r => deficit S r)]
    have hzero : ∑ r ∈ s.filter (fun r => ¬ 0 < deficit S r), deficit S r = 0 := by
      apply Finset.sum_eq_zero
      intro r hr
      have h := (Finset.mem_filter.mp hr).2
      omega
    rw [hzero, add_zero]
  rw [hsplit]
  let s' : Finset (Fin S.mult) := s.filter (fun r => 0 < deficit S r)
  have hT : ∀ r ∈ s', deficit S r ∈ ({S.q - 2, 3, 2, 1} : Finset ℕ) := by
    intro r hr
    have hr' := (Finset.mem_filter.mp hr)
    have hr0 : r.1 ≠ 0 := (Finset.mem_filter.mp hr'.1).2
    have hpos : 0 < deficit S r := hr'.2
    have hposc : 0 < countVal (profile20 S.q) (deficit S r) := by
      have h := hprof (deficit S r) hpos
      rw [← h]
      exact (deficitCount_pos_iff S (deficit S r)).mpr ⟨r, hr0, rfl⟩
    have hmem := countVal_pos_mem hposc
    simp [profile20] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [sum_fiber_eq s' (fun r => deficit S r) ({S.q - 2, 3, 2, 1} : Finset ℕ) hT]
  have hcard : ∀ d ∈ ({S.q - 2, 3, 2, 1} : Finset ℕ),
      (s'.filter (fun r => deficit S r = d)).card = deficitCount S d := by
    intro d hd
    have hdpos : 0 < d := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      omega
    congr 1
    ext r
    simp only [s', s, deficitCount, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨_, _⟩, hdeq⟩
      exact ⟨by omega, hdeq⟩
    · rintro ⟨hr0, hdeq⟩
      exact ⟨⟨hr0, by omega⟩, hdeq⟩
  -- rewrite the sum over the four values
  have hq2 : S.q - 2 ≠ 3 ∧ S.q - 2 ≠ 2 ∧ S.q - 2 ≠ 1 := by omega
  have hsum : ∑ d ∈ ({S.q - 2, 3, 2, 1} : Finset ℕ),
      d * (s'.filter (fun r => deficit S r = d)).card =
      (S.q - 2) * 1 + 3 * 3 + 2 * 5 + 1 * 5 := by
    have hdq : deficitCount S (S.q - 2) = 1 := by
      have h := hprof (S.q - 2) (by omega); rw [h]; exact hcq
    have hd3 : deficitCount S 3 = 3 := by
      have h := hprof 3 (by omega); rw [h]; exact hc3
    have hd2 : deficitCount S 2 = 5 := by
      have h := hprof 2 (by omega); rw [h]; exact hc2
    have hd1 : deficitCount S 1 = 5 := by
      have h := hprof 1 (by omega); rw [h]; exact hc1
    rw [Finset.sum_insert (by simp [hq2.1, hq2.2.1, hq2.2.2]), Finset.sum_insert (by simp [show (3:ℕ) ≠ S.q - 2 by omega, show (3:ℕ) ≠ 2 by norm_num, show (3:ℕ) ≠ 1 by norm_num]),
      Finset.sum_insert (by simp [show (2:ℕ) ≠ S.q - 2 by omega, show (2:ℕ) ≠ 3 by norm_num, show (2:ℕ) ≠ 1 by norm_num]),
      Finset.sum_singleton]
    rw [hcard (S.q - 2) (by simp), hcard 3 (by simp), hcard 2 (by simp), hcard 1 (by simp)]
    rw [hdq, hd3, hd2, hd1]
    ring
  rw [hsum]
  omega

/-- Paper 32, Theorem `thm:q25-kill`, first assertion:
no multiplicity-21 depth `q ≥ 26` semigroup with deficits
`(q-2, 3^4, 2^5, 1^5)`. -/
theorem thm_q25_kill_part1 (hq : 26 ≤ S.q) (hm : S.mult = 21)
    (hprof : PosDeficitsEq S (profile21 S.q)) : False := by
  obtain ⟨hcq, hc3, hc2, hc1⟩ := countVal_profile21 S.q hq
  have hcount1 : deficitCount S (S.q - 2) = 1 := by
    have h := hprof (S.q - 2) (by omega)
    rw [h]; exact hcq
  obtain ⟨i, hi_prop, hi_uniq⟩ := (deficitCount_eq_one_iff S (S.q - 2)).mp hcount1
  have hi0 : i.1 ≠ 0 := hi_prop.1
  have hdi : deficit S i = S.q - 2 := hi_prop.2
  have hother3 : ∀ j : Fin S.mult, j.1 ≠ 0 → j ≠ i → 0 < deficit S j →
      deficit S j ≤ 3 := by
    intro j hj0 hji hjpos
    have hposc : 0 < countVal (profile21 S.q) (deficit S j) := by
      have h := hprof (deficit S j) hjpos
      rw [← h]
      exact (deficitCount_pos_iff S (deficit S j)).mpr ⟨j, hj0, rfl⟩
    have hmem := countVal_pos_mem hposc
    simp [profile21] at hmem
    rcases hmem with h | h | h | h
    · exact absurd (hi_uniq j ⟨hj0, h⟩) hji
    · omega
    · omega
    · omega
  have hdouble : (2 * i.1) % S.mult = 0 :=
    lem_residue_doubling S hq i hi0 hdi hother3
  have hd21 : (2 * i.1) % 21 = 0 := by rw [← hm]; exact hdouble
  have hlt : i.1 < 21 := by rw [← hm]; exact i.2
  have hpos : 0 < i.1 := Nat.pos_of_ne_zero hi0
  rcases i with ⟨iv, hiv⟩
  have hd21' : (2 * iv) % 21 = 0 := hd21
  have hlt' : iv < 21 := hlt
  have hpos' : 0 < iv := hpos
  interval_cases iv <;> simp_all

/-- Paper 32, Theorem `thm:q25-kill`, second assertion:
multiplicity-20 depth `q ≥ 26` semigroups with deficits `(q-2,3^3,2^5,1^5)`
satisfy `W(S) ≥ 2q + 242 > 0`. -/
theorem thm_q25_kill_part2 (hq : 26 ≤ S.q) (hm : S.mult = 20)
    (hprof : PosDeficitsEq S (profile20 S.q)) :
    (2 * (S.q : ℤ) + 242) ≤ S.W := by
  have hD := lem_half_position S hm hq hprof
  have hsum := sum_positive_deficits_profile20 S hq hprof
  have hL : (S.L.card : ℤ) = 2 * (S.q : ℤ) + 22 := by
    have hLnat : S.L.card = S.q + (S.q + 22) := by
      rw [L_card_eq_q_add_sum_deficit S, hsum]
    have hLz : (S.L.card : ℤ) = (S.q : ℤ) + ((S.q : ℤ) + 22) := by
      exact_mod_cast hLnat
    omega
  have hmZ : (S.mult : ℤ) = 20 := by exact_mod_cast hm
  have hDz : ((XcapD S).card : ℤ) ≤ 9 := by exact_mod_cast hD
  have hDn : ((XcapD S).card : ℤ) ≥ 0 := by exact_mod_cast Nat.zero_le _
  have hrhow : (S.embeddingDim : ℤ) = (S.mult : ℤ) - ((XcapD S).card : ℤ) := by
    have hme := mult_eq_embeddingDim_add_XcapD_card S
    have hcast : (S.mult : ℤ) = (S.embeddingDim : ℤ) + ((XcapD S).card : ℤ) := by
      exact_mod_cast hme
    omega
  have hrho : (S.conductor : ℤ) = (S.q : ℤ) * (S.mult : ℤ) - (S.rho : ℤ) := by
    have h := S.conductor_add_rho
    have hcast : (S.conductor : ℤ) + (S.rho : ℤ) =
        (S.q : ℤ) * (S.mult : ℤ) := by exact_mod_cast h
    omega
  have hW : S.W = (S.mult : ℤ) * (S.L.card : ℤ) -
      ((XcapD S).card : ℤ) * (S.L.card : ℤ) -
      ((S.q : ℤ) * (S.mult : ℤ) - (S.rho : ℤ)) := by
    unfold NumericalSemigroup.NS.W
    rw [hrhow, hrho]
    ring
  have hq2 : (S.q : ℤ) ≥ 26 := by exact_mod_cast hq
  have hLpos : 0 < (S.L.card : ℤ) := by omega
  have hrho_nonneg : 0 ≤ (S.rho : ℤ) := by exact_mod_cast Nat.zero_le S.rho
  have hWlower : (S.mult : ℤ) * (S.L.card : ℤ) -
      ((XcapD S).card : ℤ) * (S.L.card : ℤ) -
      ((S.q : ℤ) * (S.mult : ℤ) - (S.rho : ℤ)) ≥
      20 * (2 * (S.q : ℤ) + 22) - 9 * (2 * (S.q : ℤ) + 22) -
      ((S.q : ℤ) * 20 - 0) := by
    nlinarith [hDz, hDn, hmZ, hL, hrho_nonneg, hLpos]
  have : 20 * (2 * (S.q : ℤ) + 22) - 9 * (2 * (S.q : ℤ) + 22) -
      ((S.q : ℤ) * 20 - 0) = 2 * (S.q : ℤ) + 242 := by ring
  rw [hW]
  omega

end

end Paper32
end NumericalSemigroup
