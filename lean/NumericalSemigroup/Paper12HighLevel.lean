import NumericalSemigroup.Paper12Core
import NumericalSemigroup.Paper12Rhobound

/-!
# Paper 12: the high-level profile identity (`thm:highlevel`)

If `p_1 = 1` and the first nonempty primitive level `J ≥ 2` satisfies
`2(J-1) ≥ q`, then every sum of at least two left primitives (excluding the
multiplicity) is larger than every Apéry element.  Hence all exact-length
strata with `r ≥ 2` vanish and

`W_0(S) - rho(S) = n(n-1)(q-1) - n L_p(S)`.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup
open NumericalSemigroup.GeneralProfileBands

set_option maxHeartbeats 1000000

namespace NumericalSemigroup
namespace Paper12

noncomputable section

/-- Every element of an exact sumset has a representing list of the exact
length. -/
lemma exists_list_of_mem_sumExact {A : Finset ℕ} {r x : ℕ}
    (hx : x ∈ Section5.sumExact A r) :
    ∃ l : List ℕ, l.length = r ∧ (∀ a ∈ l, a ∈ A) ∧ l.sum = x := by
  induction r generalizing x with
  | zero =>
      rw [Section5.mem_sumExact_zero] at hx
      exact ⟨[], by simp, by simp, by simpa using hx.symm⟩
  | succ r ih =>
      rw [Section5.mem_sumExact_succ] at hx
      rcases hx with ⟨y, hy, a, ha, rfl⟩
      rcases ih hy with ⟨l, hlen, hmem, hsum⟩
      refine ⟨l ++ [a], ?_, ?_, ?_⟩
      · simp [hlen]
      · intro b hb
        rcases List.mem_append.mp hb with hb | hb
        · exact hmem b hb
        · rw [List.mem_singleton.mp hb]
          exact ha
      · simp [List.sum_append, hsum]

/-- The sum of a list of semigroup elements belongs to the semigroup. -/
lemma list_sum_mem_NS (S : NS) {l : List ℕ} (hl : ∀ a ∈ l, a ∈ S) :
    l.sum ∈ S := by
  induction l with
  | nil => change (0 : ℕ) ∈ S.carrier; exact S.zero_mem
  | cons a t ih =>
      rw [List.sum_cons]
      exact S.add_mem (hl a (by simp))
        (ih (fun b hb => hl b (by simp [hb])))

/-- If every list entry is at least `c`, then the list sum is at least
`length * c`. -/
lemma list_length_mul_le_sum (l : List ℕ) (c : ℕ) (hl : ∀ a ∈ l, c ≤ a) :
    l.length * c ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
      have ha := hl a (by simp)
      have ht := ih (fun b hb => hl b (by simp [hb]))
      calc
        (a :: t).length * c = (t.length + 1) * c := by simp
        _ = t.length * c + c := by rw [Nat.add_mul, one_mul]
        _ ≤ t.sum + a := Nat.add_le_add ht ha
        _ = (a :: t).sum := by rw [List.sum_cons, Nat.add_comm]

/-- The multiplicity belongs to the first level `Plevel 1`. -/
lemma mult_mem_Plevel_one (S : NS) (hq : 2 ≤ S.q) :
    S.mult ∈ S.Plevel 1 := by
  have hprim : S.IsPrimitive S.mult := by
    refine ⟨S.mult_mem, S.mult_pos, ?_⟩
    intro y z hy hz hypos hzpos heq
    have hyge := S.mult_le hy hypos
    have hzge := S.mult_le hz hzpos
    omega
  refine (S.mem_Plevel).2 ⟨S.mult_mem, ?_, (S.mem_primitives).2 hprim⟩
  unfold NS.inLevel
  have hm := S.mult_pos
  have hr := S.rho_lt_mult
  constructor <;> omega

/-- Under `p_1 = 1`, every left primitive other than `m` has level at least
the first occupied level `J ≥ 2`. -/
lemma level_ge_of_p1_eq_one {S : NS} (hq : 2 ≤ S.q)
    (hp1 : S.p 1 = 1) {J : ℕ} (hJ2 : 2 ≤ J)
    (hJmin : ∀ u, 2 ≤ u → u < J → S.p u = 0) :
    ∀ a ∈ S.Pleft, a ≠ S.mult → J * S.mult - S.rho ≤ a := by
  classical
  -- With `p_1 = 1`, the first level is exactly `{m}`.
  have hP1 : S.Plevel 1 = {S.mult} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    refine ⟨mult_mem_Plevel_one S hq, ?_⟩
    intro x hx
    have hp1' : (S.Plevel 1).card = 1 := by simpa [NS.p] using hp1
    have hcard : (S.Plevel 1).card ≤ 1 := by omega
    exact (Finset.card_le_one.mp hcard) x hx S.mult (mult_mem_Plevel_one S hq)
  intro a ha hane
  rcases (S.mem_Pleft).1 ha with ⟨hpprim, _hac⟩
  -- Locate the level of `a`.
  have hmem := GeneralProfileBands.Pleft_eq_biUnion_Plevel_gen S hq
  have hmem' : a ∈ (Finset.Icc 1 (S.q - 1)).biUnion S.Plevel := by
    rw [← hmem]
    exact ha
  rcases Finset.mem_biUnion.mp hmem' with ⟨u, hu, hau⟩
  rcases Finset.mem_Icc.mp hu with ⟨hu1, huq⟩
  have hlevel : S.inLevel u a := ((S.mem_Plevel).1 hau).2.1
  have hlower : u * S.mult - S.rho ≤ a := hlevel.1
  -- `u ≠ 1`, because level one contains only the multiplicity.
  have hune1 : u ≠ 1 := by
    intro h
    subst u
    have : a = S.mult := Finset.mem_singleton.mp (by
      rw [← hP1]
      exact hau)
    exact hane this
  have hu2 : 2 ≤ u := by omega
  have hJu : J ≤ u := by
    by_contra hnot
    have hlt : u < J := by omega
    have hzero := hJmin u hu2 hlt
    have hpos : 0 < S.p u := Finset.card_pos.mpr ⟨a, hau⟩
    omega
  have hmono : J * S.mult - S.rho ≤ u * S.mult - S.rho :=
    Nat.sub_le_sub_right (Nat.mul_le_mul_right S.mult hJu) S.rho
  exact le_trans hmono hlower

/-- Under the high-level hypotheses, every exact-`r` stratum with `r ≥ 2`
is empty. -/
lemma gStratum_eq_empty_highlevel (S : NS) (hq : 4 ≤ S.q)
    (hp1 : S.p 1 = 1) {J : ℕ} (hJ2 : 2 ≤ J) (hJq : J ≤ S.q - 1)
    (hJpos : 0 < S.p J)
    (hJmin : ∀ u, 2 ≤ u → u < J → S.p u = 0)
    (hJbig : S.q ≤ 2 * (J - 1))
    {j r : ℕ} (hj1 : 1 ≤ j) (hjq : j ≤ S.q) (hr : 2 ≤ r) :
    Depth5Gen.gStratum S S.Pleft j r = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  rcases (Depth5Gen.mem_gStratum).mp hx with ⟨hxapery, hxexact, -⟩
  have hxX : x ∈ S.Xlevel j :=
    Depth5Bands.aperyLevel_subset_Xlevel S j hxapery
  have hxAp : x ∈ S.apery := ((S.mem_Xlevel).1 hxX).1
  -- Represent `x` by a list of `r` left primitives.
  rcases exists_list_of_mem_sumExact hxexact with ⟨l, hlen, hlmem, hsum⟩
  have hlS : ∀ a ∈ l, a ∈ S := by
    intro a ha
    exact ((S.mem_primitives).1 ((S.mem_Pleft).1 (hlmem a ha)).1).1
  -- The list cannot contain `m`: otherwise `x - m ∈ S`, contradicting
  -- the Apéry property of `x`.
  have hm_not_mem : S.mult ∉ l := by
    intro hmem
    have hrest_sum : (l.erase S.mult).sum ∈ S := by
      apply list_sum_mem_NS S
      intro b hb
      exact hlS b (List.mem_of_mem_erase hb)
    have hsum_erase : S.mult + (l.erase S.mult).sum = x := by
      rw [← hsum]
      exact List.sum_erase hmem
    have hxm_eq : x - S.mult = (l.erase S.mult).sum := by omega
    have hx_ge_m : S.mult ≤ x := by omega
    have hxIs : S.IsApery x := (S.mem_apery).1 hxAp
    rcases hxIs.2 with hlt | hnot
    · omega
    · exact hnot (by rw [hxm_eq]; exact hrest_sum)
  -- Every summand is at least `J m - rho`.
  have hlow : ∀ a ∈ l, J * S.mult - S.rho ≤ a := by
    intro a ha
    have hane : a ≠ S.mult := fun heq => hm_not_mem (heq ▸ ha)
    exact level_ge_of_p1_eq_one (by omega) hp1 hJ2 hJmin a (hlmem a ha) hane
  -- Summing the lower bounds gives `r (J m - rho) ≤ x`.
  have hsum_lower : r * (J * S.mult - S.rho) ≤ x := by
    have hlist := list_length_mul_le_sum l (J * S.mult - S.rho) hlow
    rw [hlen, hsum] at hlist
    exact hlist
  -- Upper bound from the Apéry property: `x + rho < (q+1)m`.
  have hupper : (x : ℤ) + (S.rho : ℤ) < ((S.q : ℤ) + 1) * (S.mult : ℤ) := by
    have hle := S.apery_le_frob_add_mult hxAp
    have hc := S.conductor_add_rho
    unfold NS.conductor at hc
    have hnat : x + S.rho + 1 ≤ (S.q + 1) * S.mult := by
      have hmul : (S.q + 1) * S.mult = S.q * S.mult + S.mult := by ring
      omega
    have hZ : (x : ℤ) + (S.rho : ℤ) + 1 ≤
        (((S.q + 1) * S.mult : ℕ) : ℤ) := by exact_mod_cast hnat
    have hq1 : (((S.q + 1 : ℕ) : ℤ)) = (S.q : ℤ) + 1 := by push_cast; ring
    rw [Nat.cast_mul, hq1] at hZ
    linarith
  -- Lower bound: `x + rho > (q+1)m`.
  have hstrict : ((S.q : ℤ) + 1) * (S.mult : ℤ) <
      (x : ℤ) + (S.rho : ℤ) := by
    have hmpos : (0 : ℤ) < (S.mult : ℤ) := by exact_mod_cast S.mult_pos
    have hrho_lt : (S.rho : ℤ) < (S.mult : ℤ) := by
      exact_mod_cast S.rho_lt_mult
    have hrZ : (2 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
    have hJZ : (2 : ℤ) ≤ (J : ℤ) := by exact_mod_cast hJ2
    have hbigZ : (S.q : ℤ) ≤ 2 * ((J : ℤ) - 1) := by
      have hsubJ : ((J - 1 : ℕ) : ℤ) = (J : ℤ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ J)]
        norm_num
      have hbigCast : (S.q : ℤ) ≤ 2 * ((J - 1 : ℕ) : ℤ) := by
        exact_mod_cast hJbig
      rwa [hsubJ] at hbigCast
    -- Cast the lower bound.
    have hlowZ : (r : ℤ) * ((J : ℤ) * (S.mult : ℤ) - (S.rho : ℤ)) ≤
        (x : ℤ) := by
      have hmulpos : S.rho ≤ J * S.mult := by
        have : S.mult ≤ J * S.mult := by
          have hJ1 : 1 ≤ J := by omega
          calc S.mult = 1 * S.mult := (one_mul _).symm
            _ ≤ J * S.mult := Nat.mul_le_mul_right S.mult hJ1
        omega
      have hcast : ((r * (J * S.mult - S.rho) : ℕ) : ℤ) ≤ (x : ℤ) := by
        exact_mod_cast hsum_lower
      have hsub : ((J * S.mult - S.rho : ℕ) : ℤ) =
          (J : ℤ) * (S.mult : ℤ) - (S.rho : ℤ) := by
        rw [Nat.cast_sub hmulpos]
        push_cast
        ring
      push_cast at hcast
      rw [hsub] at hcast
      exact hcast
    -- The `rho` strict inequality.
    have hmul_rho : ((r : ℤ) - 1) * (S.rho : ℤ) <
        ((r : ℤ) - 1) * (S.mult : ℤ) := by
      apply mul_lt_mul_of_pos_left hrho_lt
      linarith
    have hqle : (S.q : ℤ) + 1 ≤ (r : ℤ) * ((J : ℤ) - 1) + 1 := by
      have hJm1 : (0 : ℤ) ≤ (J : ℤ) - 1 := by linarith
      have hrJ : 2 * ((J : ℤ) - 1) ≤ (r : ℤ) * ((J : ℤ) - 1) :=
        mul_le_mul_of_nonneg_right hrZ hJm1
      linarith
    have hqmul : ((S.q : ℤ) + 1) * (S.mult : ℤ) ≤
        ((r : ℤ) * ((J : ℤ) - 1) + 1) * (S.mult : ℤ) :=
      mul_le_mul_of_nonneg_right hqle (le_of_lt hmpos)
    have hmid : ((r : ℤ) * ((J : ℤ) - 1) + 1) * (S.mult : ℤ) <
        (r : ℤ) * ((J : ℤ) * (S.mult : ℤ) - (S.rho : ℤ)) + (S.rho : ℤ) := by
      nlinarith [hmul_rho]
    linarith
  linarith

/-- **Theorem `thm:highlevel`**: under `p_1=1` and `2(J-1) ≥ q`, all
exact-length strata with `r ≥ 2` vanish and
`W_0 - rho = n(n-1)(q-1) - n L_p`. -/
theorem thm_highlevel (S : NS) (hq : 4 ≤ S.q)
    (hp1 : S.p 1 = 1) {J : ℕ} (hJ2 : 2 ≤ J) (hJq : J ≤ S.q - 1)
    (hJpos : 0 < S.p J)
    (hJmin : ∀ u, 2 ≤ u → u < J → S.p u = 0)
    (hJbig : S.q ≤ 2 * (J - 1)) :
    (∀ j r : ℕ, 1 ≤ j → j ≤ S.q → 2 ≤ r →
      Depth5Gen.gStratum S S.Pleft j r = ∅) ∧
    S.W0 - (S.rho : ℤ) =
      (S.Pleft.card : ℤ) * ((S.Pleft.card : ℤ) - 1) * ((S.q : ℤ) - 1) -
        (S.Pleft.card : ℤ) * (Lp S : ℤ) := by
  have hempty : ∀ j r : ℕ, 1 ≤ j → j ≤ S.q → 2 ≤ r →
      Depth5Gen.gStratum S S.Pleft j r = ∅ := by
    intro j r hj1 hjq hr
    exact gStratum_eq_empty_highlevel S hq hp1 hJ2 hJq hJpos hJmin hJbig
      hj1 hjq hr
  have hb : ∀ j ∈ Finset.Icc 2 S.q, bLevel S j = 0 := by
    intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨hj2, hjq⟩
    unfold bLevel
    apply Finset.sum_eq_zero
    intro r hr
    rcases Finset.mem_Icc.mp hr with ⟨hr2, _⟩
    unfold Depth5Gen.gbeta
    rw [hempty j r (by omega) hjq hr2]
    rfl
  have hsumzero : (∑ j ∈ Finset.Icc 2 S.q,
      (((S.Pleft.card : ℤ) * ((S.q : ℤ) - (j : ℤ)) - (S.q : ℤ)) *
        (bLevel S j : ℤ))) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [hb j hj]
    simp
  constructor
  · exact hempty
  · have hexp := expansion_beta S hq
    rw [hsumzero] at hexp
    simpa using hexp

end

end Paper12
end NumericalSemigroup
