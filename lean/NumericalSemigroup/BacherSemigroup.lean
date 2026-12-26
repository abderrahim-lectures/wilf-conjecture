import NumericalSemigroup.AperyCertificate
import NumericalSemigroup.N2Assembly
import NumericalSemigroup.GeneralProfileBands
import NumericalSemigroup.BacherCore

/-!
# Structural Apéry and level analysis of Bacher semigroups

For a parameter tuple `D : BacherData` we build the numerical semigroup
`S = <{m} ∪ Γ> ∪ [c,∞)` with `Γ = {g + delta_i}` and prove, without
enumerating sumsets:

* `S.mult = m`, `S.conductor = c`, `S.q = q`, `S.rho = 0`;
* the `k`-fold sums of Γ (`k ≤ h`) are Apéry elements whose level is
  `floor(k g / m)`, residues in disjoint intervals, and count
  `C(r+k-1,k)`;
* the Apéry level counts, `d_q`, `|L|` and `W₀` are given by the finite
  binomial sums;
* the left primitives are exactly `{m} ∪ Γ`, so the profile is concentrated.
-/

open scoped BigOperators
open NumericalSemigroup
open BacherOrdinaryFail

namespace BacherOrdinaryFail

/-- Parameters and arithmetic verification data for a Bacher example. -/
structure BacherData where
  /-- regularity parameter `h` -/
  h : ℕ
  /-- number of offsets in `Delta` (so `n = r + 1`) -/
  r : ℕ
  /-- base of the powers in `Delta` -/
  B : ℕ
  /-- first Farey numerator -/
  a : ℕ
  /-- first Farey predecessor numerator -/
  ap : ℕ
  /-- first Farey predecessor denominator -/
  bp : ℕ
  /-- depth -/
  q : ℕ
  /-- largest offset `B^(r-2)` -/
  d : ℕ
  /-- multiplicity -/
  m : ℕ
  /-- generator shift -/
  g : ℕ
  /-- conductor -/
  c : ℕ
  /-- `r ≥ 2` -/
  hr2 : 2 ≤ r
  /-- `B ≥ 2` -/
  hB2 : 2 ≤ B
  /-- `h < B` -/
  hhB : h < B
  /-- `h ≥ 2` -/
  hh2 : 2 ≤ h
  /-- `m ≥ 2` -/
  hm2 : 2 ≤ m
  /-- `c ≥ 2` -/
  hc2 : 2 ≤ c
  /-- `m ≤ c` -/
  hmc : m ≤ c
  /-- depth at least four -/
  hq4 : 4 ≤ q
  /-- `c = q m` (so `rho = 0`) -/
  hc_eq : c = q * m
  /-- `d = B^(r-2)` -/
  hd_eq : d = B ^ (r - 2)
  /-- generator formula `g = (a+a')(h d+1) - a b' d` -/
  hg_eq : g = (a + ap) * (h * d + 1) - a * bp * d
  /-- conductor formula `c + m = h(g+d) + 1` -/
  hc_def : c + m = h * (g + d) + 1
  /-- `m < g` (first-level generators start above `m`) -/
  hg_gt_m : m < g
  /-- `g + d < 2 m` (all generators lie in `I_1`) -/
  hgd_lt_2m : g + d < 2 * m
  /-- `h d < m` -/
  hhd_lt_m : h * d < m
  /-- `floor(h g / m) = q` -/
  hlevel_h : h * g / m = q
  /-- the `k`-fold generator sums stay below the next multiple of `m` -/
  hlevel_bound : ∀ k : Fin (h + 1),
    k.1 * g + k.1 * d < (k.1 * g / m + 1) * m
  /-- residue intervals of different lengths are disjoint -/
  hres_disjoint : ∀ k k' : Fin (h + 1), k < k' →
    ((k.1 * g) % m + k.1 * d < (k'.1 * g) % m ∨
      (k'.1 * g) % m + k'.1 * d < (k.1 * g) % m)
  /-- for `k < h` the residue interval stays strictly below `m - 1` -/
  hres_lt : ∀ k : Fin (h + 1), k.1 < h →
    (k.1 * g) % m + k.1 * d < m - 1
  /-- explicit residue at `k = h` -/
  hrem_h : (h * g) % m = m - h * d - 1
  /-- `(h+1) g > c + m` -/
  hnext : c + m < (h + 1) * g

namespace BacherData

variable (D : BacherData)

/-- Generator with index `i`: `g + delta B r i`. -/
def gamma (i : Fin D.r) : ℕ := genOf D.g D.B D.r i

/-- The list of generators `Γ`. -/
def gammaList : List ℕ := List.ofFn D.gamma

/-- The full generator list `m :: Γ`. -/
def gs : List ℕ := D.m :: D.gammaList

/-- Every `gamma i` is at least `m`. -/
lemma gamma_ge_m (i : Fin D.r) : D.m ≤ D.gamma i := by
  unfold gamma genOf
  have := D.hg_gt_m
  omega

/-- Every element of `gs` is at least `m`. -/
lemma gs_ge_m : ∀ x ∈ D.gs, D.m ≤ x := by
  intro x hx
  simp only [gs, gammaList, List.mem_cons, List.mem_ofFn] at hx
  rcases hx with rfl | ⟨i, rfl⟩
  · exact le_rfl
  · exact D.gamma_ge_m i

/-- `m` belongs to `gs`. -/
lemma m_mem_gs : D.m ∈ D.gs := by
  simp [gs]

/-- The numerical semigroup `S = <{m} ∪ Γ> ∪ [c,∞)`. -/
noncomputable def NS : NumericalSemigroup.NS :=
  AperyCertificate.ofGenerators D.m (by have := D.hm2; omega) D.hm2 D.gs D.gs_ge_m D.m_mem_gs
    D.c (by have := D.hc2; omega) D.hmc

/-- The multiplicity of `NS` is `m`. -/
lemma mult_eq : D.NS.mult = D.m := by
  unfold NS
  exact AperyCertificate.mult_ofGenerators D.m (by have := D.hm2; omega) D.hm2 D.gs D.gs_ge_m
    D.m_mem_gs D.c (by have := D.hc2; omega) D.hmc

/-- `gamma i` is a generator, hence in `gs`. -/
lemma gamma_mem_gs (i : Fin D.r) : D.gamma i ∈ D.gs := by
  simp [gs, gammaList]

end BacherData

end BacherOrdinaryFail

namespace BacherOrdinaryFail

/-- If `x ∈ S` then every natural multiple `n * x` lies in `S`. -/
lemma ns_nat_mul_mem (S : NumericalSemigroup.NS) {x : ℕ} (hx : x ∈ S) :
    ∀ n : ℕ, n * x ∈ S := by
  intro n
  induction n with
  | zero => rw [Nat.zero_mul]; exact S.zero_mem
  | succ n ih =>
      rw [Nat.succ_mul]
      exact S.add_mem ih hx

/-- A finite sum of elements of `S` lies in `S`. -/
lemma ns_finset_sum_mem (S : NumericalSemigroup.NS) {ι : Type*}
    (t : Finset ι) (f : ι → ℕ) (hf : ∀ i ∈ t, f i ∈ S) :
    (∑ i ∈ t, f i) ∈ S := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact S.zero_mem
  | insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact S.add_mem (hf a (Finset.mem_insert_self a t))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

end BacherOrdinaryFail

namespace BacherOrdinaryFail

namespace BacherData

variable (D : BacherData)

/-- The generators `Gamma` are pairwise distinct. -/
lemma gamma_injective : Function.Injective D.gamma := by
  intro i j h
  unfold BacherData.gamma genOf at h
  have h' : delta D.B D.r i = delta D.B D.r j := by omega
  exact delta_injective D.B D.r D.hB2 h'

/-- `symVal` as a linear combination of the generators `gamma i`. -/
lemma symVal_eq_sum_gamma (k : ℕ) (s : Sym (Fin D.r) k) :
    symVal D.g D.B D.r k s = ∑ i : Fin D.r,
      Multiset.count i (s : Multiset (Fin D.r)) * D.gamma i := by
  have hsum : (∑ i : Fin D.r,
      Multiset.count i (s : Multiset (Fin D.r)) * D.gamma i) =
      (∑ i : Fin D.r, Multiset.count i (s : Multiset (Fin D.r))) * D.g +
        ∑ i : Fin D.r,
          Multiset.count i (s : Multiset (Fin D.r)) * delta D.B D.r i := by
    simp_rw [gamma, genOf, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
  rw [symVal, hsum, sum_count_fin]
  have hcard : (s : Multiset (Fin D.r)).card = k := s.2
  rw [hcard, Nat.mul_comm k D.g]
  simp [symOffset]

/-- Every `symVal` lies in `S`. -/
lemma symVal_mem (k : ℕ) (s : Sym (Fin D.r) k) : symVal D.g D.B D.r k s ∈ D.NS := by
  rw [symVal_eq_sum_gamma]
  apply ns_finset_sum_mem
  intro i _
  apply ns_nat_mul_mem
  have hmem : D.gamma i ∈ AperyCertificate.genCarrier D.gs D.c :=
    Or.inl (AperyCertificate.InMonoid.of_mem (D.gamma_mem_gs i))
  change D.gamma i ∈ D.NS.carrier
  simpa [NS, AperyCertificate.ofGenerators] using hmem

/-- A list sum of elements of `gs` is `a*m` plus a `symVal`. -/
lemma list_sum_to_symVal :
    ∀ (l : List ℕ), (∀ g ∈ l, g ∈ D.gs) →
      ∃ (a k : ℕ) (s : Sym (Fin D.r) k),
        l.sum = a * D.m + symVal D.g D.B D.r k s := by
  intro l
  induction l with
  | nil =>
      intro _
      refine ⟨0, 0, Sym.nil, ?_⟩
      simp [symVal, symOffset, Sym.coe_nil]
  | cons x t ih =>
      intro hl
      have hx : x ∈ D.gs := hl x (by simp)
      have ht : ∀ g ∈ t, g ∈ D.gs := fun g hg => hl g (by simp [hg])
      rcases ih ht with ⟨a, k, s, hsum⟩
      simp only [gs, gammaList, List.mem_cons, List.mem_ofFn] at hx
      rcases hx with rfl | ⟨i, rfl⟩
      · refine ⟨a + 1, k, s, ?_⟩
        simp only [List.sum_cons, hsum]
        rw [Nat.add_mul, Nat.one_mul]
        omega
      · refine ⟨a, k + 1, Sym.cons i s, ?_⟩
        simp only [List.sum_cons, hsum]
        have hvc := symVal_cons D.g D.B D.r k i s
        unfold BacherData.gamma
        omega

/-- Forward direction: an element of the monoid generated by `gs` has the
form `a*m + symVal`. -/
lemma inMonoid_to_symVal {x : ℕ} (h : AperyCertificate.InMonoid D.gs x) :
    ∃ (a k : ℕ) (s : Sym (Fin D.r) k),
      x = a * D.m + symVal D.g D.B D.r k s := by
  rcases h with ⟨l, hl, hsum⟩
  rcases D.list_sum_to_symVal l hl with ⟨a, k, s, hs⟩
  exact ⟨a, k, s, by rw [← hsum, hs]⟩

/-- The level bound in natural-number form. -/
lemma level_bound_nat {k : ℕ} (hk : k ≤ D.h) :
    k * D.g + k * D.d < (k * D.g / D.m + 1) * D.m := by
  simpa using D.hlevel_bound ⟨k, by omega⟩

/-- The disjointness of residue intervals in natural-number form. -/
lemma res_disjoint_nat {k k' : ℕ} (hk : k ≤ D.h) (hk' : k' ≤ D.h) (hlt : k < k') :
    ((k * D.g) % D.m + k * D.d < (k' * D.g) % D.m ∨
      (k' * D.g) % D.m + k' * D.d < (k * D.g) % D.m) := by
  have h := D.hres_disjoint ⟨k, by omega⟩ ⟨k', by omega⟩
    (by simpa [Fin.lt_def] using hlt)
  simpa using h

/-- The strict bound below `m - 1` in natural-number form. -/
lemma res_lt_nat {k : ℕ} (hk : k ≤ D.h) (hlt : k < D.h) :
    (k * D.g) % D.m + k * D.d < D.m - 1 := by
  have h := D.hres_lt ⟨k, by omega⟩ hlt
  simpa using h

/-- The residue upper bound `rem k + k d < m`. -/
lemma residue_lt {k : ℕ} (hk : k ≤ D.h) :
    (k * D.g) % D.m + k * D.d < D.m := by
  have hb := D.level_bound_nat hk
  have hb2 : k * D.g + k * D.d < D.m * (k * D.g / D.m) + D.m := by
    have hcomm : (k * D.g / D.m + 1) * D.m =
        D.m * (k * D.g / D.m) + D.m := by ring
    rw [hcomm] at hb
    exact hb
  have hdiv := Nat.div_add_mod (k * D.g) D.m
  have hm : 0 < D.m := by have := D.hm2; omega
  omega

/-- The residue of `symVal k s` is `(k g % m) + symOffset`. -/
lemma symVal_mod_eq {k : ℕ} (hk : k ≤ D.h) (s : Sym (Fin D.r) k) :
    symVal D.g D.B D.r k s % D.m =
      (k * D.g) % D.m + symOffset D.B D.r k s := by
  have hdiv := Nat.div_add_mod (k * D.g) D.m
  have hlt := D.residue_lt hk
  have hoff : symOffset D.B D.r k s ≤ k * D.d :=
    symOffset_le D.B D.r k D.d (by have := D.hB2; omega) D.hr2 D.hd_eq s
  have hlt2 : (k * D.g) % D.m + symOffset D.B D.r k s < D.m := by omega
  have hsym : symVal D.g D.B D.r k s =
      k * D.g + symOffset D.B D.r k s := by
    unfold symVal; rw [Nat.mul_comm D.g k]
  rw [hsym]
  have heq : k * D.g + symOffset D.B D.r k s =
      D.m * (k * D.g / D.m) + ((k * D.g) % D.m + symOffset D.B D.r k s) := by omega
  rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt2]

/-- `(q m - 1) % m = m - 1` for `q ≥ 1` and `m ≥ 2`. -/
lemma q_mul_sub_one_mod (q m : ℕ) (hq : 1 ≤ q) (hm : 2 ≤ m) :
    (q * m - 1) % m = m - 1 := by
  have hdecomp : q * m - 1 = (m - 1) + (q - 1) * m := by
    have hq1 : q = (q - 1) + 1 := by omega
    have hqm : q * m = (q - 1) * m + m := by
      conv_lhs => rw [hq1]
      rw [Nat.add_mul, Nat.one_mul]
    omega
  rw [hdecomp, Nat.mul_comm (q - 1) m, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
  omega

/-- `c - 1` is not in the monoid generated by `gs`. -/
lemma conductor_gap : D.c - 1 ∉ AperyCertificate.genCarrier D.gs D.c := by
  intro hmem
  change AperyCertificate.InMonoid D.gs (D.c - 1) ∨ D.c ≤ D.c - 1 at hmem
  rcases hmem with hin | htail
  · rcases D.inMonoid_to_symVal hin with ⟨a, k, s, hx⟩
    have hc2 := D.hc2
    have hm2 := D.hm2
    have hq4 := D.hq4
    have hB2 := D.hB2
    have hr2 := D.hr2
    have hsym_le : symVal D.g D.B D.r k s ≤ D.c - 1 := by omega
    have hk_le : k ≤ D.h := by
      by_contra hknot
      have hkg_le : (D.h + 1) * D.g ≤ k * D.g :=
        Nat.mul_le_mul_right D.g (by omega)
      have hsym_ge : k * D.g ≤ symVal D.g D.B D.r k s := by
        unfold symVal
        have : 0 ≤ symOffset D.B D.r k s := Nat.zero_le _
        rw [Nat.mul_comm D.g k]
        omega
      have hnext := D.hnext
      omega
    have hres_c : (D.c - 1) % D.m = D.m - 1 := by
      rw [D.hc_eq]
      exact q_mul_sub_one_mod D.q D.m (by omega) D.hm2
    have hmod : symVal D.g D.B D.r k s % D.m = D.m - 1 := by
      have h1 : (D.c - 1) % D.m = symVal D.g D.B D.r k s % D.m := by
        rw [hx, Nat.mul_comm a D.m, Nat.mul_add_mod]
      rw [hres_c] at h1
      exact h1.symm
    rw [D.symVal_mod_eq hk_le s] at hmod
    have hoff := symOffset_le D.B D.r k D.d (by have := D.hB2; omega) D.hr2 D.hd_eq s
    rcases lt_or_eq_of_le hk_le with hk_lt | hk_eq
    · have hlt := D.res_lt_nat hk_le hk_lt
      omega
    · have hremk : (k * D.g) % D.m = D.m - k * D.d - 1 := by
        rw [hk_eq, D.hrem_h]
      have hkd_lt : k * D.d < D.m := by
        rw [hk_eq]
        exact D.hhd_lt_m
      have hoff_eq : symOffset D.B D.r k s = k * D.d := by omega
      have hsym_val : symVal D.g D.B D.r k s = D.c + D.m - 1 := by
        unfold symVal
        rw [Nat.mul_comm D.g k, hoff_eq]
        have hdef := D.hc_def
        have hkgd : k * (D.g + D.d) = D.h * (D.g + D.d) := by rw [hk_eq]
        have hkd : k * D.g + k * D.d = k * (D.g + D.d) := by
          rw [Nat.mul_add]
        have hck : D.h * (D.g + D.d) = D.c + D.m - 1 := by omega
        omega
      omega
  · have hc2 := D.hc2
    omega

end BacherData

end BacherOrdinaryFail

namespace BacherOrdinaryFail

/-- Injectivity of the offset map for any positive number of generators. -/
lemma symOffset_inj_of_pos (B r k : ℕ) (hB : 2 ≤ B) (hr : 1 ≤ r) (hk : k < B) :
    Function.Injective (fun s : Sym (Fin r) k => symOffset B r k s) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  subst hm
  exact symOffset_injective B m k hB hk

end BacherOrdinaryFail

namespace BacherOrdinaryFail
namespace BacherData

variable (D : BacherData)

/-- The conductor of `NS` is `c`. -/
lemma conductor_eq : D.NS.conductor = D.c := by
  unfold NS
  exact AperyCertificate.conductor_ofGenerators D.m (by have := D.hm2; omega) D.hm2
    D.gs D.gs_ge_m D.m_mem_gs D.c (by have := D.hc2; omega) D.hmc D.conductor_gap

/-- The depth of `NS` is `q`. -/
lemma q_eq : D.NS.q = D.q := by
  have hqgen : D.NS.q = (D.c + D.m - 1) / D.m := by
    unfold NS
    exact AperyCertificate.q_ofGenerators D.m (by have := D.hm2; omega) D.hm2
      D.gs D.gs_ge_m D.m_mem_gs D.c (by have := D.hc2; omega) D.hmc D.conductor_gap
  rw [hqgen]
  apply Nat.div_eq_of_lt_le
  · rw [D.hc_eq]
    have hm2 := D.hm2
    omega
  · rw [D.hc_eq, Nat.add_mul, Nat.one_mul]
    have hm2 := D.hm2
    omega

/-- `rho = 0`. -/
lemma rho_eq : D.NS.rho = 0 := by
  unfold NumericalSemigroup.NS.rho
  rw [D.q_eq, D.mult_eq, D.conductor_eq, D.hc_eq, Nat.sub_self]

/-- Every `k`-fold generator sum (`k ≤ h`) lies in level `floor(k g / m)`. -/
lemma symVal_inLevel {k : ℕ} (hk : k ≤ D.h) (s : Sym (Fin D.r) k) :
    D.NS.inLevel (k * D.g / D.m) (symVal D.g D.B D.r k s) := by
  unfold NumericalSemigroup.NS.inLevel
  rw [D.mult_eq, D.rho_eq, Nat.sub_zero, Nat.sub_zero]
  have hdiv := Nat.div_add_mod (k * D.g) D.m
  have hb := D.level_bound_nat hk
  have hb2 : k * D.g + k * D.d < D.m * (k * D.g / D.m) + D.m := by
    have hcomm : (k * D.g / D.m + 1) * D.m =
        D.m * (k * D.g / D.m) + D.m := by ring
    rw [hcomm] at hb
    exact hb
  have hoff := symOffset_le D.B D.r k D.d
    (by have := D.hB2; omega) D.hr2 D.hd_eq s
  have hsym : symVal D.g D.B D.r k s = k * D.g + symOffset D.B D.r k s := by
    unfold symVal
    rw [Nat.mul_comm D.g k]
  constructor
  · rw [hsym, Nat.mul_comm (k * D.g / D.m) D.m]
    omega
  · rw [hsym]
    have hcomm : (k * D.g / D.m + 1) * D.m =
        D.m * (k * D.g / D.m) + D.m := by ring
    rw [hcomm]
    omega

/-- Equal residues of same-length `symVal`s force equal multisets. -/
lemma symVal_mod_inj_same {k : ℕ} (hk : k ≤ D.h) {s s' : Sym (Fin D.r) k}
    (hmod : symVal D.g D.B D.r k s % D.m = symVal D.g D.B D.r k s' % D.m) :
    s = s' := by
  have h1 := D.symVal_mod_eq hk s
  have h2 := D.symVal_mod_eq hk s'
  rw [h1, h2] at hmod
  have hoffeq : symOffset D.B D.r k s = symOffset D.B D.r k s' := by omega
  exact symOffset_inj_of_pos D.B D.r k D.hB2
    (by have := D.hr2; omega) (by have := D.hhB; omega) hoffeq

/-- Residues of `symVal`s of different lengths are distinct. -/
lemma symVal_residue_ne {k k' : ℕ} (hk : k ≤ D.h) (hk' : k' ≤ D.h) (hne : k ≠ k')
    (s : Sym (Fin D.r) k) (s' : Sym (Fin D.r) k') :
    symVal D.g D.B D.r k s % D.m ≠ symVal D.g D.B D.r k' s' % D.m := by
  intro heq
  rw [D.symVal_mod_eq hk s, D.symVal_mod_eq hk' s'] at heq
  have hoff := symOffset_le D.B D.r k D.d
    (by have := D.hB2; omega) D.hr2 D.hd_eq s
  have hoff' := symOffset_le D.B D.r k' D.d
    (by have := D.hB2; omega) D.hr2 D.hd_eq s'
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hdis := D.res_disjoint_nat hk hk' hlt
    rcases hdis with hdis | hdis <;> omega
  · have hdis := D.res_disjoint_nat hk' hk hgt
    rcases hdis with hdis | hdis <;> omega

end BacherData
end BacherOrdinaryFail
