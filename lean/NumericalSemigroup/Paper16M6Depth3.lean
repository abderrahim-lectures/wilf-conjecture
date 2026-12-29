import NumericalSemigroup.Paper15Frontier

open scoped BigOperators

namespace NumericalSemigroup
namespace Paper16
namespace Depth3

open Paper30Census Paper30Walls

noncomputable section

attribute [local instance] Classical.propDecidable

/-- Kunz coordinates as a total function, with value zero at residue zero. -/
def Kfun (k : List ℕ) (r : ℕ) : ℕ := if r = 0 then 0 else nthDef k (r - 1)

@[simp] lemma Kfun_zero (k : List ℕ) : Kfun k 0 = 0 := by simp [Kfun]
@[simp] lemma Kfun_succ (k : List ℕ) (i : ℕ) : Kfun k (i + 1) = nthDef k i := by
  simp [Kfun]

lemma Kfun_pos (k : List ℕ) {r : ℕ} (hr : 1 ≤ r) :
    Kfun k r = nthDef k (r - 1) := by
  rw [Kfun, if_neg (by omega)]

lemma Kfun_codeK (S : NS) {r : ℕ} (hr1 : 1 ≤ r) (hrm : r < S.mult) :
    Kfun (codeK S) r = S.kunzCoord ⟨r, hrm⟩ := by
  rw [Kfun_pos _ hr1, codeK_nth S (r - 1) (by omega)]
  congr 1
  apply Fin.ext
  simp only
  omega

/-- The exact simplified vector conditions in `thm:q3param`. -/
def Q3Conditions (m ρ : ℕ) (k : List ℕ) : Prop :=
  let N := m - 1 - ρ
  k.length = m - 1 ∧
  (∀ r, 1 ≤ r → r < m → 1 ≤ Kfun k r) ∧
  (∀ r, 1 ≤ r → r < m → Kfun k r ≤ 3) ∧
  Kfun k N = 3 ∧
  (∀ r, N < r → r < m → Kfun k r ≤ 2) ∧
  (∀ a b, 1 ≤ a → 1 ≤ b → a + b ≤ N →
    Kfun k (a + b) ≤ Kfun k a + Kfun k b)

/-- The simplified depth-three conditions imply all Kunz inequalities. -/
theorem Q3Conditions.isKunzList {m ρ : ℕ} {k : List ℕ}
    (hm : 3 ≤ m) (hρ : ρ ≤ m - 2) (h : Q3Conditions m ρ k) :
    IsKunzList m k := by
  let N := m - 1 - ρ
  rcases h with ⟨hlen, hpos, hupper, hxN, hsuffix, hprefix⟩
  have hNm : N < m := by dsimp [N]; omega
  have hN1 : 1 ≤ N := by dsimp [N]; omega
  refine ⟨by omega, hlen, ?_, ?_, ?_⟩
  · intro i hi
    have him : i + 1 < m := by rw [hlen] at hi; omega
    simpa using hpos (i + 1) (by omega) him
  · intro i j hi hj hij
    let a := i + 1
    let b := j + 1
    have ha1 : 1 ≤ a := by dsimp [a]; omega
    have hb1 : 1 ≤ b := by dsimp [b]; omega
    have hab : a + b < m := hij
    have htarget : Kfun k (a + b) ≤ Kfun k a + Kfun k b := by
      by_cases hN : a + b ≤ N
      · exact hprefix a b ha1 hb1 hN
      · have hs := hsuffix (a + b) (by omega) hab
        have ha := hpos a ha1 (by omega)
        have hb := hpos b hb1 (by omega)
        omega
    rw [show a + b = (i + j + 1) + 1 by dsimp [a, b]; omega, Kfun_succ] at htarget
    simpa [a, b] using htarget
  · intro i j hi hj hij
    let a := i + 1
    let b := j + 1
    have ha1 : 1 ≤ a := by dsimp [a]; omega
    have hb1 : 1 ≤ b := by dsimp [b]; omega
    have ha := hpos a ha1 (by omega)
    have hb := hpos b hb1 (by omega)
    have hsum : a + b - m < m := by omega
    have hu := hupper (a + b - m) (by omega) hsum
    have heq : Kfun k (a + b - m) = nthDef k (i + j + 1 - m) := by
      rw [Kfun_pos _ (by omega)]
      congr 1
      dsimp [a, b]
      omega
    rw [heq] at hu
    have ha' : 1 ≤ nthDef k i := by simpa [a] using ha
    have hb' : 1 ≤ nthDef k j := by simpa [b] using hb
    omega

/-- Replacing only the suffix by arbitrary entries in `{1,2}` preserves every
condition in `thm:q3param`. -/
theorem cor_q3suffix {m ρ : ℕ} {k k' : List ℕ}
    (hm : 3 ≤ m) (hρ : ρ ≤ m - 2)
    (h : Q3Conditions m ρ k)
    (hlen : k'.length = m - 1)
    (hprefix : ∀ r, 1 ≤ r → r ≤ m - 1 - ρ → Kfun k' r = Kfun k r)
    (hsuffix : ∀ r, m - 1 - ρ < r → r < m →
      1 ≤ Kfun k' r ∧ Kfun k' r ≤ 2) :
    Q3Conditions m ρ k' := by
  let N := m - 1 - ρ
  rcases h with ⟨-, hpos, hupper, hxN, hsuf, hpre⟩
  have hN1 : 1 ≤ N := by dsimp [N]; omega
  have hNm : N < m := by dsimp [N]; omega
  refine ⟨hlen, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr1 hrm
    by_cases hrN : r ≤ N
    · rw [hprefix r hr1 hrN]
      exact hpos r hr1 hrm
    · exact (hsuffix r (by omega) hrm).1
  · intro r hr1 hrm
    by_cases hrN : r ≤ N
    · rw [hprefix r hr1 hrN]
      exact hupper r hr1 hrm
    · have h2 := (hsuffix r (by omega) hrm).2
      omega
  · rw [hprefix N hN1 le_rfl]
    exact hxN
  · intro r hrN hrm
    exact (hsuffix r hrN hrm).2
  · intro a b ha1 hb1 hab
    have haN : a ≤ N := by omega
    have hbN : b ≤ N := by omega
    have hab1 : 1 ≤ a + b := by omega
    rw [hprefix (a + b) hab1 hab, hprefix a ha1 haN, hprefix b hb1 hbN]
    exact hpre a b ha1 hb1 hab


lemma Xget_eq_add_mul_Kfun (m : ℕ) (k : List ℕ) {r : ℕ} (hr : 1 ≤ r) :
    Xget m k r = r + m * Kfun k r := by
  rw [Xget, if_neg (by omega), Kfun_pos _ hr]
  ring

lemma Xget_le_N_of_Q3Conditions {m ρ : ℕ} {k : List ℕ}
    (hm : 3 ≤ m) (hρ : ρ ≤ m - 2) (h : Q3Conditions m ρ k) :
    let N := m - 1 - ρ
    Xget m k N = N + 3 * m ∧
      ∀ r, 1 ≤ r → r < m → Xget m k r ≤ Xget m k N := by
  let N := m - 1 - ρ
  rcases h with ⟨hlen, hpos, hupper, hxN, hsuffix, hprefix⟩
  have hN1 : 1 ≤ N := by dsimp [N]; omega
  have hNm : N < m := by dsimp [N]; omega
  have hXN : Xget m k N = N + 3 * m := by
    rw [Xget_eq_add_mul_Kfun _ _ hN1, hxN]
    ring
  refine ⟨hXN, ?_⟩
  intro r hr1 hrm
  change Xget m k r ≤ Xget m k N
  by_cases hrN : r = N
  · subst r
    exact le_rfl
  · rw [hXN, Xget_eq_add_mul_Kfun _ _ hr1]
    by_cases hrless : r < N
    · have hu := hupper r hr1 hrm
      have hmul := Nat.mul_le_mul_left m hu
      omega
    · have hrgt : N < r := by omega
      have hs := hsuffix r hrgt hrm
      have hmul := Nat.mul_le_mul_left m hs
      omega

lemma maxL_codeXTail_eq_N_of_Q3Conditions {m ρ : ℕ} {k : List ℕ}
    (hm : 3 ≤ m) (hρ : ρ ≤ m - 2) (h : Q3Conditions m ρ k) :
    let N := m - 1 - ρ
    maxL (codeXTail m 0 k) = Xget m k N := by
  let N := m - 1 - ρ
  have hN1 : 1 ≤ N := by dsimp [N]; omega
  have hNm : N < m := by dsimp [N]; omega
  obtain ⟨hXN, hle⟩ := Xget_le_N_of_Q3Conditions hm hρ h
  have hlen : k.length = m - 1 := h.1
  have hne : codeXTail m 0 k ≠ [] := by
    intro heq
    have hl := congrArg List.length heq
    rw [length_codeXTail, hlen] at hl
    simp at hl
    omega
  apply le_antisymm
  · rcases maxL_mem (codeXTail m 0 k) hne with ⟨i, hi, hval⟩
    rw [length_codeXTail, hlen] at hi
    rw [← hval, nthDef_codeXTail m 0 k (by rw [hlen]; exact hi)]
    have h := hle (i + 1) (by omega) (by omega)
    rw [Xget_eq_add_mul_Kfun _ _ (show 1 ≤ i + 1 by omega)] at h
    simpa [Nat.add_comm] using h
  · have hiTail : N - 1 < (codeXTail m 0 k).length := by
      rw [length_codeXTail, hlen]
      omega
    have hiK : N - 1 < k.length := by rw [hlen]; omega
    have hlemax := nthDef_le_maxL (codeXTail m 0 k) hiTail
    have heq : nthDef (codeXTail m 0 k) (N - 1) = Xget m k N := by
      rw [nthDef_codeXTail m 0 k hiK]
      rw [Xget_eq_add_mul_Kfun _ _ hN1]
      have hNeq : 0 + (N - 1) + 1 = N := by omega
      rw [hNeq, Kfun_pos _ hN1]
      ring
    rw [heq] at hlemax
    exact hlemax

/-- The realization half of `thm:q3param`: every vector satisfying the
simplified conditions defines a depth-three semigroup with the requested
`ρ`, and its Kunz code is the original vector. -/
theorem nsOfCode_invariants_of_Q3Conditions {m ρ : ℕ} {k : List ℕ}
    (hm : 3 ≤ m) (hρ : ρ ≤ m - 2) (h : Q3Conditions m ρ k) :
    let hk := Q3Conditions.isKunzList hm hρ h
    let T := nsOfCode m k hk
    T.mult = m ∧ T.q = 3 ∧ T.rho = ρ ∧ codeK T = k := by
  let hk := Q3Conditions.isKunzList hm hρ h
  let T := nsOfCode m k hk
  let N := m - 1 - ρ
  have hN1 : 1 ≤ N := by dsimp [N]; omega
  have hNm : N < m := by dsimp [N]; omega
  have hmax : maxL (codeXTail m 0 k) = Xget m k N :=
    maxL_codeXTail_eq_N_of_Q3Conditions hm hρ h
  have hXN : Xget m k N = N + 3 * m :=
    (Xget_le_N_of_Q3Conditions hm hρ h).1
  have hc : T.conductor = 3 * m - ρ := by
    rw [← rowOf_c_eq_nsOfCode m k hk]
    change maxL (codeXTail m 0 k) - m + 1 = 3 * m - ρ
    rw [hmax, hXN]
    dsimp [N]
    omega
  have hq : T.q = 3 := by
    unfold NS.q
    rw [hc, nsOfCode_mult]
    apply Nat.div_eq_of_lt_le <;> omega
  have hrho : T.rho = ρ := by
    unfold NS.rho
    rw [hq, hc, nsOfCode_mult]
    omega
  exact ⟨nsOfCode_mult m k hk, hq, hrho, nsOfCode_codeK m k hk⟩


/-- The semigroup-to-vector half of `thm:q3param`. -/
theorem Q3Conditions_codeK_of_depth_three (S : NS) {m ρ : ℕ}
    (hm : 3 ≤ m) (hρ : ρ ≤ m - 2)
    (hmul : S.mult = m) (hq : S.q = 3) (hrho : S.rho = ρ) :
    Q3Conditions m ρ (codeK S) := by
  let N := m - 1 - ρ
  have hN1 : 1 ≤ N := by dsimp [N]; omega
  have hNm : N < m := by dsimp [N]; omega
  have hc : S.frob + 1 + ρ = 3 * m := by
    have h := S.conductor_add_rho
    rw [hq, hmul, hrho] at h
    exact h
  have hF : S.frob + S.mult = N + 3 * m := by
    rw [hmul]
    dsimp [N]
    omega
  have wrep : ∀ r : ℕ, ∀ hr1 : 1 ≤ r, ∀ hrm : r < S.mult,
      S.aperyRep ⟨r, hrm⟩ = r + m * Kfun (codeK S) r := by
    intro r hr1 hrm
    calc
      S.aperyRep ⟨r, hrm⟩ = r + S.mult * S.kunzCoord ⟨r, hrm⟩ :=
        S.aperyRep_eq_residue_add_mul_kunz ⟨r, hrm⟩
      _ = r + m * S.kunzCoord ⟨r, hrm⟩ :=
        congrArg (fun n => r + n * S.kunzCoord ⟨r, hrm⟩) hmul
      _ = r + m * Kfun (codeK S) r := by rw [Kfun_codeK S hr1 hrm]
  have wle : ∀ r : ℕ, ∀ hr1 : 1 ≤ r, ∀ hrm : r < S.mult,
      S.aperyRep ⟨r, hrm⟩ ≤ N + 3 * m := by
    intro r hr1 hrm
    have h := S.apery_le_frob_add_mult
      ((S.mem_apery).2 (S.aperyRep_apery ⟨r, hrm⟩))
    exact h.trans_eq hF
  have hpos : ∀ r, 1 ≤ r → r < m → 1 ≤ Kfun (codeK S) r := by
    intro r hr1 hrm
    have hrm' : r < S.mult := by rwa [hmul]
    rw [Kfun_codeK S hr1 hrm']
    exact S.kunzCoord_pos_of_pos_residue ⟨r, hrm'⟩ hr1
  have hupper : ∀ r, 1 ≤ r → r < m → Kfun (codeK S) r ≤ 3 := by
    intro r hr1 hrm
    have hrm' : r < S.mult := by rwa [hmul]
    by_contra hnot
    have hx : 4 ≤ Kfun (codeK S) r := by omega
    have hmulx := Nat.mul_le_mul_left m hx
    have hle := wle r hr1 hrm'
    rw [wrep r hr1 hrm'] at hle
    dsimp [N] at hle
    omega
  have hsuffix : ∀ r, N < r → r < m → Kfun (codeK S) r ≤ 2 := by
    intro r hrN hrm
    have hrm' : r < S.mult := by rwa [hmul]
    have hr1 : 1 ≤ r := by omega
    by_contra hnot
    have hx : 3 ≤ Kfun (codeK S) r := by omega
    have hmulx := Nat.mul_le_mul_left m hx
    have hle := wle r hr1 hrm'
    rw [wrep r hr1 hrm'] at hle
    omega
  have hxN : Kfun (codeK S) N = 3 := by
    obtain ⟨r, hr⟩ := (S.mem_apery_iff_exists_aperyRep).1 S.frob_add_mult_apery
    have hrm : r.1 < m := by rw [← hmul]; exact r.2
    have hrval : S.aperyRep r = N + 3 * m := by rw [← hr, hF]
    have hr1 : 1 ≤ r.1 := by
      by_contra hzero
      have hr0 : r.1 = 0 := by omega
      have hrz : r = ⟨0, S.mult_pos⟩ := Fin.ext hr0
      rw [hrz, S.aperyRep_zero] at hrval
      omega
    have hrN : r.1 = N := by
      by_cases hrlt : r.1 < N
      · have hu := hupper r.1 hr1 hrm
        have hmulx := Nat.mul_le_mul_left m hu
        rw [show r = (⟨r.1, by exact r.2⟩ : Fin S.mult) from rfl,
          wrep r.1 hr1 (by exact r.2)] at hrval
        omega
      · by_cases hrgt : N < r.1
        · have hu := hsuffix r.1 hrgt hrm
          have hmulx := Nat.mul_le_mul_left m hu
          rw [show r = (⟨r.1, by exact r.2⟩ : Fin S.mult) from rfl,
            wrep r.1 hr1 (by exact r.2)] at hrval
          omega
        · omega
    have hrfin : r = (⟨N, by rwa [hmul]⟩ : Fin S.mult) := Fin.ext hrN
    rw [hrfin, wrep N hN1 (by rwa [hmul])] at hrval
    have hmulx : m * Kfun (codeK S) N = m * 3 := by omega
    exact Nat.eq_of_mul_eq_mul_left (by omega) hmulx
  refine ⟨?_, hpos, hupper, hxN, hsuffix, ?_⟩
  · rw [codeK_length, hmul]
  · intro a b ha1 hb1 hab
    have haM : a < S.mult := by rw [hmul]; omega
    have hbM : b < S.mult := by rw [hmul]; omega
    have habM : a + b < S.mult := by rw [hmul]; omega
    have h := S.kunz_ineq_add_lt haM hbM habM
    rw [← Kfun_codeK S ha1 haM, ← Kfun_codeK S hb1 hbM,
      ← Kfun_codeK S (by omega) habM] at h
    exact h

/-- **Theorem `thm:q3param`, equivalence form.**  The map from a depth-three
semigroup to its Kunz vector is a bijection onto `Q3Conditions`: the forward
conditions are proved above, reconstruction is `nsOfCode_codeK_eq`, and the
other round trip is `nsOfCode_codeK`. -/
theorem thm_q3param {m ρ : ℕ} (hm : 3 ≤ m) (hρ : ρ ≤ m - 2) :
    (∀ S : NS, S.mult = m → S.q = 3 → S.rho = ρ →
      Q3Conditions m ρ (codeK S)) ∧
    (∀ k : List ℕ, ∀ hk : Q3Conditions m ρ k,
      let hk' := Q3Conditions.isKunzList hm hρ hk
      let T := nsOfCode m k hk'
      T.mult = m ∧ T.q = 3 ∧ T.rho = ρ ∧ codeK T = k) := by
  exact ⟨fun S hmul hq hrho => Q3Conditions_codeK_of_depth_three S hm hρ hmul hq hrho,
    fun k hk => nsOfCode_invariants_of_Q3Conditions hm hρ hk⟩


lemma levelF_Xget_of_le_N (S : NS) {m ρ r : ℕ}
    (hm : 3 ≤ m) (hρ : ρ ≤ m - 2)
    (hmul : S.mult = m) (hrho : S.rho = ρ)
    (hr1 : 1 ≤ r) (hrm : r < m) (hrN : r ≤ m - 1 - ρ) :
    S.levelF (Xget S.mult (codeK S) r) = Kfun (codeK S) r := by
  have hval : Xget S.mult (codeK S) r = r + m * Kfun (codeK S) r := by
    rw [Xget_eq_add_mul_Kfun _ _ hr1]
    exact congrArg (fun n => r + n * Kfun (codeK S) r) hmul
  rw [NS.levelF, hval, hrho, hmul]
  have hd : r + m * Kfun (codeK S) r + ρ =
      (r + ρ) + m * Kfun (codeK S) r := by ring
  rw [hd, Nat.add_mul_div_left _ _ (by omega : 0 < m)]
  have hlt : r + ρ < m := by omega
  rw [Nat.div_eq_of_lt hlt, zero_add]

lemma levelF_Xget_of_N_lt (S : NS) {m ρ r : ℕ}
    (hm : 3 ≤ m) (hρ : ρ ≤ m - 2)
    (hmul : S.mult = m) (hrho : S.rho = ρ)
    (hr1 : 1 ≤ r) (hrm : r < m) (hrN : m - 1 - ρ < r) :
    S.levelF (Xget S.mult (codeK S) r) = Kfun (codeK S) r + 1 := by
  have hval : Xget S.mult (codeK S) r = r + m * Kfun (codeK S) r := by
    rw [Xget_eq_add_mul_Kfun _ _ hr1]
    exact congrArg (fun n => r + n * Kfun (codeK S) r) hmul
  rw [NS.levelF, hval, hrho, hmul]
  have hd : r + m * Kfun (codeK S) r + ρ =
      (r + ρ) + m * Kfun (codeK S) r := by ring
  rw [hd, Nat.add_mul_div_left _ _ (by omega : 0 < m)]
  have hdiv : (r + ρ) / m = 1 := by
    apply Nat.div_eq_of_lt_le <;> omega
  rw [hdiv]
  ring

/-- The level-one Apéry elements are the images of the one-coordinate
indices in `[1,N-1]`. -/
lemma Xlevel_one_eq_image (S : NS) {m ρ : ℕ}
    (hm : 3 ≤ m) (hρ : ρ ≤ m - 2)
    (hmul : S.mult = m) (hq : S.q = 3) (hrho : S.rho = ρ) :
    let N := m - 1 - ρ
    let I := Finset.Icc 1 (N - 1)
    let U := I.filter (fun r => Kfun (codeK S) r = 1)
    S.Xlevel 1 = U.image (Xget S.mult (codeK S)) := by
  let N := m - 1 - ρ
  let I := Finset.Icc 1 (N - 1)
  let U := I.filter (fun r => Kfun (codeK S) r = 1)
  have hN1 : 1 ≤ N := by dsimp [N]; omega
  have hNm : N < m := by dsimp [N]; omega
  have hcond := Q3Conditions_codeK_of_depth_three S hm hρ hmul hq hrho
  rcases hcond with ⟨hlen, hpos, hupper, hxN, hsuffix, hprefix⟩
  have hAp : ∀ r, 1 ≤ r → r < m → Xget S.mult (codeK S) r ∈ S.apery := by
    intro r hr1 hrm
    have hrmS : r < S.mult := by rwa [hmul]
    rw [Xget_eq_aperyRep S r hrmS]
    exact (S.mem_apery).2 (S.aperyRep_apery _)
  ext x
  constructor
  · intro hx
    have hx' := (S.mem_Xlevel).1 hx
    obtain ⟨r, hr⟩ := (S.mem_apery_iff_exists_aperyRep).1 hx'.1
    have hrm : r.1 < m := by rw [← hmul]; exact r.2
    have hxval : x = Xget S.mult (codeK S) r.1 := by
      rw [Xget_eq_aperyRep S r.1 r.2]
      exact hr
    have hlev : S.levelF (Xget S.mult (codeK S) r.1) = 1 := by
      rw [← hxval]
      exact S.levelF_eq_of_inLevel hx'.2
    have hr1 : 1 ≤ r.1 := by
      by_contra hnot
      have hr0 : r.1 = 0 := by omega
      rw [hr0] at hlev
      simp only [Xget, ↓reduceIte] at hlev
      rw [S.levelF_zero_eq_zero] at hlev
      omega
    have hrsmall : r.1 ≤ N - 1 := by
      by_cases hrEq : r.1 = N
      · have hf := levelF_Xget_of_le_N S hm hρ hmul hrho hr1 hrm (le_of_eq hrEq)
        rw [hrEq, hxN] at hf
        rw [hrEq] at hlev
        rw [hf] at hlev
        norm_num at hlev
      · by_cases hrGt : N < r.1
        · have hf := levelF_Xget_of_N_lt S hm hρ hmul hrho hr1 hrm hrGt
          have hp := hpos r.1 hr1 hrm
          omega
        · dsimp [N] at hrEq hrGt hN1 hNm ⊢
          omega
    have hrpre : r.1 ≤ N := by omega
    have hx1 : Kfun (codeK S) r.1 = 1 := by
      rw [← levelF_Xget_of_le_N S hm hρ hmul hrho hr1 hrm hrpre]
      exact hlev
    apply Finset.mem_image.mpr
    refine ⟨r.1, ?_, hxval.symm⟩
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_Icc.mpr ⟨hr1, hrsmall⟩, hx1⟩
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨r, hrU, rfl⟩
    have hrU' := Finset.mem_filter.mp hrU
    have hrI := Finset.mem_Icc.mp hrU'.1
    have hr1 : 1 ≤ r := hrI.1
    have hNval : N = m - 1 - ρ := rfl
    have hrm : r < m := by omega
    have hrpre : r ≤ N := by omega
    apply (S.mem_Xlevel).2
    refine ⟨hAp r hr1 hrm, ?_⟩
    apply (S.inLevel_iff_levelF_eq 1 _).2
    rw [levelF_Xget_of_le_N S hm hρ hmul hrho hr1 hrm hrpre]
    exact hrU'.2

lemma card_Xlevel_one (S : NS) {m ρ : ℕ}
    (hm : 3 ≤ m) (hρ : ρ ≤ m - 2)
    (hmul : S.mult = m) (hq : S.q = 3) (hrho : S.rho = ρ) :
    let N := m - 1 - ρ
    let I := Finset.Icc 1 (N - 1)
    let U := I.filter (fun r => Kfun (codeK S) r = 1)
    (S.Xlevel 1).card = U.card := by
  let N := m - 1 - ρ
  let I := Finset.Icc 1 (N - 1)
  let U := I.filter (fun r => Kfun (codeK S) r = 1)
  rw [Xlevel_one_eq_image S hm hρ hmul hq hrho]
  apply Finset.card_image_of_injOn
  intro a ha b hb hab
  have haI := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
  have hbI := Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1
  have hNval : N = m - 1 - ρ := rfl
  have haM : a < S.mult := by rw [hmul]; omega
  have hbM : b < S.mult := by rw [hmul]; omega
  have hmod := congrArg (fun n => n % S.mult) hab
  rw [Xget_mod S.mult (codeK S) S.mult_pos haM,
    Xget_mod S.mult (codeK S) S.mult_pos hbM] at hmod
  exact hmod

/-- Reflection gives `2 α₁ ≤ N-1`, with no assertion about top primitives. -/
lemma two_mul_card_Xlevel_one_le (S : NS) {m ρ : ℕ}
    (hm : 3 ≤ m) (hρ : ρ ≤ m - 2)
    (hmul : S.mult = m) (hq : S.q = 3) (hrho : S.rho = ρ) :
    2 * (S.Xlevel 1).card ≤ m - 2 - ρ := by
  let N := m - 1 - ρ
  let I := Finset.Icc 1 (N - 1)
  let U := I.filter (fun r => Kfun (codeK S) r = 1)
  have hN1 : 1 ≤ N := by dsimp [N]; omega
  have hcond := Q3Conditions_codeK_of_depth_three S hm hρ hmul hq hrho
  rcases hcond with ⟨hlen, hpos, hupper, hxN, hsuffix, hprefix⟩
  have hUsub : U ⊆ I := Finset.filter_subset _ _
  have hreflect : U.image (fun r => N - r) ⊆ I \ U := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨a, haU, rfl⟩
    have haU' := Finset.mem_filter.mp haU
    have haI := Finset.mem_Icc.mp haU'.1
    apply Finset.mem_sdiff.mpr
    constructor
    · apply Finset.mem_Icc.mpr
      omega
    · intro hmem
      have hb1 := (Finset.mem_filter.mp hmem).2
      have hsum : a + (N - a) = N := by omega
      have hp := hprefix a (N - a) (by omega) (by omega) (by omega)
      rw [hsum, hxN, haU'.2, hb1] at hp
      norm_num at hp
  have hinj : Set.InjOn (fun r => N - r) (↑U : Set ℕ) := by
    intro a ha b hb hab
    have haI := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
    have hbI := Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1
    dsimp at hab
    omega
  have hc : U.card ≤ (I \ U).card := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card hreflect
  have hdiff : (I \ U).card = I.card - U.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hUsub]
  have hIcard : I.card = N - 1 := by simp [I]
  rw [hdiff, hIcard] at hc
  have hbound : 2 * U.card ≤ N - 1 := by omega
  rw [card_Xlevel_one S hm hρ hmul hq hrho]
  have hNeq : N - 1 = m - 2 - ρ := by dsimp [N]; omega
  rw [← hNeq]
  exact hbound

lemma L_card_depth_three (S : NS) (hq : S.q = 3) :
    S.L.card = 3 + 2 * (S.Xlevel 1).card + (S.Xlevel 2).card := by
  rw [S.L_card_eq_weighted_alpha, hq]
  have h1 : S.alpha 1 = (S.Xlevel 1).card := S.alpha_eq_card_Xlevel (by omega)
  have h2 : S.alpha 2 = (S.Xlevel 2).card := S.alpha_eq_card_Xlevel (by omega)
  simp [Finset.sum_range_succ, h1, h2, S.alpha_zero]

/-- The proved inequality part of `cor:q3Lbound`.  The maximal Apéry element
shows `|X₃| ≥ 1`; no claim `β₃ ≥ 1` is used. -/
theorem q3_Lbounds (S : NS) {m ρ : ℕ}
    (hm : 3 ≤ m) (hρ : ρ ≤ m - 2)
    (hmul : S.mult = m) (hq : S.q = 3) (hrho : S.rho = ρ) :
    3 ≤ S.L.card ∧
    S.L.card ≤ m + 1 + (m - 2 - ρ) / 2 ∧
    m + 1 + (m - 2 - ρ) / 2 ≤ (3 * m) / 2 := by
  have htop : 1 ≤ (S.Xlevel 3).card := by
    apply Finset.card_pos.mpr
    refine ⟨S.frob + S.mult, (S.mem_Xlevel).2 ⟨S.frob_add_mult_apery, ?_⟩⟩
    rw [← hq]
    apply (S.inLevel_q_iff).2
    constructor
    · have hm1 : 1 ≤ S.mult := by omega
      unfold NS.conductor
      omega
    · unfold NS.conductor
      omega
  have hzero : (S.Xlevel 0).card = 1 := by
    have heq : S.Xlevel 0 = {0} := by
      ext x
      rw [S.mem_Xlevel_zero_iff, Finset.mem_singleton]
    rw [heq]
    simp
  have htot := S.apery_card_eq_sum_Xlevel
  rw [S.apery_card, hq] at htot
  simp only [Finset.sum_range_succ] at htot
  rw [hzero, hmul] at htot
  have hsum : 1 + (S.Xlevel 1).card + (S.Xlevel 2).card + (S.Xlevel 3).card = m := by
    simpa using htot.symm
  have htwo := two_mul_card_Xlevel_one_le S hm hρ hmul hq hrho
  have hL := L_card_depth_three S hq
  refine ⟨by omega, ?_, by omega⟩
  rw [hL]
  have ha2 : (S.Xlevel 2).card ≤ m - 2 - (S.Xlevel 1).card := by omega
  have ha1 : (S.Xlevel 1).card ≤ (m - 2 - ρ) / 2 := by omega
  omega

end
end Depth3
end Paper16
end NumericalSemigroup
