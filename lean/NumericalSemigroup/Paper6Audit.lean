import NumericalSemigroup.Paper6Depth8
import NumericalSemigroup.GeneralProfileBands
import NumericalSemigroup.Section5
import NumericalSemigroup.Depth5GenStrata

/-!
# Paper 6 (`wilf-corrected-concentrated-bound`, v3): statement audit

This module records exact Lean statements for all twelve own labelled results
of Paper 6 v3 in the namespace `NumericalSemigroup.Paper6Audit`, using the
existing `NS` API of `lean/NumericalSemigroup/`:

* `lem:concentrated`  -> `Statement_lem_concentrated`
* `lem:gap`           -> `Statement_lem_gap`
* `thm:corrected`     -> `Statement_thm_corrected`
* `prop:strongfail`   -> `Statement_prop_strongfail`
* `prop:ordinaryfail` -> `Statement_prop_ordinaryfail`
* `lem:q8lp`          -> `Q8LP` (from `Paper6Depth8.lean`)
* `thm:depth8`        -> `Statement_thm_depth8`
* `lem:ckpm`          -> `Statement_lem_ckpm`
* `lem:s1`            -> `Statement_lem_s1`
* `lem:rs`            -> `Statement_lem_rs`
* `lem:rsg`           -> `Statement_lem_rsg`
* `lem:sc`            -> `Statement_lem_sc`

A declaration `Statement_* : Prop` is only a definition of the target
statement (no proof is asserted here); the proofs owned by the corresponding
directions can be checked against these exact expressions.  The only proved
paper-facing theorem in this module family is `thm_depth8_of_q8lp` /
`thm_depth8` in `Paper6Depth8.lean` (conditional on the explicit `Q8LP`
interface, plus unconditional base cases `depth8_n1`, `depth8_n2`,
`depth8_large`).

No `sorry`, `admit`, `native_decide`, `unsafe`, `implemented_by`, `extern`,
new `axiom` or `constant` is used.
-/

open scoped BigOperators Pointwise

namespace NumericalSemigroup
namespace Paper6Audit

/-! ## Common Paper 6 definitions -/

/-- Concentration of the profile on the `NS` base: the paper's
`(p_1,...,p_{q-1}) = (n,0,...,0)` is equivalent to
`P ∩ L = {m} ∪ X_1 = Section5.firstLevelPrims S`. -/
def Concentrated (S : NS) : Prop :=
  S.Pleft = Section5.firstLevelPrims S

/-- The scaling corner value `γ_u`: `γ_1 = p_1 - 1`, `γ_u = p_u` for
`u ≥ 2`.  (The paper defines it for `1 ≤ u ≤ q-1`.) -/
noncomputable def gamma (S : NS) (u : ℕ) : ℕ :=
  if u = 1 then S.p 1 - 1 else S.p u

/-- The exact-`r` stratum `A_{u,r}` at level `u`, defined as the general
`gStratum` over `Pleft`.  For `r ≥ 2` its cardinality is `β_{u,r}`; for
`r = 1` it is `P_u \ {m}`, of cardinality `γ_u`. -/
noncomputable def Astratum (S : NS) (u r : ℕ) : Finset ℕ :=
  Depth5Gen.gStratum S S.Pleft u r

/-- Sumset of a finite family of finite subsets of `ℕ`, sized `k`:
`A_0 + (A_1 + (... + A_{k-1}))`, with the empty sum equal to `{0}`. -/
noncomputable def sumFinSets : (k : ℕ) → (Fin k → Finset ℕ) → Finset ℕ
  | 0, _ => {0}
  | k + 1, A => A 0 + sumFinSets k (fun i => A i.succ)

/-- `x` is a `t`-multiset sum of the set `B = (P ∩ L) \ {m}` (repetitions
allowed): there is a choice of `t` elements of `B` whose sum is `x`. -/
def MultisetSumOfB (S : NS) (t x : ℕ) : Prop :=
  ∃ f : Fin t → ℕ,
    (∀ i : Fin t, f i ∈ S.Pleft.erase S.mult) ∧
      (∑ i : Fin t, f i) = x

/-- `B_q(n) = min_{1≤k≤q} (q-k)(n² - C(n+k-1, k))`, as an integer.
The `if h : 1 ≤ q` branch is total; for the paper's range `q ≥ 4` it is the
nonempty minimum over `k ∈ [1,q]`. -/
noncomputable def Bq (q n : ℕ) : ℤ :=
  if h : 1 ≤ q then
    let s : Finset ℤ := (Finset.Icc 1 q).image (fun k : ℕ =>
      ((q - k : ℕ) : ℤ) *
        ((n : ℤ) ^ 2 - (Nat.choose (n + k - 1) k : ℤ)))
    s.min' (by
      refine ⟨((q - 1 : ℕ) : ℤ) *
          ((n : ℤ) ^ 2 - (Nat.choose (n + 1 - 1) 1 : ℤ)), ?_⟩
      exact Finset.mem_image.mpr
        ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, h⟩, rfl⟩)
  else 0

/-- `C_q(n) = n² - C(n+q-1, q-1)`, the paper's universal lower bound. -/
def Cq (q n : ℕ) : ℤ :=
  (n : ℤ) ^ 2 - (Nat.choose (n + q - 1) (q - 1) : ℤ)

/-- `K_q(n) = n(n-1)(q-1) + C(n+q-2, q-1) - n²`, the constant term in
Lemma `lem:gap`. -/
def Kq (q n : ℕ) : ℤ :=
  (n : ℤ) * ((n : ℤ) - 1) * ((q : ℤ) - 1) +
    (Nat.choose (n + q - 2) (q - 1) : ℤ) - (n : ℤ) ^ 2

/-! ## `lem:concentrated` -/

/-- **Lemma `lem:concentrated`** (concentrated band identity), exact paper
statement at depth `q ≥ 4`: for a concentrated `S` with
`n = |P ∩ L| = S.Pleft.card`, one has `d_q = n + ∑_{r=2}^q T_r`,
`|L| = q + (n-1)(q-1) + ∑_{r=2}^q ∑_{w=1}^{q-r} h_r^(w)`, and equation
`eq:F` for `W_0 - ρ`.  Here `T_r = GeneralProfileBands.gT S r`,
`h_r^(w) = GeneralProfileBands.gBand S w r`. -/
def Statement_lem_concentrated : Prop :=
  ∀ S : NS, 4 ≤ S.q → Concentrated S →
    (S.dq = S.Pleft.card +
        ∑ r ∈ Finset.Icc 2 S.q, GeneralProfileBands.gT S r) ∧
    (S.L.card = S.q + (S.Pleft.card - 1) * (S.q - 1) +
        ∑ r ∈ Finset.Icc 2 S.q,
          ∑ w ∈ Finset.Icc 1 (S.q - r), GeneralProfileBands.gBand S w r) ∧
    (S.W0 - (S.rho : ℤ) =
        (S.Pleft.card : ℤ) * ((S.Pleft.card : ℤ) - 1) * ((S.q : ℤ) - 1) +
          ∑ r ∈ Finset.Icc 2 S.q,
            (-(S.q : ℤ) * (GeneralProfileBands.gT S r : ℤ) +
              (S.Pleft.card : ℤ) *
                ∑ w ∈ Finset.Icc 1 (S.q - r),
                  (GeneralProfileBands.gBand S w r : ℤ)))

/-! ## `lem:gap` -/

/-- **Lemma `lem:gap`**, exact paper statement: for every numerical semigroup
`S` of depth `q ≥ 4`,
`G_q(S) = W_0(S) - Φ_q(n) = K_q(n) + ρ(S) - n L_p + ∑_{j=2}^q (n(q-j)-q) b_j`,
where `L_p = ∑_{j=1}^{q-1}(j-1)p_j` (`GeneralProfileBands.Lp`) and
`b_j = ∑_{r≥2}β_{j,r}` (`GeneralProfileBands.bLevel`). -/
def Statement_lem_gap : Prop :=
  ∀ S : NS, 4 ≤ S.q →
    S.W0 - FinalConditional.Phi S.q S.Pleft.card =
      Kq S.q S.Pleft.card + (S.rho : ℤ) -
        (S.Pleft.card : ℤ) * (GeneralProfileBands.Lp S : ℤ) +
        ∑ j ∈ Finset.Icc 2 S.q,
          (((S.Pleft.card : ℤ) * ((S.q : ℤ) - (j : ℤ)) - (S.q : ℤ)) *
            (GeneralProfileBands.bLevel S j : ℤ))

/-! ## `thm:corrected` -/

/-- **Theorem `thm:corrected`**, exact paper statement: for every concentrated
numerical semigroup `S` of depth `q ≥ 4` and `n = |P ∩ L|`,
`W_0(S) - ρ(S) ≥ B_q(n) ≥ C_q(n) = n² - C(n+q-1, q-1)`. -/
def Statement_thm_corrected : Prop :=
  ∀ S : NS, 4 ≤ S.q → Concentrated S →
    Bq S.q S.Pleft.card ≤ S.W0 - (S.rho : ℤ) ∧
      Cq S.q S.Pleft.card ≤ Bq S.q S.Pleft.card

/-! ## `prop:strongfail` and `prop:ordinaryfail` -/

/-- Failure of the strong form `W_0(S) - ρ(S) ≥ Φ_q(n)` at `(q,n)`
(literal existential form): there exists a numerical semigroup `S` of depth
`q` with `|P ∩ L| = n` and `W_0(S) - ρ(S) < Φ_q(n)`. -/
def StrongFailAt (q n : ℕ) : Prop :=
  ∃ S : NS, S.q = q ∧ S.Pleft.card = n ∧
    S.W0 - (S.rho : ℤ) < FinalConditional.Phi q n

/-- Concentrated version of `StrongFailAt`: the paper's examples are
concentrated, and the abstract states the failure for concentrated profiles. -/
def StrongFailConcentratedAt (q n : ℕ) : Prop :=
  ∃ S : NS, S.q = q ∧ S.Pleft.card = n ∧ Concentrated S ∧
    S.W0 - (S.rho : ℤ) < FinalConditional.Phi q n

/-- **Proposition `prop:strongfail`**, paper statement (with the paper's
concentrated witnesses): the strong form fails at `(q,n) = (12,5)`, `(14,4)`
and `(20,3)`. -/
def Statement_prop_strongfail : Prop :=
  StrongFailConcentratedAt 12 5 ∧ StrongFailConcentratedAt 14 4 ∧
    StrongFailConcentratedAt 20 3

/-- Failure of the unshifted form `W_0(S) ≥ Φ_q(n)` at `(q,n)` (literal
existential form, no profile or `ρ` restriction). -/
def OrdinaryFailAt (q n : ℕ) : Prop :=
  ∃ S : NS, S.q = q ∧ S.Pleft.card = n ∧
    S.W0 < FinalConditional.Phi q n

/-- Concentrated version of `OrdinaryFailAt`. -/
def OrdinaryFailConcentratedAt (q n : ℕ) : Prop :=
  ∃ S : NS, S.q = q ∧ S.Pleft.card = n ∧ Concentrated S ∧
    S.W0 < FinalConditional.Phi q n

/-- Bacher-witness version of `OrdinaryFailAt`: concentrated, with `ρ = 0`
(as for the two Bacher semigroups of Examples `ex:q1810` and `ex:q785`). -/
def OrdinaryFailBacherAt (q n : ℕ) : Prop :=
  ∃ S : NS, S.q = q ∧ S.Pleft.card = n ∧ Concentrated S ∧ S.rho = 0 ∧
    S.W0 < FinalConditional.Phi q n

/-- **Proposition `prop:ordinaryfail`**, paper statement (with the paper's
concentrated Bacher witnesses, which have `ρ = 0`): the unshifted form fails
at `(q,n) = (18,10)` and `(78,5)`. -/
def Statement_prop_ordinaryfail : Prop :=
  OrdinaryFailBacherAt 18 10 ∧ OrdinaryFailBacherAt 78 5

/-! ## `lem:q8lp` and `thm:depth8` -/

/-- **Lemma `lem:q8lp`** target statement: identical to `Q8LP` defined in
`Paper6Depth8.lean` (kept under the audit name for the label map). -/
def Statement_lem_q8lp : Prop := Q8LP

/-- **Theorem `thm:depth8`** target statement: for every numerical semigroup
`S` of depth eight and `n = |P ∩ L|`, one has `W_0(S) ≥ Φ_8(n)`. -/
def Statement_thm_depth8 : Prop :=
  ∀ S : NS, ∀ n : ℕ, S.q = 8 → S.Pleft.card = n →
    FinalConditional.Phi 8 n ≤ S.W0

/-! ## Section 6 additive constraints -/

/-- **Lemma `lem:ckpm`** (multi-source sumset capacity), exact paper
statement: for `k ≥ 2` and nonempty strata `A_{u_i,r_i}` (`1 ≤ i ≤ k`),
putting `U = ∑ u_i`, `t = ∑ r_i` and `Σ = A_{u_1,r_1} + ... + A_{u_k,r_k}`,
every element of `Σ` lies at a level in `[U-k+1, U+k-1]`; and if `t ≤ q`,
then `∑ |A_{u_i,r_i}| - (k-1) + ∑_{t≤j≤q, j≤U-k or j≥U+k} β_{j,t} ≤ B_t`.
The sum over `j` is encoded by the filter `j ≤ U - k ∨ U + k ≤ j` inside
`Icc t S.q`. -/
def Statement_lem_ckpm : Prop :=
  ∀ (S : NS) (k : ℕ), 2 ≤ k →
    ∀ (u r : Fin k → ℕ),
      (∀ i, 1 ≤ u i ∧ u i ≤ S.q) →
      (∀ i, 1 ≤ r i ∧ r i ≤ S.q) →
      (∀ i, (Astratum S (u i) (r i)).Nonempty) →
      let U : ℕ := ∑ i : Fin k, u i
      let t : ℕ := ∑ i : Fin k, r i
      (∀ x ∈ sumFinSets k (fun i => Astratum S (u i) (r i)),
          ∃ j : ℕ, U - k + 1 ≤ j ∧ j ≤ U + k - 1 ∧ S.inLevel j x ∧
            MultisetSumOfB S t x) ∧
      (t ≤ S.q →
        (∑ i : Fin k, (Astratum S (u i) (r i)).card) - (k - 1) +
            ∑ j ∈ (Finset.Icc t S.q).filter
              (fun j => j ≤ U - k ∨ U + k ≤ j),
              Depth5Gen.gbeta S S.Pleft j t ≤
          GeneralProfileBands.gB S.Pleft.card t)

/-- **Lemma `lem:s1`** (level-`1` shift capacity), exact paper statement:
for `γ_1 = p_1 - 1 > 0`, `1 ≤ h ≤ q - r`, nonempty `A_{u,r}` and `t = r+h`,
`|A_{u,r}| + h γ_1 - h + ∑_{j} β_{j,t} ≤ B_t`, where the sum runs over
`t ≤ j ≤ q` with `j ∉ [u+h, u+2h]`. -/
def Statement_lem_s1 : Prop :=
  ∀ S : NS, 4 ≤ S.q → 0 < S.p 1 - 1 →
    ∀ u r h : ℕ, 1 ≤ u → u ≤ S.q → 1 ≤ r → r ≤ S.q →
      1 ≤ h → h ≤ S.q - r →
      (Astratum S u r).Nonempty →
      let t : ℕ := r + h
      (Astratum S u r).card + h * (S.p 1 - 1) - h +
          ∑ j ∈ (Finset.Icc t S.q).filter
            (fun j => ¬ (u + h ≤ j ∧ j ≤ u + 2 * h)),
            Depth5Gen.gbeta S S.Pleft j t ≤
        GeneralProfileBands.gB S.Pleft.card t

/-- **Lemma `lem:rs`** (concentrated residue-sum packing), exact paper
statement cleared of denominators: for a concentrated `S` of depth `q ≥ 4`,
`B = (P ∩ L) \ {m}` of size `b`, `T = ∑_{x∈B}(x-m)`, and
`β_{j,r} = B_r` at level `j = r+k` with `r ≥ 2`,
`b(B_r-1) ≤ 2(bρ + rT - bkm) ≤ 2bm - b(B_r+1)` (which is the paper's
`b(B_r-1)/2 ≤ bρ+rT-bkm ≤ bm-b(B_r+1)/2`). -/
def Statement_lem_rs : Prop :=
  ∀ S : NS, 4 ≤ S.q → Concentrated S →
    ∀ r k : ℕ, 2 ≤ r → r ≤ S.q →
      let B : Finset ℕ := S.Pleft.erase S.mult
      let b : ℕ := B.card
      let T : ℕ := ∑ x ∈ B, (x - S.mult)
      Depth5Gen.gbeta S S.Pleft (r + k) r =
          GeneralProfileBands.gB S.Pleft.card r →
        (b : ℤ) * ((GeneralProfileBands.gB S.Pleft.card r : ℤ) - 1) ≤
            2 * ((b : ℤ) * (S.rho : ℤ) + (r : ℤ) * (T : ℤ) -
              (b : ℤ) * (k : ℤ) * (S.mult : ℤ)) ∧
          2 * ((b : ℤ) * (S.rho : ℤ) + (r : ℤ) * (T : ℤ) -
              (b : ℤ) * (k : ℤ) * (S.mult : ℤ)) ≤
            2 * (b : ℤ) * (S.mult : ℤ) -
              (b : ℤ) * ((GeneralProfileBands.gB S.Pleft.card r : ℤ) + 1)

/-- **Lemma `lem:rsg`** (general residue-sum packing), exact paper statement
cleared of denominators: with `B = (P ∩ L) \ {m}` of size `b` and any
`Smin ≤ ∑_{x∈B} x ≤ Smax`, if `β_{j,r} = B_r` at level `j` with `r ≥ 2`, then
`2r Smax + 2b(ρ - jm) ≥ b(B_r-1)` and
`2r Smin + 2b(ρ - jm) ≤ 2bm - b(B_r+1)`. -/
def Statement_lem_rsg : Prop :=
  ∀ S : NS, 4 ≤ S.q → 2 ≤ S.Pleft.card →
    ∀ r j : ℕ, 2 ≤ r →
      let B : Finset ℕ := S.Pleft.erase S.mult
      let b : ℕ := B.card
      Depth5Gen.gbeta S S.Pleft j r =
          GeneralProfileBands.gB S.Pleft.card r →
        ∀ Smin Smax : ℤ,
          Smin ≤ (∑ x ∈ B, (x : ℤ)) →
          (∑ x ∈ B, (x : ℤ)) ≤ Smax →
          2 * (r : ℤ) * Smax +
              2 * (b : ℤ) * ((S.rho : ℤ) - (j : ℤ) * (S.mult : ℤ)) ≥
            (b : ℤ) * ((GeneralProfileBands.gB S.Pleft.card r : ℤ) - 1) ∧
          2 * (r : ℤ) * Smin +
              2 * (b : ℤ) * ((S.rho : ℤ) - (j : ℤ) * (S.mult : ℤ)) ≤
            2 * (b : ℤ) * (S.mult : ℤ) -
              (b : ℤ) * ((GeneralProfileBands.gB S.Pleft.card r : ℤ) + 1)

/-- **Lemma `lem:sc`** (scaling), exact paper statement: (1) if `r ≥ 2`,
`r ≤ u ≤ q`, `k ≥ 1`, `h ≥ 0`, `s = kr+h ≤ q` and `ku+h-k+1 > q`, then
`β_{u,r} + T_s ≤ B_s`; (2) if `1 ≤ k ≤ q`, `1 ≤ u ≤ q-1`, `ku-k+1 > q` and
`γ_u > 0`, then `γ_u + T_k ≤ B_k`. -/
def Statement_lem_sc : Prop :=
  (∀ S : NS, 4 ≤ S.q →
    ∀ r u k h : ℕ, 2 ≤ r → r ≤ u → u ≤ S.q → 1 ≤ k → 0 ≤ h →
      let s : ℕ := k * r + h
      s ≤ S.q → S.q < k * u + h - k + 1 →
        Depth5Gen.gbeta S S.Pleft u r + GeneralProfileBands.gT S s ≤
          GeneralProfileBands.gB S.Pleft.card s) ∧
  (∀ S : NS, 4 ≤ S.q →
    ∀ k u : ℕ, 1 ≤ k → k ≤ S.q → 1 ≤ u → u ≤ S.q - 1 →
      0 < gamma S u → S.q < k * u - k + 1 →
        gamma S u + GeneralProfileBands.gT S k ≤
          GeneralProfileBands.gB S.Pleft.card k)

/-! ## The assembled depth-eight theorem (proved conditional on `Q8LP`) -/

/-- Re-export of the assembled paper statement from `Paper6Depth8.lean`:
conditional on the explicit `Q8LP` interface, `thm:depth8` holds. -/
theorem thm_depth8_conditional (hq8lp : Q8LP) :
    Statement_thm_depth8 :=
  -- `thm_depth8` in `Paper6Depth8.lean` has exactly this statement.
  thm_depth8 hq8lp

/-- `Statement_lem_q8lp` is definitionally the interface `Q8LP`. -/
theorem statement_lem_q8lp_iff : Statement_lem_q8lp ↔ Q8LP :=
  -- Both sides unfold to the same proposition.
  Iff.rfl

end Paper6Audit
end NumericalSemigroup

/-! ## Axiom audit for the statement definitions -/

#print axioms NumericalSemigroup.Paper6Audit.Concentrated
#print axioms NumericalSemigroup.Paper6Audit.gamma
#print axioms NumericalSemigroup.Paper6Audit.Astratum
#print axioms NumericalSemigroup.Paper6Audit.sumFinSets
#print axioms NumericalSemigroup.Paper6Audit.MultisetSumOfB
#print axioms NumericalSemigroup.Paper6Audit.Bq
#print axioms NumericalSemigroup.Paper6Audit.Cq
#print axioms NumericalSemigroup.Paper6Audit.Kq
#print axioms NumericalSemigroup.Paper6Audit.Statement_lem_concentrated
#print axioms NumericalSemigroup.Paper6Audit.Statement_lem_gap
#print axioms NumericalSemigroup.Paper6Audit.Statement_thm_corrected
#print axioms NumericalSemigroup.Paper6Audit.StrongFailAt
#print axioms NumericalSemigroup.Paper6Audit.OrdinaryFailAt
#print axioms NumericalSemigroup.Paper6Audit.Statement_prop_strongfail
#print axioms NumericalSemigroup.Paper6Audit.Statement_prop_ordinaryfail
#print axioms NumericalSemigroup.Paper6Audit.Statement_lem_q8lp
#print axioms NumericalSemigroup.Paper6Audit.Statement_thm_depth8
#print axioms NumericalSemigroup.Paper6Audit.Statement_lem_ckpm
#print axioms NumericalSemigroup.Paper6Audit.Statement_lem_s1
#print axioms NumericalSemigroup.Paper6Audit.Statement_lem_rs
#print axioms NumericalSemigroup.Paper6Audit.Statement_lem_rsg
#print axioms NumericalSemigroup.Paper6Audit.Statement_lem_sc
#print axioms NumericalSemigroup.Paper6Audit.thm_depth8_conditional
#print axioms NumericalSemigroup.Paper6Audit.statement_lem_q8lp_iff
