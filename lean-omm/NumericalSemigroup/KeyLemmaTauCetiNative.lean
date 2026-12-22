import NumericalSemigroup.KeyLemmaGeneral
import NumericalSemigroup.TauCetiTransport

/-!
# TauCeti-native band table: discharge of `RealEnvelope.IsBandTable`

Uses the TauCeti-native definitions of `../m4/TauCetiTransport.lean` (compiled
to a local snapshot `TauCetiTransport.olean` with `--root=../m4`) together
with `KeyLemmaGeneral.isBandTable_bandLam` to prove the normalized band
inequalities for `bandLamTC` and hence the unconditional concentrated Key
Lemma `n >= q` directly in the TauCeti-native vocabulary.
-/

open scoped BigOperators

namespace NumericalSemigroup
namespace KeyLemmaGeneral

open Section5 TauCetiTransport

/-- The normalized band inequalities for the TauCeti-native band table
`bandLamTC S` (concentrated `S`, `q ≥ 4`). -/
theorem isBandTable_bandLamTC (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hq : 4 ≤ TauCetiPath.q S) (hconc : TauCetiPath.IsConcentrated S) :
    RealEnvelope.IsBandTable (TauCetiPath.nLeft S) (TauCetiPath.q S)
      (TauCetiTransport.bandLamTC S) := by
  have hq2 : 2 ≤ TauCetiPath.q S := by omega
  have hproper : S ≠ ⊤ := TauCetiPath.ne_top_of_two_le_q S hq2
  let T := TauCetiPath.toNS S hS hproper
  have hqT : T.q = TauCetiPath.q S := TauCetiPath.q_toNS S hS hproper
  have hconcT : T.Pleft = firstLevelPrims T :=
    TauCetiPath.concentrated_toNS S hS hproper hconc
  have hband := isBandTable_bandLam T (by rw [hqT]; exact hq) hconcT
  rw [show T.Pleft.card = TauCetiPath.nLeft S from by
        dsimp only [T]; rw [TauCetiPath.Pleft_toNS]; rfl,
      show T.q = TauCetiPath.q S from hqT,
      show RealEnvelope.bandLam T = TauCetiTransport.bandLamTC S from by
        funext r w
        exact (TauCetiTransport.bandLamTC_eq S hS hproper r w).symm] at hband
  exact hband

/-- Unconditional concentrated Key Lemma `n ≥ q` in the TauCeti-native
vocabulary (via the transport theorem `concentrated_W0_sub_rho_ge_phi_tauCeti`
of `TauCetiTransport`, with its `IsBandTable` hypothesis discharged). -/
theorem concentrated_key_lemma_n_ge_q_tauCeti_native (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) (hq : 4 ≤ TauCetiPath.q S)
    (hnq : TauCetiPath.q S ≤ TauCetiPath.nLeft S)
    (hconc : TauCetiPath.IsConcentrated S) :
    NumericalSemigroup.FinalConditional.Phi (TauCetiPath.q S)
        (TauCetiPath.nLeft S) ≤
      TauCetiPath.W0 S - (TauCetiPath.rho S : ℤ) :=
  TauCetiTransport.concentrated_W0_sub_rho_ge_phi_tauCeti S hS hq hnq hconc
    (isBandTable_bandLamTC S hS hq hconc)

#print axioms isBandTable_bandLamTC
#print axioms concentrated_key_lemma_n_ge_q_tauCeti_native

end KeyLemmaGeneral
end NumericalSemigroup
