import NumericalSemigroup.Paper15Capacity
import NumericalSemigroup.Paper15TruncChain
/-!
# Paper 15, Direction A: public core/truncation/conditions declarations
-/

open scoped BigOperators
open Finset

namespace NumericalSemigroup
namespace Paper15

noncomputable section

/-- Public name for `lem:truncchain`. -/
theorem lem_truncchain (S : NS) (Q : ℕ) (hQ2 : 2 ≤ Q) (hQ : Q < S.q) :
    let U := TruncChain.ns S Q hQ2 hQ
    U.mult = S.mult ∧ U.conductor = TruncChain.cut S Q ∧ U.q = Q ∧
      U.rho = S.rho ∧
      (∀ j, j < Q → U.Xlevel j = S.Xlevel j) ∧
      (∀ j, j < Q → U.Plevel j = S.Plevel j) ∧
      U.alpha Q = S.alpha Q - S.p Q ∧
      U.p Q = S.p Q + S.p S.q +
        ∑ i ∈ Finset.Icc (Q + 1) S.q, S.alpha i :=
  TruncChain.lem_truncchain S Q hQ2 hQ

/-- Public name for `lem:truncchainW`. -/
theorem lem_truncchainW (S : NS) (Q : ℕ) (hQ2 : 2 ≤ Q) (hQ : Q < S.q) :
    let U := TruncChain.ns S Q hQ2 hQ
    U.embeddingDim = S.mult - TruncChain.DQ S Q ∧
      U.L.card = TruncChain.LQ S Q ∧
      U.W = (S.mult : ℤ) * (TruncChain.B S Q : ℤ) -
        (TruncChain.DQ S Q : ℤ) * (TruncChain.LQ S Q : ℤ) +
          (S.rho : ℤ) :=
  TruncChain.lem_truncchainW S Q hQ2 hQ

/-- Public name for the nonnegativity half of `cor:truncchain`. -/
theorem cor_truncchain (S : NS) (Q : ℕ) (hQ2 : 2 ≤ Q) (hQ : Q < S.q)
    (hmin : IsGlobalMinimalCounterexample S) :
    0 ≤ (TruncChain.ns S Q hQ2 hQ).W :=
  TruncChain.cor_truncchain S Q hQ2 hQ hmin

/-- Public name for the last-step half of `cor:truncchain`. -/
theorem cor_truncchain_last (S : NS) (hq : 4 ≤ S.q) :
    (TruncChain.ns S (S.q - 1) (by omega) (by omega)).embeddingDim =
        S.embeddingDim + S.alpha S.q ∧
      (GeneralTruncation.truncNS S hq).W =
        ((S.embeddingDim : ℤ) + (S.alpha S.q : ℤ)) *
            (Paper9.delta S hq : ℤ) + (S.rho : ℤ) -
          ((S.q : ℤ) - 1) * (D0 S : ℤ) :=
  TruncChain.cor_truncchain_last S hq

/-- The packaged necessary conditions (N1)--(N5) at depth five or six. -/
theorem necessary_N1toN5At (hK : Paper31.RecKliem) (hE : Paper31.RecEliahou)
    (hSvoray : Paper31.RecSvoray) (h3 : Paper7.RecQ3W0Nonneg)
    (S : NS) (hmin : IsMinimalCounterexample S) (hq56 : S.q = 5 ∨ S.q = 6)
    (hq : 4 ≤ S.q) : N1toN5At S hq := by
  obtain ⟨hN1, hN2, hN3⟩ := prop_N1N3 hK hE hSvoray h3 S hmin hq56
  have hN4 := prop_N4 hK hE hSvoray h3 S hmin hq56 hq
  have hN5 := prop_N5 S (by omega)
  have hN3' := hN3 hq
  rcases hN4 with ⟨hL, hn, hD, hH, hm, he, ha1, hpmin, hpmax, hlower, hupper⟩
  have hl1 := max_le_iff.mp hlower
  have hl2 := max_le_iff.mp hl1.1
  have hl3 := max_le_iff.mp hl2.1
  have hu := le_min_iff.mp hupper
  have hq4 : S.q ≠ 4 := by rcases hq56 with h | h <;> omega
  exact ⟨hN1.1, hN1.2.1, hN1.2.2.1, hN1.2.2.2,
    hN2.1, hN2.2, hN3'.1, by simpa [hq4] using hN3'.2,
    hpmin, hpmax, hl3.1, hl3.2, hu.1, hu.2, hN5.1, hN5.2⟩

/-- Existential packaged form of the necessary conditions. -/
theorem necessary_N1toN5 (hK : Paper31.RecKliem) (hE : Paper31.RecEliahou)
    (hSvoray : Paper31.RecSvoray) (h3 : Paper7.RecQ3W0Nonneg)
    (S : NS) (hmin : IsMinimalCounterexample S) (hq56 : S.q = 5 ∨ S.q = 6) :
    N1toN5 S := by
  have hq : 4 ≤ S.q := by rcases hq56 with h | h <;> omega
  exact ⟨hq, necessary_N1toN5At hK hE hSvoray h3 S hmin hq56 hq⟩

end
end Paper15
end NumericalSemigroup
