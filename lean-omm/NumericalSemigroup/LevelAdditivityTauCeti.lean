import NumericalSemigroup.LevelAdditivityNS
import NumericalSemigroup.NSBridge

/-!
# Axioms-first TauCeti statements of level capacity

The exact beta strata are transported through the checked `NSBridge`. TauCeti
also admits `⊤`, so the reverse bridge has an explicit properness hypothesis;
any semigroup of depth at least two satisfies it by `ne_top_of_two_le_q`.
-/

open scoped BigOperators

namespace LevelAdditivityTauCeti

open NumericalSemigroup Section5 Depth5Bands
open NumericalSemigroup.TauCetiPath
open AddSubmonoid
open LevelAdditivityNS

/-- The general exact band table on a proper TauCeti numerical semigroup,
transported through the checked project/TauCeti base bridge. -/
noncomputable def betaTC (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) (j r : ℕ) : ℕ :=
  beta (toNS S hS hproper) j r

/-- Pairwise level capacity directly on the axioms-first TauCeti base. -/
theorem beta_pairwise_level_capacity_tauCeti
    (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) (hproper : S ≠ ⊤)
    (u v r s K : ℕ) (hK : K + 2 = u + v)
    (hu : 0 < betaTC S hS hproper u r) (hv : 0 < betaTC S hS hproper v s) :
    (∑ j ∈ Finset.range (K + 1), betaTC S hS hproper j (r + s)) +
        betaTC S hS hproper u r + betaTC S hS hproper v s ≤
      ((Xlevel S 1).card + (r + s) - 1).choose (r + s) + 1 := by
  have h := beta_pairwise_level_capacity (toNS S hS hproper) u v r s K hK hu hv
  simpa only [betaTC, Xlevel_toNS] using h

/-- Concentrated-profile form with the cap `B_(r+s)=C(n+r+s-2,r+s)`. -/
theorem beta_pairwise_level_capacity_concentrated_tauCeti
    (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) (hproper : S ≠ ⊤)
    (hconc : Pleft S = insert (mult S) (Xlevel S 1)) (hn : 2 ≤ (Pleft S).card)
    (u v r s K : ℕ) (hK : K + 2 = u + v)
    (hu : 0 < betaTC S hS hproper u r) (hv : 0 < betaTC S hS hproper v s) :
    (∑ j ∈ Finset.range (K + 1), betaTC S hS hproper j (r + s)) +
        betaTC S hS hproper u r + betaTC S hS hproper v s ≤
      ((Pleft S).card + (r + s) - 2).choose (r + s) + 1 := by
  have hconcNS := concentrated_toNS S hS hproper hconc
  have h := beta_pairwise_level_capacity_concentrated (toNS S hS hproper)
    hconcNS (by simpa only [Pleft_toNS] using hn) u v r s K hK hu hv
  simpa only [betaTC, Pleft_toNS] using h

/-- The artificial 3/6-fold band pattern is impossible on the axioms-first
TauCeti base. -/
theorem artificial_three_six_impossible_tauCeti
    (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) (hproper : S ≠ ⊤)
    (hconc : Pleft S = insert (mult S) (Xlevel S 1)) (hn : 2 ≤ (Pleft S).card)
    (hcard3 : betaTC S hS hproper 5 3 = ((Pleft S).card + 1).choose 3)
    (hcard6 : betaTC S hS hproper 8 6 = ((Pleft S).card + 4).choose 6)
    (hlow : (∑ j ∈ Finset.range 9, betaTC S hS hproper j 6) =
      betaTC S hS hproper 8 6) : False := by
  have hconcNS := concentrated_toNS S hS hproper hconc
  apply artificial_three_six_impossible_NS (toNS S hS hproper) hconcNS
    (by simpa only [Pleft_toNS] using hn)
  · simpa only [betaTC, Pleft_toNS] using hcard3
  · simpa only [betaTC, Pleft_toNS] using hcard6
  · simpa only [betaTC] using hlow

/-- Depth at least two supplies properness, so this is the form directly used
at the open depths `q>=8`. -/
theorem beta_pairwise_level_capacity_depth_two_tauCeti
    (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) (hq : 2 ≤ q S)
    (u v r s K : ℕ) (hK : K + 2 = u + v)
    (hu : 0 < betaTC S hS (ne_top_of_two_le_q S hq) u r)
    (hv : 0 < betaTC S hS (ne_top_of_two_le_q S hq) v s) :
    (∑ j ∈ Finset.range (K + 1), betaTC S hS (ne_top_of_two_le_q S hq) j (r + s)) +
        betaTC S hS (ne_top_of_two_le_q S hq) u r +
        betaTC S hS (ne_top_of_two_le_q S hq) v s ≤
      ((Xlevel S 1).card + (r + s) - 1).choose (r + s) + 1 := by
  exact beta_pairwise_level_capacity_tauCeti S hS (ne_top_of_two_le_q S hq)
    u v r s K hK hu hv

end LevelAdditivityTauCeti

#print axioms LevelAdditivityTauCeti.beta_pairwise_level_capacity_tauCeti
#print axioms LevelAdditivityTauCeti.beta_pairwise_level_capacity_concentrated_tauCeti
#print axioms LevelAdditivityTauCeti.artificial_three_six_impossible_tauCeti
#print axioms LevelAdditivityTauCeti.beta_pairwise_level_capacity_depth_two_tauCeti
