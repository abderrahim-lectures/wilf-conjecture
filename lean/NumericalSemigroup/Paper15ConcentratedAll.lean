import NumericalSemigroup.Paper15ConcentratedLemmas
import NumericalSemigroup.Paper15Golomb
import NumericalSemigroup.Paper15Translation
import NumericalSemigroup.Paper15AdditiveBounds
import NumericalSemigroup.Paper15K7Translation
import NumericalSemigroup.Paper15K4Witness
import NumericalSemigroup.Paper15K4NoNearMiss
import NumericalSemigroup.Paper15K4OffsetCounterexample
import NumericalSemigroup.Paper15ClassificationBridges
import NumericalSemigroup.Paper15WallBridges
/-!
# Paper 15 concentrated-K: consolidated axiom audit

This module only re-exports the completed components and prints their axiom
sets.  Partial results are named explicitly as such; no full classification
is asserted by this import list.
-/

#print axioms Paper15.Concentrated.lem_k9lp
#print axioms Paper15.Concentrated.lem_k9d3
#print axioms Paper15.Concentrated.lem_k9range
#print axioms Paper15.Concentrated.lem_k10bound1
#print axioms Paper15.Concentrated.lem_k10bound3
#print axioms Paper15.Concentrated.lem_golombspan
#print axioms Paper15.Concentrated.concentrated_W_expanded
#print axioms Paper15.Concentrated.generalized_D3_interval_bound

#print axioms Paper15.Concentrated.TranslationFamily
#print axioms Paper15.Concentrated.TranslationParams.alpha2_add_alpha3_add_indicator
#print axioms Paper15.Concentrated.TranslationParams.toNS_q_four
#print axioms Paper15.Concentrated.TranslationParams.toNS_rho

#print axioms Paper15.Concentrated.AddBoundsBaseCheck
#print axioms Paper15.Concentrated.AddBoundsSecondBaseCheck
#print axioms Paper15.Concentrated.AddBoundsFiniteCheck
#print axioms Paper15.Concentrated.UniversalAddBoundsFiniteCheck
#print axioms Paper15.Concentrated.prop_addbounds
#print axioms Paper15.Concentrated.prop_addbounds_int
#print axioms Paper15.Concentrated.thm_k7trans_four_excluded

#print axioms Paper15.Concentrated.K4Witness.thm_k4realized_witness
#print axioms Paper15.Concentrated.K4Witness.W0_eq_rho_sub_four
#print axioms Paper15.Concentrated.forced_aux_of_semigroup
#print axioms Paper15.Concentrated.four_le_rho_of_pair_distinct_and_window_of_max_close
#print axioms Paper15.Concentrated.W0_nonneg_of_pair_distinct_and_window_of_max_close
#print axioms Paper15.Concentrated.k4_offset_counterexample
#print axioms Paper15.Concentrated.k4_offset_counterexample_scaled

#print axioms Paper15.K9.lemma1
#print axioms Paper15.K9.lemma2
#print axioms Paper15.K9.lemma3_e1_bounds
#print axioms Paper15.K9.lemma3_range
#print axioms Paper15.K9.lemma3
#print axioms Paper15.K9.lemma3_full

#print axioms Paper15.Concentrated.thm_k5wilf
#print axioms Paper15.Concentrated.thm_k6complete
#print axioms Paper15.Concentrated.thm_k7wilf
#print axioms Paper15.Concentrated.thm_k8complete
#print axioms Paper15.Concentrated.thm_k9complete
#print axioms Paper15.Concentrated.thm_k10complete
#print axioms Paper15.Concentrated.thm_k11complete
#print axioms Paper15.Concentrated.thm_k9forced
#print axioms Paper15.Concentrated.thm_k10forced
#print axioms Paper15.Concentrated.thm_k11forced
#print axioms Paper15.Concentrated.thm_k9nonforced
#print axioms Paper15.Concentrated.cor_k7nearmiss
#print axioms Paper15.Concentrated.thm_k5signatures
#print axioms Paper15.Concentrated.thm_k7partial
#print axioms Paper15.Concentrated.thm_k7trans
#print axioms Paper15.Concentrated.thm_k8open
#print axioms Paper15.Concentrated.prop_k7p4wall
#print axioms Paper15.Concentrated.prop_k12audit
#print axioms Paper15.Concentrated.prop_k12walls
#print axioms Paper15.Concentrated.prop_k13walls
#print axioms Paper15.Concentrated.lem_k10bound2
#print axioms Paper15.Concentrated.lem_ambientslot
#print axioms Paper15.Concentrated.lem_translation
#print axioms Paper15.Concentrated.thm_k4realized
