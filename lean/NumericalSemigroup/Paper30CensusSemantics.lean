import NumericalSemigroup.Paper30KunzBridge
import NumericalSemigroup.Paper30CensusWalls

/-!
# Paper 30: semantic census and `q = 2` scan corollaries

This module connects the packed-Kunz tally of `Paper30CensusWalls` to the
semantic invariants of `NS` using the Kunz bridge `Paper30KunzBridge`, and
records that every passing restricted `q = 2` row is counted (`e > 0`).
-/

namespace NumericalSemigroup.Paper30Walls

open NumericalSemigroup
open NumericalSemigroup.Paper30.CensusData

/-! ## Restricted `q = 2` rows are always counted -/

theorem q2Counted_of_pass (m mask : Nat) (h : q2Pass m mask = true) :
    q2Counted m mask = true := by
  unfold q2Pass at h
  have hp : 2 * q2E m mask * q2Ell m mask ≥ q2N m mask * q2Dq m mask :=
    of_decide_eq_true h
  unfold q2Counted
  apply decide_eq_true
  by_contra hnot
  have he0 : q2E m mask = 0 := by omega
  have hN : 1 ≤ q2N m mask := by unfold q2N; omega
  have hD : 1 ≤ q2Dq m mask := by unfold q2Dq; omega
  have hpos : 0 < q2N m mask * q2Dq m mask := Nat.mul_pos (by omega) (by omega)
  rw [he0] at hp
  simp at hp
  omega

theorem q2_all_counted_of_pass (m : Nat) (h : q2PassAll m = true) :
    (q2Masks m).all (fun mask => q2Counted m mask) = true := by
  rw [q2PassAll] at h
  rw [List.all_eq_true] at h ⊢
  intro mask hm
  exact q2Counted_of_pass m mask (h mask hm)

theorem q2_all_counted_le12 :
    (q2Masks 3).all (fun mask => q2Counted 3 mask) = true ∧
    (q2Masks 4).all (fun mask => q2Counted 4 mask) = true ∧
    (q2Masks 5).all (fun mask => q2Counted 5 mask) = true ∧
    (q2Masks 6).all (fun mask => q2Counted 6 mask) = true ∧
    (q2Masks 7).all (fun mask => q2Counted 7 mask) = true ∧
    (q2Masks 8).all (fun mask => q2Counted 8 mask) = true ∧
    (q2Masks 9).all (fun mask => q2Counted 9 mask) = true ∧
    (q2Masks 10).all (fun mask => q2Counted 10 mask) = true ∧
    (q2Masks 11).all (fun mask => q2Counted 11 mask) = true ∧
    (q2Masks 12).all (fun mask => q2Counted 12 mask) = true :=
  ⟨q2_all_counted_of_pass 3 q2_passAll_3,
   q2_all_counted_of_pass 4 q2_passAll_4,
   q2_all_counted_of_pass 5 q2_passAll_5,
   q2_all_counted_of_pass 6 q2_passAll_6,
   q2_all_counted_of_pass 7 q2_passAll_7,
   q2_all_counted_of_pass 8 q2_passAll_8,
   q2_all_counted_of_pass 9 q2_passAll_9,
   q2_all_counted_of_pass 10 q2_passAll_10,
   q2_all_counted_of_pass 11 q2_passAll_11,
   q2_all_counted_of_pass 12 q2_passAll_12⟩

theorem q2_prefix_counted_m13 :
    ((q2Masks 13).take 53).all (fun mask => q2Counted 13 mask) = true :=
  q2_m13_prefix_counted

/-! ## Semantic statistics of the census -/

/-- The semantic `Stats` record attached to a numerical semigroup. -/
noncomputable def statsOfNS (S : NS) : Stats :=
  { m := S.mult, c := S.conductor, q := S.q, rho := S.rho,
    e := S.embeddingDim, n := S.Pleft.card, ell := S.L.card,
    pq := S.p S.q, dq := S.dq }

/-- Every census row is a numerical semigroup of genus at most `13`, and its
computed statistics agree with the semigroup invariants. -/
theorem censusPair_stats_semantic {p : Nat × Nat} (hp : p ∈ censusPairs 13) :
    (nsOfPair p hp).genus ≤ 13 ∧
    statsFromKunz p.1 p.2 = statsOfNS (nsOfPair p hp) := by
  constructor
  · exact nsOfPair_genus_le hp
  · have h := statsFromKunz_pair_eq_ns hp
    simpa [statsOfNS] using h

/-- Every numerical semigroup of genus at most `13` occurs as a census row
with the same statistics. -/
theorem census_rows_complete (S : NS) (hg : S.genus ≤ 13) :
    (S.mult, kunzCode S) ∈ censusPairs 13 ∧
    statsFromKunz S.mult (kunzCode S) = statsOfNS S := by
  constructor
  · exact mem_censusPairs_of_NS S hg
  · have h := statsFromKunz_kunzCode S hg
    simpa [statsOfNS] using h

/-- Predicates counted by the census tally, stated on an arbitrary numerical
semigroup. -/
theorem census_predicates_iff (S : NS) :
    ((S.embeddingDim < (S.Pleft.card - 1) * S.dq) ↔
      ((statsOfNS S).e < ((statsOfNS S).n - 1) * (statsOfNS S).dq)) ∧
    ((2 * S.embeddingDim < S.dq) ↔
      (2 * (statsOfNS S).e < (statsOfNS S).dq)) ∧
    ((S.embeddingDim * S.L.card < S.Pleft.card * S.dq) ↔
      ((statsOfNS S).e * (statsOfNS S).ell <
        (statsOfNS S).n * (statsOfNS S).dq)) ∧
    ((S.embeddingDim * S.L.card < (S.Pleft.card - 1) * S.dq) ↔
      ((statsOfNS S).e * (statsOfNS S).ell <
        ((statsOfNS S).n - 1) * (statsOfNS S).dq)) := by
  simp [statsOfNS]

end NumericalSemigroup.Paper30Walls
