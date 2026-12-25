import NumericalSemigroup.Paper28TwoLevelCensusBase
import NumericalSemigroup.Paper28Chunk_m5_k0_c00
import NumericalSemigroup.Paper28Chunk_m6_k0_c00
import NumericalSemigroup.Paper28Chunk_m7_k0_c00
import NumericalSemigroup.Paper28Chunk_m8_k0_c00
import NumericalSemigroup.Paper28Chunk_m9_k0_c00
import NumericalSemigroup.Paper28Chunk_m10_k0_c00
import NumericalSemigroup.Paper28Chunk_m11_k0_c00
import NumericalSemigroup.Paper28Chunk_m12_k0_c00
import NumericalSemigroup.Paper28Chunk_m13_k0_c00
import NumericalSemigroup.Paper28Chunk_m14_k1_c00
import NumericalSemigroup.Paper28Chunk_m14_k1_c01
import NumericalSemigroup.Paper28Chunk_m15_k2_c00
import NumericalSemigroup.Paper28Chunk_m15_k2_c01
import NumericalSemigroup.Paper28Chunk_m15_k2_c02
import NumericalSemigroup.Paper28Chunk_m15_k2_c03
import NumericalSemigroup.Paper28Chunk_m16_k2_c00
import NumericalSemigroup.Paper28Chunk_m16_k2_c01
import NumericalSemigroup.Paper28Chunk_m16_k2_c02
import NumericalSemigroup.Paper28Chunk_m16_k2_c03
import NumericalSemigroup.Paper28Chunk_m17_k3_c00
import NumericalSemigroup.Paper28Chunk_m17_k3_c01
import NumericalSemigroup.Paper28Chunk_m17_k3_c02
import NumericalSemigroup.Paper28Chunk_m17_k3_c03
import NumericalSemigroup.Paper28Chunk_m17_k3_c04
import NumericalSemigroup.Paper28Chunk_m17_k3_c05
import NumericalSemigroup.Paper28Chunk_m17_k3_c06
import NumericalSemigroup.Paper28Chunk_m17_k3_c07
import NumericalSemigroup.Paper28Chunk_m18_k4_c00
import NumericalSemigroup.Paper28Chunk_m18_k4_c01
import NumericalSemigroup.Paper28Chunk_m18_k4_c02
import NumericalSemigroup.Paper28Chunk_m18_k4_c03
import NumericalSemigroup.Paper28Chunk_m18_k4_c04
import NumericalSemigroup.Paper28Chunk_m18_k4_c05
import NumericalSemigroup.Paper28Chunk_m18_k4_c06
import NumericalSemigroup.Paper28Chunk_m18_k4_c07
import NumericalSemigroup.Paper28Chunk_m18_k4_c08
import NumericalSemigroup.Paper28Chunk_m18_k4_c09
import NumericalSemigroup.Paper28Chunk_m18_k4_c10
import NumericalSemigroup.Paper28Chunk_m18_k4_c11
import NumericalSemigroup.Paper28Chunk_m18_k4_c12
import NumericalSemigroup.Paper28Chunk_m18_k4_c13
import NumericalSemigroup.Paper28Chunk_m18_k4_c14
import NumericalSemigroup.Paper28Chunk_m18_k4_c15
set_option maxRecDepth 100000

open WilfCrossDomainCensus

/-- Explicit unrolled chunk sums for `m = 5,...,18`; each term is
`pairAdd` of `chunkResult m k code` terms and a trailing `(0,0)`.
The outer `pairAdd` matches the product constructor without unfolding `chunkResult`. -/
def censusValue : Nat → Nat × Nat
  | 5 => pairAdd (chunkResult 5 0 0) ((0, 0))
  | 6 => pairAdd (chunkResult 6 0 0) ((0, 0))
  | 7 => pairAdd (chunkResult 7 0 0) ((0, 0))
  | 8 => pairAdd (chunkResult 8 0 0) ((0, 0))
  | 9 => pairAdd (chunkResult 9 0 0) ((0, 0))
  | 10 => pairAdd (chunkResult 10 0 0) ((0, 0))
  | 11 => pairAdd (chunkResult 11 0 0) ((0, 0))
  | 12 => pairAdd (chunkResult 12 0 0) ((0, 0))
  | 13 => pairAdd (chunkResult 13 0 0) ((0, 0))
  | 14 => pairAdd (chunkResult 14 1 0) (pairAdd (chunkResult 14 1 1) ((0, 0)))
  | 15 => pairAdd (chunkResult 15 2 0) (pairAdd (chunkResult 15 2 1) (pairAdd (chunkResult 15 2 2) (pairAdd (chunkResult 15 2 3) ((0, 0)))))
  | 16 => pairAdd (chunkResult 16 2 0) (pairAdd (chunkResult 16 2 1) (pairAdd (chunkResult 16 2 2) (pairAdd (chunkResult 16 2 3) ((0, 0)))))
  | 17 => pairAdd (chunkResult 17 3 0) (pairAdd (chunkResult 17 3 1) (pairAdd (chunkResult 17 3 2) (pairAdd (chunkResult 17 3 3) (pairAdd (chunkResult 17 3 4) (pairAdd (chunkResult 17 3 5) (pairAdd (chunkResult 17 3 6) (pairAdd (chunkResult 17 3 7) ((0, 0)))))))))
  | 18 => pairAdd (chunkResult 18 4 0) (pairAdd (chunkResult 18 4 1) (pairAdd (chunkResult 18 4 2) (pairAdd (chunkResult 18 4 3) (pairAdd (chunkResult 18 4 4) (pairAdd (chunkResult 18 4 5) (pairAdd (chunkResult 18 4 6) (pairAdd (chunkResult 18 4 7) (pairAdd (chunkResult 18 4 8) (pairAdd (chunkResult 18 4 9) (pairAdd (chunkResult 18 4 10) (pairAdd (chunkResult 18 4 11) (pairAdd (chunkResult 18 4 12) (pairAdd (chunkResult 18 4 13) (pairAdd (chunkResult 18 4 14) (pairAdd (chunkResult 18 4 15) ((0, 0)))))))))))))))))
  | _ => (0, 0)

theorem censusValue_m5 : censusValue 5 = (0, 0) := by
  change pairAdd (chunkResult 5 0 0) ((0, 0)) = (0, 0)
  rw [_root_.chunk_m5_k0_c00]
  decide

theorem censusValue_m6 : censusValue 6 = (0, 0) := by
  change pairAdd (chunkResult 6 0 0) ((0, 0)) = (0, 0)
  rw [_root_.chunk_m6_k0_c00]
  decide

theorem censusValue_m7 : censusValue 7 = (0, 0) := by
  change pairAdd (chunkResult 7 0 0) ((0, 0)) = (0, 0)
  rw [_root_.chunk_m7_k0_c00]
  decide

theorem censusValue_m8 : censusValue 8 = (0, 0) := by
  change pairAdd (chunkResult 8 0 0) ((0, 0)) = (0, 0)
  rw [_root_.chunk_m8_k0_c00]
  decide

theorem censusValue_m9 : censusValue 9 = (12, 12) := by
  change pairAdd (chunkResult 9 0 0) ((0, 0)) = (12, 12)
  rw [_root_.chunk_m9_k0_c00]
  decide

theorem censusValue_m10 : censusValue 10 = (0, 0) := by
  change pairAdd (chunkResult 10 0 0) ((0, 0)) = (0, 0)
  rw [_root_.chunk_m10_k0_c00]
  decide

theorem censusValue_m11 : censusValue 11 = (75, 45) := by
  change pairAdd (chunkResult 11 0 0) ((0, 0)) = (75, 45)
  rw [_root_.chunk_m11_k0_c00]
  decide

theorem censusValue_m12 : censusValue 12 = (5, 5) := by
  change pairAdd (chunkResult 12 0 0) ((0, 0)) = (5, 5)
  rw [_root_.chunk_m12_k0_c00]
  decide

theorem censusValue_m13 : censusValue 13 = (579, 138) := by
  change pairAdd (chunkResult 13 0 0) ((0, 0)) = (579, 138)
  rw [_root_.chunk_m13_k0_c00]
  decide

theorem censusValue_m14 : censusValue 14 = (231, 91) := by
  change pairAdd (chunkResult 14 1 0) (pairAdd (chunkResult 14 1 1) ((0, 0))) = (231, 91)
  rw [_root_.chunk_m14_k1_c00, _root_.chunk_m14_k1_c01]
  decide

theorem censusValue_m15 : censusValue 15 = (3575, 854) := by
  change pairAdd (chunkResult 15 2 0) (pairAdd (chunkResult 15 2 1) (pairAdd (chunkResult 15 2 2) (pairAdd (chunkResult 15 2 3) ((0, 0))))) = (3575, 854)
  rw [_root_.chunk_m15_k2_c00, _root_.chunk_m15_k2_c01, _root_.chunk_m15_k2_c02, _root_.chunk_m15_k2_c03]
  decide

theorem censusValue_m16 : censusValue 16 = (2496, 656) := by
  change pairAdd (chunkResult 16 2 0) (pairAdd (chunkResult 16 2 1) (pairAdd (chunkResult 16 2 2) (pairAdd (chunkResult 16 2 3) ((0, 0))))) = (2496, 656)
  rw [_root_.chunk_m16_k2_c00, _root_.chunk_m16_k2_c01, _root_.chunk_m16_k2_c02, _root_.chunk_m16_k2_c03]
  decide

theorem censusValue_m17 : censusValue 17 = (18432, 3140) := by
  change pairAdd (chunkResult 17 3 0) (pairAdd (chunkResult 17 3 1) (pairAdd (chunkResult 17 3 2) (pairAdd (chunkResult 17 3 3) (pairAdd (chunkResult 17 3 4) (pairAdd (chunkResult 17 3 5) (pairAdd (chunkResult 17 3 6) (pairAdd (chunkResult 17 3 7) ((0, 0))))))))) = (18432, 3140)
  rw [_root_.chunk_m17_k3_c00, _root_.chunk_m17_k3_c01, _root_.chunk_m17_k3_c02, _root_.chunk_m17_k3_c03, _root_.chunk_m17_k3_c04, _root_.chunk_m17_k3_c05, _root_.chunk_m17_k3_c06, _root_.chunk_m17_k3_c07]
  decide

theorem censusValue_m18 : censusValue 18 = (18264, 3400) := by
  change pairAdd (chunkResult 18 4 0) (pairAdd (chunkResult 18 4 1) (pairAdd (chunkResult 18 4 2) (pairAdd (chunkResult 18 4 3) (pairAdd (chunkResult 18 4 4) (pairAdd (chunkResult 18 4 5) (pairAdd (chunkResult 18 4 6) (pairAdd (chunkResult 18 4 7) (pairAdd (chunkResult 18 4 8) (pairAdd (chunkResult 18 4 9) (pairAdd (chunkResult 18 4 10) (pairAdd (chunkResult 18 4 11) (pairAdd (chunkResult 18 4 12) (pairAdd (chunkResult 18 4 13) (pairAdd (chunkResult 18 4 14) (pairAdd (chunkResult 18 4 15) ((0, 0))))))))))))))))) = (18264, 3400)
  rw [_root_.chunk_m18_k4_c00, _root_.chunk_m18_k4_c01, _root_.chunk_m18_k4_c02, _root_.chunk_m18_k4_c03, _root_.chunk_m18_k4_c04, _root_.chunk_m18_k4_c05, _root_.chunk_m18_k4_c06, _root_.chunk_m18_k4_c07, _root_.chunk_m18_k4_c08, _root_.chunk_m18_k4_c09, _root_.chunk_m18_k4_c10, _root_.chunk_m18_k4_c11, _root_.chunk_m18_k4_c12, _root_.chunk_m18_k4_c13, _root_.chunk_m18_k4_c14, _root_.chunk_m18_k4_c15]
  decide

/-- `Proposition prop:twolevelcensus`: exact census of bad two-level faces
for `m = 5,...,18`. -/
theorem prop_twolevelcensus :
    censusValue 5 = (0, 0) ∧
    censusValue 6 = (0, 0) ∧
    censusValue 7 = (0, 0) ∧
    censusValue 8 = (0, 0) ∧
    censusValue 9 = (12, 12) ∧
    censusValue 10 = (0, 0) ∧
    censusValue 11 = (75, 45) ∧
    censusValue 12 = (5, 5) ∧
    censusValue 13 = (579, 138) ∧
    censusValue 14 = (231, 91) ∧
    censusValue 15 = (3575, 854) ∧
    censusValue 16 = (2496, 656) ∧
    censusValue 17 = (18432, 3140) ∧
    censusValue 18 = (18264, 3400) := by
  exact ⟨censusValue_m5, censusValue_m6, censusValue_m7, censusValue_m8, censusValue_m9, censusValue_m10, censusValue_m11, censusValue_m12, censusValue_m13, censusValue_m14, censusValue_m15, censusValue_m16, censusValue_m17, censusValue_m18⟩

