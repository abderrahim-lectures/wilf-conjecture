import NumericalSemigroup.Paper8Generated

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

/-! Literal K=5 Apéry table; generated and checked by verify_k5.py. -/

namespace NumericalSemigroup.Paper10.K5WitnessData

namespace K5_m89_15_31

/-- The multiplicity and five shifted first-level generators. -/
def gens : List ℕ := [89, 134, 137, 139, 147, 148]

/-- The literal Apéry table, indexed by residue modulo the multiplicity. -/
def wL : List ℕ := [0, 268, 358, 359, 271, 361, 273, 274, 364, 276, 366, 278, 368, 369, 281, 282, 372, 284, 285, 286, 287, 377, 378, 379, 380, 381, 382, 294, 295, 296, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 134, 402, 403, 137, 405, 139, 407, 408, 409, 410, 411, 412, 413, 147, 148, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 443, 444]

/-- Generator-list representations for all below-conductor table entries. -/
def reps : List (List ℕ) :=
  [[],
   [134, 134],
   [],
   [],
   [134, 137],
   [],
   [134, 139],
   [137, 137],
   [],
   [137, 139],
   [],
   [139, 139],
   [],
   [],
   [134, 147],
   [134, 148],
   [],
   [137, 147],
   [137, 148],
   [139, 147],
   [139, 148],
   [],
   [],
   [],
   [],
   [],
   [],
   [147, 147],
   [147, 148],
   [148, 148],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [134],
   [134, 134, 134],
   [],
   [137],
   [134, 134, 137],
   [139],
   [134, 134, 139],
   [134, 137, 137],
   [],
   [134, 137, 139],
   [137, 137, 137],
   [134, 139, 139],
   [137, 137, 139],
   [147],
   [148],
   [134, 134, 148],
   [139, 139, 139],
   [134, 137, 147],
   [134, 137, 148],
   [134, 139, 147],
   [134, 139, 148],
   [137, 137, 148],
   [137, 139, 147],
   [137, 139, 148],
   [139, 139, 147],
   [139, 139, 148],
   [],
   [134, 147, 147],
   [134, 147, 148],
   [134, 148, 148],
   [137, 147, 147],
   [137, 147, 148],
   [137, 148, 148],
   [139, 147, 148],
   [139, 148, 148],
   [],
   [],
   [],
   [],
   [],
   [147, 147, 147],
   [147, 147, 148],
   [147, 148, 148],
   [148, 148, 148]]

/-- The Apéry table as a function, with default zero outside the list. -/
def w : ℕ → ℕ := fun r => wL.getD r 0

/-- The complete kernel-checkable generated-semigroup certificate. -/
def data : Paper8Witnesses.GeneratedData where
  m := 89
  gs := gens
  C := 356
  wL := wL
  wF := w
  reps := reps
  hm := by norm_num
  h2 := by norm_num
  hgs := by decide
  hmem := by decide
  hC := by norm_num
  hmC := by norm_num
  hcheck := by decide
  hw := by intro r hr; rfl
  hgap := by decide

end K5_m89_15_31

end NumericalSemigroup.Paper10.K5WitnessData
