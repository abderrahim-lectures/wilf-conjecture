import NumericalSemigroup.Paper8Generated

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

/-! Literal K=5 Apéry table; generated and checked by verify_k5.py. -/

namespace NumericalSemigroup.Paper10.K5WitnessData

namespace K5_m98_14_30

/-- The multiplicity and five shifted first-level generators. -/
def gens : List ℕ := [98, 148, 149, 157, 162, 163]

/-- The literal Apéry table, indexed by residue modulo the multiplicity. -/
def wL : List ℕ := [0, 393, 296, 297, 298, 397, 398, 399, 400, 401, 402, 305, 306, 405, 406, 407, 310, 311, 312, 411, 314, 413, 414, 415, 416, 319, 320, 419, 420, 421, 324, 325, 326, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 148, 149, 444, 445, 446, 447, 448, 449, 450, 157, 452, 453, 454, 455, 162, 163, 458, 459, 460, 461, 462, 463, 464, 465, 466, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 484, 485, 486, 487, 488, 489]

/-- Generator-list representations for all below-conductor table entries. -/
def reps : List (List ℕ) :=
  [[],
   [],
   [148, 148],
   [148, 149],
   [149, 149],
   [],
   [],
   [],
   [],
   [],
   [],
   [148, 157],
   [149, 157],
   [],
   [],
   [],
   [148, 162],
   [148, 163],
   [149, 163],
   [],
   [157, 157],
   [],
   [],
   [],
   [],
   [157, 162],
   [157, 163],
   [],
   [],
   [],
   [162, 162],
   [162, 163],
   [163, 163],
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
   [],
   [],
   [148],
   [149],
   [148, 148, 148],
   [148, 148, 149],
   [148, 149, 149],
   [149, 149, 149],
   [],
   [],
   [],
   [157],
   [],
   [148, 148, 157],
   [148, 149, 157],
   [149, 149, 157],
   [162],
   [163],
   [148, 148, 162],
   [148, 148, 163],
   [148, 149, 163],
   [149, 149, 163],
   [148, 157, 157],
   [149, 157, 157],
   [],
   [],
   [],
   [148, 157, 162],
   [148, 157, 163],
   [149, 157, 163],
   [],
   [157, 157, 157],
   [148, 162, 162],
   [148, 162, 163],
   [148, 163, 163],
   [149, 163, 163],
   [157, 157, 162],
   [157, 157, 163],
   [],
   [],
   [],
   [157, 162, 162],
   [157, 162, 163],
   [157, 163, 163],
   [],
   [],
   [162, 162, 162],
   [162, 162, 163],
   [162, 163, 163],
   [163, 163, 163]]

/-- The Apéry table as a function, with default zero outside the list. -/
def w : ℕ → ℕ := fun r => wL.getD r 0

/-- The complete kernel-checkable generated-semigroup certificate. -/
def data : Paper8Witnesses.GeneratedData where
  m := 98
  gs := gens
  C := 392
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

end K5_m98_14_30

end NumericalSemigroup.Paper10.K5WitnessData
