import NumericalSemigroup.Paper8Generated

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

/-! Literal K=5 Apéry table; generated and checked by verify_k5.py. -/

namespace NumericalSemigroup.Paper10.K5WitnessData

namespace K5_m108_15_33

/-- The multiplicity and five shifted first-level generators. -/
def gens : List ℕ := [108, 158, 159, 163, 174, 177]

/-- The literal Apéry table, indexed by residue modulo the multiplicity. -/
def wL : List ℕ := [0, 433, 326, 435, 436, 437, 438, 439, 332, 333, 442, 335, 336, 337, 446, 447, 340, 449, 450, 451, 452, 453, 454, 455, 348, 457, 458, 351, 460, 461, 354, 463, 464, 465, 466, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 158, 159, 484, 485, 486, 163, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 174, 499, 500, 177, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515, 516, 517, 518, 519, 520, 521, 522, 523, 524, 525, 526, 527, 528, 529, 530, 531, 316, 317, 318, 427, 428, 321, 322, 431]

/-- Generator-list representations for all below-conductor table entries. -/
def reps : List (List ℕ) :=
  [[],
   [],
   [163, 163],
   [],
   [],
   [],
   [],
   [],
   [158, 174],
   [159, 174],
   [],
   [158, 177],
   [159, 177],
   [163, 174],
   [],
   [],
   [163, 177],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [174, 174],
   [],
   [],
   [174, 177],
   [],
   [],
   [177, 177],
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
   [158, 158, 158],
   [158, 158, 159],
   [158, 159, 159],
   [159, 159, 159],
   [],
   [158, 158, 163],
   [158, 159, 163],
   [159, 159, 163],
   [158],
   [159],
   [158, 163, 163],
   [159, 163, 163],
   [],
   [163],
   [],
   [163, 163, 163],
   [158, 158, 174],
   [158, 159, 174],
   [159, 159, 174],
   [158, 158, 177],
   [158, 159, 177],
   [159, 159, 177],
   [159, 163, 174],
   [],
   [174],
   [159, 163, 177],
   [163, 163, 174],
   [177],
   [],
   [163, 163, 177],
   [],
   [],
   [158, 174, 174],
   [159, 174, 174],
   [],
   [158, 174, 177],
   [159, 174, 177],
   [163, 174, 174],
   [158, 177, 177],
   [159, 177, 177],
   [163, 174, 177],
   [],
   [],
   [163, 177, 177],
   [],
   [],
   [],
   [],
   [174, 174, 174],
   [],
   [],
   [174, 174, 177],
   [],
   [],
   [174, 177, 177],
   [],
   [],
   [177, 177, 177],
   [158, 158],
   [158, 159],
   [159, 159],
   [],
   [],
   [158, 163],
   [159, 163],
   []]

/-- The Apéry table as a function, with default zero outside the list. -/
def w : ℕ → ℕ := fun r => wL.getD r 0

/-- The complete kernel-checkable generated-semigroup certificate. -/
def data : Paper8Witnesses.GeneratedData where
  m := 108
  gs := gens
  C := 424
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

end K5_m108_15_33

end NumericalSemigroup.Paper10.K5WitnessData
