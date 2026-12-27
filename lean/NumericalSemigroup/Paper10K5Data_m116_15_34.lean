import NumericalSemigroup.Paper8Generated

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

/-! Literal K=5 Apéry table; generated and checked by verify_k5.py. -/

namespace NumericalSemigroup.Paper10.K5WitnessData

namespace K5_m116_15_34

/-- The multiplicity and five shifted first-level generators. -/
def gens : List ℕ := [116, 168, 169, 173, 186, 189]

/-- The literal Apéry table, indexed by residue modulo the multiplicity. -/
def wL : List ℕ := [0, 465, 466, 467, 468, 469, 354, 355, 472, 357, 358, 359, 476, 477, 362, 479, 480, 481, 482, 483, 484, 485, 486, 487, 372, 489, 490, 375, 492, 493, 378, 495, 496, 497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515, 168, 169, 518, 519, 520, 173, 522, 523, 524, 525, 526, 527, 528, 529, 530, 531, 532, 533, 186, 535, 536, 189, 538, 539, 540, 541, 542, 543, 544, 545, 546, 547, 548, 549, 550, 551, 552, 553, 554, 555, 556, 557, 558, 559, 560, 561, 562, 563, 564, 565, 566, 567, 336, 337, 338, 455, 456, 341, 342, 459, 460, 461, 346, 463]

/-- Generator-list representations for all below-conductor table entries. -/
def reps : List (List ℕ) :=
  [[],
   [],
   [],
   [],
   [],
   [],
   [168, 186],
   [169, 186],
   [],
   [168, 189],
   [169, 189],
   [173, 186],
   [],
   [],
   [173, 189],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [186, 186],
   [],
   [],
   [186, 189],
   [],
   [],
   [189, 189],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [168, 168, 168],
   [168, 168, 169],
   [168, 169, 169],
   [169, 169, 169],
   [],
   [168, 168, 173],
   [168, 169, 173],
   [169, 169, 173],
   [],
   [],
   [168, 173, 173],
   [169, 173, 173],
   [168],
   [169],
   [],
   [173, 173, 173],
   [],
   [173],
   [168, 168, 186],
   [168, 169, 186],
   [169, 169, 186],
   [168, 168, 189],
   [168, 169, 189],
   [169, 169, 189],
   [169, 173, 186],
   [],
   [168, 173, 189],
   [169, 173, 189],
   [173, 173, 186],
   [],
   [186],
   [173, 173, 189],
   [],
   [189],
   [],
   [],
   [168, 186, 186],
   [169, 186, 186],
   [],
   [168, 186, 189],
   [169, 186, 189],
   [173, 186, 186],
   [168, 189, 189],
   [169, 189, 189],
   [173, 186, 189],
   [],
   [],
   [173, 189, 189],
   [],
   [],
   [],
   [],
   [],
   [],
   [186, 186, 186],
   [],
   [],
   [186, 186, 189],
   [],
   [],
   [186, 189, 189],
   [],
   [],
   [189, 189, 189],
   [168, 168],
   [168, 169],
   [169, 169],
   [],
   [],
   [168, 173],
   [169, 173],
   [],
   [],
   [],
   [173, 173],
   []]

/-- The Apéry table as a function, with default zero outside the list. -/
def w : ℕ → ℕ := fun r => wL.getD r 0

/-- The complete kernel-checkable generated-semigroup certificate. -/
def data : Paper8Witnesses.GeneratedData where
  m := 116
  gs := gens
  C := 452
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

end K5_m116_15_34

end NumericalSemigroup.Paper10.K5WitnessData
