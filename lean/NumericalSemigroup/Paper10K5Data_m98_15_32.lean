import NumericalSemigroup.Paper8Generated

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

/-! Literal K=5 Apéry table; generated and checked by verify_k5.py. -/

namespace NumericalSemigroup.Paper10.K5WitnessData

namespace K5_m98_15_32

/-- The multiplicity and five shifted first-level generators. -/
def gens : List ℕ := [98, 144, 145, 156, 158, 161]

/-- The literal Apéry table, indexed by residue modulo the multiplicity. -/
def wL : List ℕ := [0, 393, 394, 395, 396, 397, 300, 301, 302, 303, 402, 305, 306, 405, 406, 407, 408, 409, 312, 411, 314, 413, 316, 317, 416, 319, 418, 419, 322, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 144, 145, 440, 441, 442, 443, 444, 445, 446, 447, 448, 449, 156, 451, 158, 453, 454, 161, 456, 457, 458, 459, 460, 461, 462, 463, 464, 465, 466, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 288, 289, 290, 389, 390, 391]

/-- Generator-list representations for all below-conductor table entries. -/
def reps : List (List ℕ) :=
  [[],
   [],
   [],
   [],
   [],
   [],
   [144, 156],
   [145, 156],
   [144, 158],
   [145, 158],
   [],
   [144, 161],
   [145, 161],
   [],
   [],
   [],
   [],
   [],
   [156, 156],
   [],
   [156, 158],
   [],
   [158, 158],
   [156, 161],
   [],
   [158, 161],
   [],
   [],
   [161, 161],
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
   [144, 144, 144],
   [144, 144, 145],
   [144, 145, 145],
   [145, 145, 145],
   [],
   [],
   [144],
   [145],
   [],
   [],
   [],
   [],
   [144, 144, 156],
   [144, 145, 156],
   [144, 144, 158],
   [144, 145, 158],
   [145, 145, 158],
   [144, 144, 161],
   [156],
   [145, 145, 161],
   [158],
   [],
   [],
   [161],
   [144, 156, 156],
   [145, 156, 156],
   [144, 156, 158],
   [145, 156, 158],
   [144, 158, 158],
   [144, 156, 161],
   [145, 156, 161],
   [144, 158, 161],
   [145, 158, 161],
   [],
   [144, 161, 161],
   [145, 161, 161],
   [156, 156, 156],
   [],
   [156, 156, 158],
   [],
   [156, 158, 158],
   [156, 156, 161],
   [158, 158, 158],
   [156, 158, 161],
   [],
   [158, 158, 161],
   [156, 161, 161],
   [],
   [158, 161, 161],
   [],
   [],
   [161, 161, 161],
   [144, 144],
   [144, 145],
   [145, 145],
   [],
   [],
   []]

/-- The Apéry table as a function, with default zero outside the list. -/
def w : ℕ → ℕ := fun r => wL.getD r 0

/-- The complete kernel-checkable generated-semigroup certificate. -/
def data : Paper8Witnesses.GeneratedData where
  m := 98
  gs := gens
  C := 386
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

end K5_m98_15_32

end NumericalSemigroup.Paper10.K5WitnessData
