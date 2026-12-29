import NumericalSemigroup.Paper8Generated

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

/-! Literal Apéry certificate for Paper 15, `thm:k4realized`. -/

namespace Paper15.Concentrated.K4WitnessData

def gens : List ℕ := [74, 83, 102, 104, 107]

def wL : List ℕ := [0, 297, 298, 299, 300, 301, 302, 303, 304, 83, 306, 307, 308, 309, 310, 311, 312, 313, 166, 315, 316, 317, 318, 319, 320, 321, 322, 249, 102, 325, 104, 327, 328, 107, 330, 331, 332, 185, 260, 187, 262, 263, 190, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 204, 279, 206, 281, 208, 209, 284, 211, 286, 287, 214, 289, 290, 291, 292, 293, 294, 295]

def reps : List (List ℕ) :=
  [[],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [83],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [83, 83],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [83, 83, 83],
   [102],
   [],
   [104],
   [],
   [],
   [107],
   [],
   [],
   [],
   [83, 102],
   [],
   [83, 104],
   [],
   [],
   [83, 107],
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
   [102, 102],
   [],
   [102, 104],
   [],
   [104, 104],
   [102, 107],
   [],
   [104, 107],
   [],
   [],
   [107, 107],
   [],
   [],
   [],
   [],
   [],
   [],
   []]

def w : ℕ → ℕ := fun r => wL.getD r 0

def data : Paper8Witnesses.GeneratedData where
  m := 74
  gs := gens
  C := 259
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

end Paper15.Concentrated.K4WitnessData
