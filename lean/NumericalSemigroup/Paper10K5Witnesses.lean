import NumericalSemigroup.Paper8Generated
import NumericalSemigroup.Paper7Identities

set_option maxRecDepth 1000000
set_option maxHeartbeats 8000000

/-!
# Paper 10 support: six clean `K=5` near-miss witnesses

Literal Apéry tables and representations were generated and independently
checked by `generate_k5_lean.py` and `verify_boxes.py`.  Every semantic
statement below concerns the actual `NS` from `Paper8Witnesses.GeneratedData`.
-/

namespace NumericalSemigroup.Paper10

open NumericalSemigroup
open NumericalSemigroup.AperyCertificate

/-- Generators for the `u14w30` clean depth-four semigroup. -/
def u14w30gens : List ℕ := [
    98, 148, 149, 157, 162, 163]

/-- Certified Apéry table for `u14w30`, indexed by residue modulo 98. -/
def u14w30wL : List ℕ := [
    0, 393, 296, 297, 298, 397, 398, 399, 400, 401, 402, 305,
    306, 405, 406, 407, 310, 311, 312, 411, 314, 413, 414, 415,
    416, 319, 320, 419, 420, 421, 324, 325, 326, 425, 426, 427,
    428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439,
    440, 441, 148, 149, 444, 445, 446, 447, 448, 449, 450, 157,
    452, 453, 454, 455, 162, 163, 458, 459, 460, 461, 462, 463,
    464, 465, 466, 467, 468, 469, 470, 471, 472, 473, 474, 475,
    476, 477, 478, 479, 480, 481, 482, 483, 484, 485, 486, 487,
    488, 489]

/-- Generator-list representations of the below-conductor Apéry entries. -/
def u14w30reps : List (List ℕ) := [
    [],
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
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [157],
    [],
    [],
    [],
    [],
    [162],
    [163],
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
    []]

/-- The Apéry table as a function, with default value zero outside its list. -/
def u14w30w (r : ℕ) : ℕ := u14w30wL.getD r 0

/-- The complete generated-data certificate for `u14w30`. -/
def u14w30Data : Paper8Witnesses.GeneratedData where
  m := 98
  gs := u14w30gens
  C := 392
  wL := u14w30wL
  wF := u14w30w
  reps := u14w30reps
  hm := by norm_num
  h2 := by norm_num
  hgs := by decide
  hmem := by decide
  hC := by norm_num
  hmC := by norm_num
  hcheck := by decide
  hw := by intro r hr; rfl
  hgap := by decide

/-- The actual numerical semigroup underlying `u14w30Data`. -/
abbrev u14w30NS : NS := u14w30Data.NS

/-- Multiplicity of `u14w30NS`. -/
lemma u14w30_mult : u14w30NS.mult = 98 := u14w30Data.mult

/-- Conductor of `u14w30NS`. -/
lemma u14w30_conductor : u14w30NS.conductor = 392 := u14w30Data.conductor

/-- Depth of `u14w30NS`. -/
lemma u14w30_q : u14w30NS.q = 4 := by rw [u14w30Data.q]; decide

/-- The conductor defect `rho` of `u14w30NS`. -/
lemma u14w30_rho : u14w30NS.rho = 0 := by rw [u14w30Data.rho]; decide

/-- Exactly six primitives lie below the conductor. -/
lemma u14w30_Pleft_card : u14w30NS.Pleft.card = 6 := by
  rw [u14w30Data.Pleft_eq (by decide) (by decide)]
  decide

/-- Cardinality of `L` for `u14w30NS`. -/
lemma u14w30_L_card : u14w30NS.L.card = 33 := by
  rw [u14w30Data.L_card]
  decide

/-- Number of decomposable elements in the top interval. -/
lemma u14w30_dq : u14w30NS.dq = 50 := by
  rw [u14w30Data.dq_count]
  decide

/-- The zeroth Apéry level is the singleton zero. -/
lemma u14w30_alpha_zero : u14w30NS.alpha 0 = 1 := by
  rw [AperyCertificate.alpha_eq_table u14w30Data.apery]
  simp only [NumericalSemigroup.NS.inLevel, u14w30_q, u14w30_mult, u14w30_rho]
  decide

/-- The first Apéry level has five elements. -/
lemma u14w30_alpha_one : u14w30NS.alpha 1 = 5 := by
  rw [AperyCertificate.alpha_eq_table u14w30Data.apery]
  simp only [NumericalSemigroup.NS.inLevel, u14w30_q, u14w30_mult, u14w30_rho]
  decide

/-- The second Apéry level is empty in the clean region. -/
lemma u14w30_alpha_two : u14w30NS.alpha 2 = 0 := by
  rw [AperyCertificate.alpha_eq_table u14w30Data.apery]
  simp only [NumericalSemigroup.NS.inLevel, u14w30_q, u14w30_mult, u14w30_rho]
  decide

/-- The third Apéry level has the stated cardinality. -/
lemma u14w30_alpha_three : u14w30NS.alpha 3 = 14 := by
  rw [AperyCertificate.alpha_eq_table u14w30Data.apery]
  simp only [NumericalSemigroup.NS.inLevel, u14w30_q, u14w30_mult, u14w30_rho]
  decide

/-- The top decomposable Apéry count follows from `prop_45` and `dq`. -/
lemma u14w30_alpha_four : u14w30NS.alpha 4 = 30 := by
  have h := (Paper7.prop_45 u14w30NS (by rw [u14w30_q]; decide)).1
  rw [u14w30_q, u14w30_dq] at h
  norm_num [Finset.sum_range_succ, u14w30_alpha_zero, u14w30_alpha_one,
    u14w30_alpha_two, u14w30_alpha_three] at h
  omega

/-- Number of primitive elements in the top interval. -/
lemma u14w30_p_four : u14w30NS.p 4 = 48 := by
  have h := u14w30NS.p_q_add_dq
  rw [u14w30_q, u14w30_dq, u14w30_mult] at h
  omega

/-- Embedding dimension of `u14w30NS`. -/
lemma u14w30_embeddingDim : u14w30NS.embeddingDim = 54 := by
  rw [u14w30NS.embeddingDim_eq_Pleft_add_pq, u14w30_q,
    u14w30_Pleft_card, u14w30_p_four]

/-- The Wilf lower bound `W0` of `u14w30NS`. -/
lemma u14w30_W0 : u14w30NS.W0 = -2 := by
  unfold NumericalSemigroup.NS.W0
  rw [u14w30_Pleft_card, u14w30_L_card, u14w30_q, u14w30_dq, u14w30_rho]
  decide

/-- The Wilf number of `u14w30NS`. -/
lemma u14w30_W : u14w30NS.W = 1390 := by
  unfold NumericalSemigroup.NS.W
  rw [u14w30_embeddingDim, u14w30_L_card, u14w30_conductor]
  decide

/-- The `u14w30` row is a near-miss with positive Wilf number. -/
lemma u14w30_certificate :
    u14w30NS.alpha 3 = 14 ∧ u14w30NS.alpha 4 = 30 ∧
      u14w30NS.W0 = -2 ∧ 0 < u14w30NS.W := by
  rw [u14w30_alpha_three, u14w30_alpha_four, u14w30_W0, u14w30_W]
  decide

/-- Generators for the `u15w31` clean depth-four semigroup. -/
def u15w31gens : List ℕ := [
    89, 134, 137, 139, 147, 148]

/-- Certified Apéry table for `u15w31`, indexed by residue modulo 89. -/
def u15w31wL : List ℕ := [
    0, 268, 358, 359, 271, 361, 273, 274, 364, 276, 366, 278,
    368, 369, 281, 282, 372, 284, 285, 286, 287, 377, 378, 379,
    380, 381, 382, 294, 295, 296, 386, 387, 388, 389, 390, 391,
    392, 393, 394, 395, 396, 397, 398, 399, 400, 134, 402, 403,
    137, 405, 139, 407, 408, 409, 410, 411, 412, 413, 147, 148,
    416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427,
    428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439,
    440, 441, 442, 443, 444]

/-- Generator-list representations of the below-conductor Apéry entries. -/
def u15w31reps : List (List ℕ) := [
    [],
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
    [],
    [],
    [137],
    [],
    [139],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [147],
    [148],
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
    []]

/-- The Apéry table as a function, with default value zero outside its list. -/
def u15w31w (r : ℕ) : ℕ := u15w31wL.getD r 0

/-- The complete generated-data certificate for `u15w31`. -/
def u15w31Data : Paper8Witnesses.GeneratedData where
  m := 89
  gs := u15w31gens
  C := 356
  wL := u15w31wL
  wF := u15w31w
  reps := u15w31reps
  hm := by norm_num
  h2 := by norm_num
  hgs := by decide
  hmem := by decide
  hC := by norm_num
  hmC := by norm_num
  hcheck := by decide
  hw := by intro r hr; rfl
  hgap := by decide

/-- The actual numerical semigroup underlying `u15w31Data`. -/
abbrev u15w31NS : NS := u15w31Data.NS

/-- Multiplicity of `u15w31NS`. -/
lemma u15w31_mult : u15w31NS.mult = 89 := u15w31Data.mult

/-- Conductor of `u15w31NS`. -/
lemma u15w31_conductor : u15w31NS.conductor = 356 := u15w31Data.conductor

/-- Depth of `u15w31NS`. -/
lemma u15w31_q : u15w31NS.q = 4 := by rw [u15w31Data.q]; decide

/-- The conductor defect `rho` of `u15w31NS`. -/
lemma u15w31_rho : u15w31NS.rho = 0 := by rw [u15w31Data.rho]; decide

/-- Exactly six primitives lie below the conductor. -/
lemma u15w31_Pleft_card : u15w31NS.Pleft.card = 6 := by
  rw [u15w31Data.Pleft_eq (by decide) (by decide)]
  decide

/-- Cardinality of `L` for `u15w31NS`. -/
lemma u15w31_L_card : u15w31NS.L.card = 34 := by
  rw [u15w31Data.L_card]
  decide

/-- Number of decomposable elements in the top interval. -/
lemma u15w31_dq : u15w31NS.dq = 52 := by
  rw [u15w31Data.dq_count]
  decide

/-- The zeroth Apéry level is the singleton zero. -/
lemma u15w31_alpha_zero : u15w31NS.alpha 0 = 1 := by
  rw [AperyCertificate.alpha_eq_table u15w31Data.apery]
  simp only [NumericalSemigroup.NS.inLevel, u15w31_q, u15w31_mult, u15w31_rho]
  decide

/-- The first Apéry level has five elements. -/
lemma u15w31_alpha_one : u15w31NS.alpha 1 = 5 := by
  rw [AperyCertificate.alpha_eq_table u15w31Data.apery]
  simp only [NumericalSemigroup.NS.inLevel, u15w31_q, u15w31_mult, u15w31_rho]
  decide

/-- The second Apéry level is empty in the clean region. -/
lemma u15w31_alpha_two : u15w31NS.alpha 2 = 0 := by
  rw [AperyCertificate.alpha_eq_table u15w31Data.apery]
  simp only [NumericalSemigroup.NS.inLevel, u15w31_q, u15w31_mult, u15w31_rho]
  decide

/-- The third Apéry level has the stated cardinality. -/
lemma u15w31_alpha_three : u15w31NS.alpha 3 = 15 := by
  rw [AperyCertificate.alpha_eq_table u15w31Data.apery]
  simp only [NumericalSemigroup.NS.inLevel, u15w31_q, u15w31_mult, u15w31_rho]
  decide

/-- The top decomposable Apéry count follows from `prop_45` and `dq`. -/
lemma u15w31_alpha_four : u15w31NS.alpha 4 = 31 := by
  have h := (Paper7.prop_45 u15w31NS (by rw [u15w31_q]; decide)).1
  rw [u15w31_q, u15w31_dq] at h
  norm_num [Finset.sum_range_succ, u15w31_alpha_zero, u15w31_alpha_one,
    u15w31_alpha_two, u15w31_alpha_three] at h
  omega

/-- Number of primitive elements in the top interval. -/
lemma u15w31_p_four : u15w31NS.p 4 = 37 := by
  have h := u15w31NS.p_q_add_dq
  rw [u15w31_q, u15w31_dq, u15w31_mult] at h
  omega

/-- Embedding dimension of `u15w31NS`. -/
lemma u15w31_embeddingDim : u15w31NS.embeddingDim = 43 := by
  rw [u15w31NS.embeddingDim_eq_Pleft_add_pq, u15w31_q,
    u15w31_Pleft_card, u15w31_p_four]

/-- The Wilf lower bound `W0` of `u15w31NS`. -/
lemma u15w31_W0 : u15w31NS.W0 = -4 := by
  unfold NumericalSemigroup.NS.W0
  rw [u15w31_Pleft_card, u15w31_L_card, u15w31_q, u15w31_dq, u15w31_rho]
  decide

/-- The Wilf number of `u15w31NS`. -/
lemma u15w31_W : u15w31NS.W = 1106 := by
  unfold NumericalSemigroup.NS.W
  rw [u15w31_embeddingDim, u15w31_L_card, u15w31_conductor]
  decide

/-- The `u15w31` row is a near-miss with positive Wilf number. -/
lemma u15w31_certificate :
    u15w31NS.alpha 3 = 15 ∧ u15w31NS.alpha 4 = 31 ∧
      u15w31NS.W0 = -4 ∧ 0 < u15w31NS.W := by
  rw [u15w31_alpha_three, u15w31_alpha_four, u15w31_W0, u15w31_W]
  decide

/-- Generators for the `u15w32` clean depth-four semigroup. -/
def u15w32gens : List ℕ := [
    98, 144, 145, 156, 158, 161]

/-- Certified Apéry table for `u15w32`, indexed by residue modulo 98. -/
def u15w32wL : List ℕ := [
    0, 393, 394, 395, 396, 397, 300, 301, 302, 303, 402, 305,
    306, 405, 406, 407, 408, 409, 312, 411, 314, 413, 316, 317,
    416, 319, 418, 419, 322, 421, 422, 423, 424, 425, 426, 427,
    428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 144, 145,
    440, 441, 442, 443, 444, 445, 446, 447, 448, 449, 156, 451,
    158, 453, 454, 161, 456, 457, 458, 459, 460, 461, 462, 463,
    464, 465, 466, 467, 468, 469, 470, 471, 472, 473, 474, 475,
    476, 477, 478, 479, 480, 481, 482, 483, 288, 289, 290, 389,
    390, 391]

/-- Generator-list representations of the below-conductor Apéry entries. -/
def u15w32reps : List (List ℕ) := [
    [],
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
    [],
    [],
    [],
    [],
    [],
    [],
    [144],
    [145],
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
    [156],
    [],
    [158],
    [],
    [],
    [161],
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
    [144, 144],
    [144, 145],
    [145, 145],
    [],
    [],
    []]

/-- The Apéry table as a function, with default value zero outside its list. -/
def u15w32w (r : ℕ) : ℕ := u15w32wL.getD r 0

/-- The complete generated-data certificate for `u15w32`. -/
def u15w32Data : Paper8Witnesses.GeneratedData where
  m := 98
  gs := u15w32gens
  C := 386
  wL := u15w32wL
  wF := u15w32w
  reps := u15w32reps
  hm := by norm_num
  h2 := by norm_num
  hgs := by decide
  hmem := by decide
  hC := by norm_num
  hmC := by norm_num
  hcheck := by decide
  hw := by intro r hr; rfl
  hgap := by decide

/-- The actual numerical semigroup underlying `u15w32Data`. -/
abbrev u15w32NS : NS := u15w32Data.NS

/-- Multiplicity of `u15w32NS`. -/
lemma u15w32_mult : u15w32NS.mult = 98 := u15w32Data.mult

/-- Conductor of `u15w32NS`. -/
lemma u15w32_conductor : u15w32NS.conductor = 386 := u15w32Data.conductor

/-- Depth of `u15w32NS`. -/
lemma u15w32_q : u15w32NS.q = 4 := by rw [u15w32Data.q]; decide

/-- The conductor defect `rho` of `u15w32NS`. -/
lemma u15w32_rho : u15w32NS.rho = 6 := by rw [u15w32Data.rho]; decide

/-- Exactly six primitives lie below the conductor. -/
lemma u15w32_Pleft_card : u15w32NS.Pleft.card = 6 := by
  rw [u15w32Data.Pleft_eq (by decide) (by decide)]
  decide

/-- Cardinality of `L` for `u15w32NS`. -/
lemma u15w32_L_card : u15w32NS.L.card = 34 := by
  rw [u15w32Data.L_card]
  decide

/-- Number of decomposable elements in the top interval. -/
lemma u15w32_dq : u15w32NS.dq = 53 := by
  rw [u15w32Data.dq_count]
  decide

/-- The zeroth Apéry level is the singleton zero. -/
lemma u15w32_alpha_zero : u15w32NS.alpha 0 = 1 := by
  rw [AperyCertificate.alpha_eq_table u15w32Data.apery]
  simp only [NumericalSemigroup.NS.inLevel, u15w32_q, u15w32_mult, u15w32_rho]
  decide

/-- The first Apéry level has five elements. -/
lemma u15w32_alpha_one : u15w32NS.alpha 1 = 5 := by
  rw [AperyCertificate.alpha_eq_table u15w32Data.apery]
  simp only [NumericalSemigroup.NS.inLevel, u15w32_q, u15w32_mult, u15w32_rho]
  decide

/-- The second Apéry level is empty in the clean region. -/
lemma u15w32_alpha_two : u15w32NS.alpha 2 = 0 := by
  rw [AperyCertificate.alpha_eq_table u15w32Data.apery]
  simp only [NumericalSemigroup.NS.inLevel, u15w32_q, u15w32_mult, u15w32_rho]
  decide

/-- The third Apéry level has the stated cardinality. -/
lemma u15w32_alpha_three : u15w32NS.alpha 3 = 15 := by
  rw [AperyCertificate.alpha_eq_table u15w32Data.apery]
  simp only [NumericalSemigroup.NS.inLevel, u15w32_q, u15w32_mult, u15w32_rho]
  decide

/-- The top decomposable Apéry count follows from `prop_45` and `dq`. -/
lemma u15w32_alpha_four : u15w32NS.alpha 4 = 32 := by
  have h := (Paper7.prop_45 u15w32NS (by rw [u15w32_q]; decide)).1
  rw [u15w32_q, u15w32_dq] at h
  norm_num [Finset.sum_range_succ, u15w32_alpha_zero, u15w32_alpha_one,
    u15w32_alpha_two, u15w32_alpha_three] at h
  omega

/-- Number of primitive elements in the top interval. -/
lemma u15w32_p_four : u15w32NS.p 4 = 45 := by
  have h := u15w32NS.p_q_add_dq
  rw [u15w32_q, u15w32_dq, u15w32_mult] at h
  omega

/-- Embedding dimension of `u15w32NS`. -/
lemma u15w32_embeddingDim : u15w32NS.embeddingDim = 51 := by
  rw [u15w32NS.embeddingDim_eq_Pleft_add_pq, u15w32_q,
    u15w32_Pleft_card, u15w32_p_four]

/-- The Wilf lower bound `W0` of `u15w32NS`. -/
lemma u15w32_W0 : u15w32NS.W0 = -2 := by
  unfold NumericalSemigroup.NS.W0
  rw [u15w32_Pleft_card, u15w32_L_card, u15w32_q, u15w32_dq, u15w32_rho]
  decide

/-- The Wilf number of `u15w32NS`. -/
lemma u15w32_W : u15w32NS.W = 1348 := by
  unfold NumericalSemigroup.NS.W
  rw [u15w32_embeddingDim, u15w32_L_card, u15w32_conductor]
  decide

/-- The `u15w32` row is a near-miss with positive Wilf number. -/
lemma u15w32_certificate :
    u15w32NS.alpha 3 = 15 ∧ u15w32NS.alpha 4 = 32 ∧
      u15w32NS.W0 = -2 ∧ 0 < u15w32NS.W := by
  rw [u15w32_alpha_three, u15w32_alpha_four, u15w32_W0, u15w32_W]
  decide

/-- Generators for the `u15w33` clean depth-four semigroup. -/
def u15w33gens : List ℕ := [
    108, 158, 159, 163, 174, 177]

/-- Certified Apéry table for `u15w33`, indexed by residue modulo 108. -/
def u15w33wL : List ℕ := [
    0, 433, 326, 435, 436, 437, 438, 439, 332, 333, 442, 335,
    336, 337, 446, 447, 340, 449, 450, 451, 452, 453, 454, 455,
    348, 457, 458, 351, 460, 461, 354, 463, 464, 465, 466, 467,
    468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479,
    480, 481, 158, 159, 484, 485, 486, 163, 488, 489, 490, 491,
    492, 493, 494, 495, 496, 497, 174, 499, 500, 177, 502, 503,
    504, 505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515,
    516, 517, 518, 519, 520, 521, 522, 523, 524, 525, 526, 527,
    528, 529, 530, 531, 316, 317, 318, 427, 428, 321, 322, 431]

/-- Generator-list representations of the below-conductor Apéry entries. -/
def u15w33reps : List (List ℕ) := [
    [],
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
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [158],
    [159],
    [],
    [],
    [],
    [163],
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
    [174],
    [],
    [],
    [177],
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
    [158, 158],
    [158, 159],
    [159, 159],
    [],
    [],
    [158, 163],
    [159, 163],
    []]

/-- The Apéry table as a function, with default value zero outside its list. -/
def u15w33w (r : ℕ) : ℕ := u15w33wL.getD r 0

/-- The complete generated-data certificate for `u15w33`. -/
def u15w33Data : Paper8Witnesses.GeneratedData where
  m := 108
  gs := u15w33gens
  C := 424
  wL := u15w33wL
  wF := u15w33w
  reps := u15w33reps
  hm := by norm_num
  h2 := by norm_num
  hgs := by decide
  hmem := by decide
  hC := by norm_num
  hmC := by norm_num
  hcheck := by decide
  hw := by intro r hr; rfl
  hgap := by decide

/-- The actual numerical semigroup underlying `u15w33Data`. -/
abbrev u15w33NS : NS := u15w33Data.NS

/-- Multiplicity of `u15w33NS`. -/
lemma u15w33_mult : u15w33NS.mult = 108 := u15w33Data.mult

/-- Conductor of `u15w33NS`. -/
lemma u15w33_conductor : u15w33NS.conductor = 424 := u15w33Data.conductor

/-- Depth of `u15w33NS`. -/
lemma u15w33_q : u15w33NS.q = 4 := by rw [u15w33Data.q]; decide

/-- The conductor defect `rho` of `u15w33NS`. -/
lemma u15w33_rho : u15w33NS.rho = 8 := by rw [u15w33Data.rho]; decide

/-- Exactly six primitives lie below the conductor. -/
lemma u15w33_Pleft_card : u15w33NS.Pleft.card = 6 := by
  rw [u15w33Data.Pleft_eq (by decide) (by decide)]
  decide

/-- Cardinality of `L` for `u15w33NS`. -/
lemma u15w33_L_card : u15w33NS.L.card = 34 := by
  rw [u15w33Data.L_card]
  decide

/-- Number of decomposable elements in the top interval. -/
lemma u15w33_dq : u15w33NS.dq = 54 := by
  rw [u15w33Data.dq_count]
  decide

/-- The zeroth Apéry level is the singleton zero. -/
lemma u15w33_alpha_zero : u15w33NS.alpha 0 = 1 := by
  rw [AperyCertificate.alpha_eq_table u15w33Data.apery]
  simp only [NumericalSemigroup.NS.inLevel, u15w33_q, u15w33_mult, u15w33_rho]
  decide

/-- The first Apéry level has five elements. -/
lemma u15w33_alpha_one : u15w33NS.alpha 1 = 5 := by
  rw [AperyCertificate.alpha_eq_table u15w33Data.apery]
  simp only [NumericalSemigroup.NS.inLevel, u15w33_q, u15w33_mult, u15w33_rho]
  decide

/-- The second Apéry level is empty in the clean region. -/
lemma u15w33_alpha_two : u15w33NS.alpha 2 = 0 := by
  rw [AperyCertificate.alpha_eq_table u15w33Data.apery]
  simp only [NumericalSemigroup.NS.inLevel, u15w33_q, u15w33_mult, u15w33_rho]
  decide

/-- The third Apéry level has the stated cardinality. -/
lemma u15w33_alpha_three : u15w33NS.alpha 3 = 15 := by
  rw [AperyCertificate.alpha_eq_table u15w33Data.apery]
  simp only [NumericalSemigroup.NS.inLevel, u15w33_q, u15w33_mult, u15w33_rho]
  decide

/-- The top decomposable Apéry count follows from `prop_45` and `dq`. -/
lemma u15w33_alpha_four : u15w33NS.alpha 4 = 33 := by
  have h := (Paper7.prop_45 u15w33NS (by rw [u15w33_q]; decide)).1
  rw [u15w33_q, u15w33_dq] at h
  norm_num [Finset.sum_range_succ, u15w33_alpha_zero, u15w33_alpha_one,
    u15w33_alpha_two, u15w33_alpha_three] at h
  omega

/-- Number of primitive elements in the top interval. -/
lemma u15w33_p_four : u15w33NS.p 4 = 54 := by
  have h := u15w33NS.p_q_add_dq
  rw [u15w33_q, u15w33_dq, u15w33_mult] at h
  omega

/-- Embedding dimension of `u15w33NS`. -/
lemma u15w33_embeddingDim : u15w33NS.embeddingDim = 60 := by
  rw [u15w33NS.embeddingDim_eq_Pleft_add_pq, u15w33_q,
    u15w33_Pleft_card, u15w33_p_four]

/-- The Wilf lower bound `W0` of `u15w33NS`. -/
lemma u15w33_W0 : u15w33NS.W0 = -4 := by
  unfold NumericalSemigroup.NS.W0
  rw [u15w33_Pleft_card, u15w33_L_card, u15w33_q, u15w33_dq, u15w33_rho]
  decide

/-- The Wilf number of `u15w33NS`. -/
lemma u15w33_W : u15w33NS.W = 1616 := by
  unfold NumericalSemigroup.NS.W
  rw [u15w33_embeddingDim, u15w33_L_card, u15w33_conductor]
  decide

/-- The `u15w33` row is a near-miss with positive Wilf number. -/
lemma u15w33_certificate :
    u15w33NS.alpha 3 = 15 ∧ u15w33NS.alpha 4 = 33 ∧
      u15w33NS.W0 = -4 ∧ 0 < u15w33NS.W := by
  rw [u15w33_alpha_three, u15w33_alpha_four, u15w33_W0, u15w33_W]
  decide

/-- Generators for the `u15w34` clean depth-four semigroup. -/
def u15w34gens : List ℕ := [
    116, 168, 169, 173, 186, 189]

/-- Certified Apéry table for `u15w34`, indexed by residue modulo 116. -/
def u15w34wL : List ℕ := [
    0, 465, 466, 467, 468, 469, 354, 355, 472, 357, 358, 359,
    476, 477, 362, 479, 480, 481, 482, 483, 484, 485, 486, 487,
    372, 489, 490, 375, 492, 493, 378, 495, 496, 497, 498, 499,
    500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511,
    512, 513, 514, 515, 168, 169, 518, 519, 520, 173, 522, 523,
    524, 525, 526, 527, 528, 529, 530, 531, 532, 533, 186, 535,
    536, 189, 538, 539, 540, 541, 542, 543, 544, 545, 546, 547,
    548, 549, 550, 551, 552, 553, 554, 555, 556, 557, 558, 559,
    560, 561, 562, 563, 564, 565, 566, 567, 336, 337, 338, 455,
    456, 341, 342, 459, 460, 461, 346, 463]

/-- Generator-list representations of the below-conductor Apéry entries. -/
def u15w34reps : List (List ℕ) := [
    [],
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
    [168],
    [169],
    [],
    [],
    [],
    [173],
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
    [186],
    [],
    [],
    [189],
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

/-- The Apéry table as a function, with default value zero outside its list. -/
def u15w34w (r : ℕ) : ℕ := u15w34wL.getD r 0

/-- The complete generated-data certificate for `u15w34`. -/
def u15w34Data : Paper8Witnesses.GeneratedData where
  m := 116
  gs := u15w34gens
  C := 452
  wL := u15w34wL
  wF := u15w34w
  reps := u15w34reps
  hm := by norm_num
  h2 := by norm_num
  hgs := by decide
  hmem := by decide
  hC := by norm_num
  hmC := by norm_num
  hcheck := by decide
  hw := by intro r hr; rfl
  hgap := by decide

/-- The actual numerical semigroup underlying `u15w34Data`. -/
abbrev u15w34NS : NS := u15w34Data.NS

/-- Multiplicity of `u15w34NS`. -/
lemma u15w34_mult : u15w34NS.mult = 116 := u15w34Data.mult

/-- Conductor of `u15w34NS`. -/
lemma u15w34_conductor : u15w34NS.conductor = 452 := u15w34Data.conductor

/-- Depth of `u15w34NS`. -/
lemma u15w34_q : u15w34NS.q = 4 := by rw [u15w34Data.q]; decide

/-- The conductor defect `rho` of `u15w34NS`. -/
lemma u15w34_rho : u15w34NS.rho = 12 := by rw [u15w34Data.rho]; decide

/-- Exactly six primitives lie below the conductor. -/
lemma u15w34_Pleft_card : u15w34NS.Pleft.card = 6 := by
  rw [u15w34Data.Pleft_eq (by decide) (by decide)]
  decide

/-- Cardinality of `L` for `u15w34NS`. -/
lemma u15w34_L_card : u15w34NS.L.card = 34 := by
  rw [u15w34Data.L_card]
  decide

/-- Number of decomposable elements in the top interval. -/
lemma u15w34_dq : u15w34NS.dq = 55 := by
  rw [u15w34Data.dq_count]
  decide

/-- The zeroth Apéry level is the singleton zero. -/
lemma u15w34_alpha_zero : u15w34NS.alpha 0 = 1 := by
  rw [AperyCertificate.alpha_eq_table u15w34Data.apery]
  simp only [NumericalSemigroup.NS.inLevel, u15w34_q, u15w34_mult, u15w34_rho]
  decide

/-- The first Apéry level has five elements. -/
lemma u15w34_alpha_one : u15w34NS.alpha 1 = 5 := by
  rw [AperyCertificate.alpha_eq_table u15w34Data.apery]
  simp only [NumericalSemigroup.NS.inLevel, u15w34_q, u15w34_mult, u15w34_rho]
  decide

/-- The second Apéry level is empty in the clean region. -/
lemma u15w34_alpha_two : u15w34NS.alpha 2 = 0 := by
  rw [AperyCertificate.alpha_eq_table u15w34Data.apery]
  simp only [NumericalSemigroup.NS.inLevel, u15w34_q, u15w34_mult, u15w34_rho]
  decide

/-- The third Apéry level has the stated cardinality. -/
lemma u15w34_alpha_three : u15w34NS.alpha 3 = 15 := by
  rw [AperyCertificate.alpha_eq_table u15w34Data.apery]
  simp only [NumericalSemigroup.NS.inLevel, u15w34_q, u15w34_mult, u15w34_rho]
  decide

/-- The top decomposable Apéry count follows from `prop_45` and `dq`. -/
lemma u15w34_alpha_four : u15w34NS.alpha 4 = 34 := by
  have h := (Paper7.prop_45 u15w34NS (by rw [u15w34_q]; decide)).1
  rw [u15w34_q, u15w34_dq] at h
  norm_num [Finset.sum_range_succ, u15w34_alpha_zero, u15w34_alpha_one,
    u15w34_alpha_two, u15w34_alpha_three] at h
  omega

/-- Number of primitive elements in the top interval. -/
lemma u15w34_p_four : u15w34NS.p 4 = 61 := by
  have h := u15w34NS.p_q_add_dq
  rw [u15w34_q, u15w34_dq, u15w34_mult] at h
  omega

/-- Embedding dimension of `u15w34NS`. -/
lemma u15w34_embeddingDim : u15w34NS.embeddingDim = 67 := by
  rw [u15w34NS.embeddingDim_eq_Pleft_add_pq, u15w34_q,
    u15w34_Pleft_card, u15w34_p_four]

/-- The Wilf lower bound `W0` of `u15w34NS`. -/
lemma u15w34_W0 : u15w34NS.W0 = -4 := by
  unfold NumericalSemigroup.NS.W0
  rw [u15w34_Pleft_card, u15w34_L_card, u15w34_q, u15w34_dq, u15w34_rho]
  decide

/-- The Wilf number of `u15w34NS`. -/
lemma u15w34_W : u15w34NS.W = 1826 := by
  unfold NumericalSemigroup.NS.W
  rw [u15w34_embeddingDim, u15w34_L_card, u15w34_conductor]
  decide

/-- The `u15w34` row is a near-miss with positive Wilf number. -/
lemma u15w34_certificate :
    u15w34NS.alpha 3 = 15 ∧ u15w34NS.alpha 4 = 34 ∧
      u15w34NS.W0 = -4 ∧ 0 < u15w34NS.W := by
  rw [u15w34_alpha_three, u15w34_alpha_four, u15w34_W0, u15w34_W]
  decide

/-- Generators for the `u15w35` clean depth-four semigroup. -/
def u15w35gens : List ℕ := [
    144, 215, 224, 235, 238, 239]

/-- Certified Apéry table for `u15w35`, indexed by residue modulo 144. -/
def u15w35wL : List ℕ := [
    0, 577, 578, 579, 580, 581, 582, 439, 584, 585, 586, 587,
    588, 589, 590, 591, 448, 593, 450, 595, 596, 453, 454, 599,
    600, 601, 602, 459, 604, 605, 462, 463, 608, 609, 610, 611,
    612, 613, 470, 615, 616, 473, 474, 619, 476, 477, 478, 623,
    624, 625, 626, 627, 628, 629, 630, 631, 632, 633, 634, 635,
    636, 637, 638, 639, 640, 641, 642, 643, 644, 645, 646, 215,
    648, 649, 650, 651, 652, 653, 654, 655, 224, 657, 658, 659,
    660, 661, 662, 663, 664, 665, 666, 235, 668, 669, 238, 239,
    672, 673, 674, 675, 676, 677, 678, 679, 680, 681, 682, 683,
    684, 685, 686, 687, 688, 689, 690, 691, 692, 693, 694, 695,
    696, 697, 698, 699, 700, 701, 702, 703, 704, 705, 706, 707,
    708, 709, 710, 711, 712, 713, 714, 715, 716, 717, 430, 575]

/-- Generator-list representations of the below-conductor Apéry entries. -/
def u15w35reps : List (List ℕ) := [
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [215, 224],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [224, 224],
    [],
    [215, 235],
    [],
    [],
    [215, 238],
    [215, 239],
    [],
    [],
    [],
    [],
    [224, 235],
    [],
    [],
    [224, 238],
    [224, 239],
    [],
    [],
    [],
    [],
    [],
    [],
    [235, 235],
    [],
    [],
    [235, 238],
    [235, 239],
    [],
    [238, 238],
    [238, 239],
    [239, 239],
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
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [215],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [224],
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
    [235],
    [],
    [],
    [238],
    [239],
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
    [215, 215],
    []]

/-- The Apéry table as a function, with default value zero outside its list. -/
def u15w35w (r : ℕ) : ℕ := u15w35wL.getD r 0

/-- The complete generated-data certificate for `u15w35`. -/
def u15w35Data : Paper8Witnesses.GeneratedData where
  m := 144
  gs := u15w35gens
  C := 574
  wL := u15w35wL
  wF := u15w35w
  reps := u15w35reps
  hm := by norm_num
  h2 := by norm_num
  hgs := by decide
  hmem := by decide
  hC := by norm_num
  hmC := by norm_num
  hcheck := by decide
  hw := by intro r hr; rfl
  hgap := by decide

/-- The actual numerical semigroup underlying `u15w35Data`. -/
abbrev u15w35NS : NS := u15w35Data.NS

/-- Multiplicity of `u15w35NS`. -/
lemma u15w35_mult : u15w35NS.mult = 144 := u15w35Data.mult

/-- Conductor of `u15w35NS`. -/
lemma u15w35_conductor : u15w35NS.conductor = 574 := u15w35Data.conductor

/-- Depth of `u15w35NS`. -/
lemma u15w35_q : u15w35NS.q = 4 := by rw [u15w35Data.q]; decide

/-- The conductor defect `rho` of `u15w35NS`. -/
lemma u15w35_rho : u15w35NS.rho = 2 := by rw [u15w35Data.rho]; decide

/-- Exactly six primitives lie below the conductor. -/
lemma u15w35_Pleft_card : u15w35NS.Pleft.card = 6 := by
  rw [u15w35Data.Pleft_eq (by decide) (by decide)]
  decide

/-- Cardinality of `L` for `u15w35NS`. -/
lemma u15w35_L_card : u15w35NS.L.card = 34 := by
  rw [u15w35Data.L_card]
  decide

/-- Number of decomposable elements in the top interval. -/
lemma u15w35_dq : u15w35NS.dq = 56 := by
  rw [u15w35Data.dq_count]
  decide

/-- The zeroth Apéry level is the singleton zero. -/
lemma u15w35_alpha_zero : u15w35NS.alpha 0 = 1 := by
  rw [AperyCertificate.alpha_eq_table u15w35Data.apery]
  simp only [NumericalSemigroup.NS.inLevel, u15w35_q, u15w35_mult, u15w35_rho]
  decide

/-- The first Apéry level has five elements. -/
lemma u15w35_alpha_one : u15w35NS.alpha 1 = 5 := by
  rw [AperyCertificate.alpha_eq_table u15w35Data.apery]
  simp only [NumericalSemigroup.NS.inLevel, u15w35_q, u15w35_mult, u15w35_rho]
  decide

/-- The second Apéry level is empty in the clean region. -/
lemma u15w35_alpha_two : u15w35NS.alpha 2 = 0 := by
  rw [AperyCertificate.alpha_eq_table u15w35Data.apery]
  simp only [NumericalSemigroup.NS.inLevel, u15w35_q, u15w35_mult, u15w35_rho]
  decide

/-- The third Apéry level has the stated cardinality. -/
lemma u15w35_alpha_three : u15w35NS.alpha 3 = 15 := by
  rw [AperyCertificate.alpha_eq_table u15w35Data.apery]
  simp only [NumericalSemigroup.NS.inLevel, u15w35_q, u15w35_mult, u15w35_rho]
  decide

/-- The top decomposable Apéry count follows from `prop_45` and `dq`. -/
lemma u15w35_alpha_four : u15w35NS.alpha 4 = 35 := by
  have h := (Paper7.prop_45 u15w35NS (by rw [u15w35_q]; decide)).1
  rw [u15w35_q, u15w35_dq] at h
  norm_num [Finset.sum_range_succ, u15w35_alpha_zero, u15w35_alpha_one,
    u15w35_alpha_two, u15w35_alpha_three] at h
  omega

/-- Number of primitive elements in the top interval. -/
lemma u15w35_p_four : u15w35NS.p 4 = 88 := by
  have h := u15w35NS.p_q_add_dq
  rw [u15w35_q, u15w35_dq, u15w35_mult] at h
  omega

/-- Embedding dimension of `u15w35NS`. -/
lemma u15w35_embeddingDim : u15w35NS.embeddingDim = 94 := by
  rw [u15w35NS.embeddingDim_eq_Pleft_add_pq, u15w35_q,
    u15w35_Pleft_card, u15w35_p_four]

/-- The Wilf lower bound `W0` of `u15w35NS`. -/
lemma u15w35_W0 : u15w35NS.W0 = -18 := by
  unfold NumericalSemigroup.NS.W0
  rw [u15w35_Pleft_card, u15w35_L_card, u15w35_q, u15w35_dq, u15w35_rho]
  decide

/-- The Wilf number of `u15w35NS`. -/
lemma u15w35_W : u15w35NS.W = 2622 := by
  unfold NumericalSemigroup.NS.W
  rw [u15w35_embeddingDim, u15w35_L_card, u15w35_conductor]
  decide

/-- The `u15w35` row is a near-miss with positive Wilf number. -/
lemma u15w35_certificate :
    u15w35NS.alpha 3 = 15 ∧ u15w35NS.alpha 4 = 35 ∧
      u15w35NS.W0 = -18 ∧ 0 < u15w35NS.W := by
  rw [u15w35_alpha_three, u15w35_alpha_four, u15w35_W0, u15w35_W]
  decide

/-- All six clean `K=5` near-miss pairs are realized, with `W0<0<W`. -/
theorem cleanK5_all_six_realized :
    (u14w30NS.alpha 3 = 14 ∧ u14w30NS.alpha 4 = 30 ∧
      u14w30NS.W0 = -2 ∧ 0 < u14w30NS.W)
  ∧ (u15w31NS.alpha 3 = 15 ∧ u15w31NS.alpha 4 = 31 ∧
      u15w31NS.W0 = -4 ∧ 0 < u15w31NS.W)
  ∧ (u15w32NS.alpha 3 = 15 ∧ u15w32NS.alpha 4 = 32 ∧
      u15w32NS.W0 = -2 ∧ 0 < u15w32NS.W)
  ∧ (u15w33NS.alpha 3 = 15 ∧ u15w33NS.alpha 4 = 33 ∧
      u15w33NS.W0 = -4 ∧ 0 < u15w33NS.W)
  ∧ (u15w34NS.alpha 3 = 15 ∧ u15w34NS.alpha 4 = 34 ∧
      u15w34NS.W0 = -4 ∧ 0 < u15w34NS.W)
  ∧ (u15w35NS.alpha 3 = 15 ∧ u15w35NS.alpha 4 = 35 ∧
      u15w35NS.W0 = -18 ∧ 0 < u15w35NS.W) := by
  exact ⟨u14w30_certificate, u15w31_certificate, u15w32_certificate, u15w33_certificate, u15w34_certificate, u15w35_certificate⟩


end NumericalSemigroup.Paper10
