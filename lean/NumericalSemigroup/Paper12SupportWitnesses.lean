import NumericalSemigroup.Paper12SupportCore

/-! # Kernel-checked small witnesses for Paper 12 support minima

All Apéry tables are accepted by `AperyCertificate.checkApery` through the
existing `Paper8Witnesses.GeneratedData` interface.  No `native_decide` is used.
-/

open NumericalSemigroup
open NumericalSemigroup.Paper12

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace NumericalSemigroup.Paper12.Support.Witnesses

namespace q9_p21

/-- Apéry table for `[37, 57, 59]` with conductor `318`. -/
def wL : List ℕ := [0, 334, 335, 114, 337, 116, 228, 118, 230, 342, 232, 344, 234, 346, 236, 348, 349, 350, 351, 352, 57, 354, 59, 171, 320, 173, 285, 175, 287, 177, 289, 327, 291, 329, 293, 331, 295]

def reps : List (List ℕ) := [[], [], [], [57, 57], [], [57, 59], [57, 57, 57, 57], [59, 59], [57, 57, 57, 59], [57, 57, 57, 57, 57, 57], [57, 57, 59, 59], [57, 57, 57, 57, 57, 59], [57, 59, 59, 59], [57, 57, 57, 57, 59, 59], [59, 59, 59, 59], [57, 57, 57, 59, 59, 59], [], [57, 57, 59, 59, 59, 59], [], [57, 59, 59, 59, 59, 59], [57], [59, 59, 59, 59, 59, 59], [59], [57, 57, 57], [], [57, 57, 59], [57, 57, 57, 57, 57], [57, 59, 59], [57, 57, 57, 57, 59], [59, 59, 59], [57, 57, 57, 59, 59], [], [57, 57, 59, 59, 59], [], [57, 59, 59, 59, 59], [], [59, 59, 59, 59, 59]]

def data : Paper8Witnesses.GeneratedData where
  m := 37
  gs := [37, 57, 59]
  C := 318
  wL := wL
  wF := fun r => wL.getD r 0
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

def G₁ : Finset ℕ := {37, 57}
def G₂ : Finset ℕ := {59}

lemma Pleft : data.NS.Pleft = G₁ ∪ G₂ := by
  have hP := Paper28.Saturation.Pleft_eq_filter data.NS data.w data.apery
    data.m data.mult data.wL (fun r => rfl)
  rw [hP, data.conductor]
  decide

lemma level_one : ∀ x ∈ G₁, data.NS.inLevel 1 x := by
  intro x hx
  simp [G₁] at hx
  rcases hx with rfl | rfl
  · unfold NS.inLevel
    rw [data.mult, data.rho]
    decide
  · unfold NS.inLevel
    rw [data.mult, data.rho]
    decide

lemma level_two : ∀ x ∈ G₂, data.NS.inLevel 2 x := by
  intro x hx
  simp only [G₂, Finset.mem_singleton] at hx
  subst x
  unfold NS.inLevel
  rw [data.mult, data.rho]
  decide

lemma q : data.NS.q = 9 := by rw [data.q]; decide
lemma rho : data.NS.rho = 15 := by rw [data.rho]; decide
lemma mult : data.NS.mult = 37 := data.mult
lemma conductor : data.NS.conductor = 318 := data.conductor

lemma profile_and_n :
    Support.Profile data.NS 9 2 1 ∧ data.NS.Pleft.card = 3 := by
  have h := Support.profile_of_Pleft_levels_one_two_card q Pleft
    level_one level_two (by norm_num)
  simpa [G₁, G₂] using h

lemma L_card : data.NS.L.card = 79 := by
  rw [data.L_card]
  decide

lemma dq : data.NS.dq = 28 := by
  rw [data.dq_count]
  decide

lemma W0 : data.NS.W0 = 0 := by
  unfold NS.W0
  rw [profile_and_n.2, L_card, q, dq, rho]
  norm_num

theorem witness : Support.Witness 9 3 2 1 (0) :=
  ⟨data.NS, profile_and_n.1, profile_and_n.2, W0⟩

end q9_p21
namespace q9_p12

/-- Apéry table for `[19, 45, 46]` with conductor `166`. -/
def wL : List ℕ := [0, 172, 135, 136, 137, 138, 177, 45, 46, 180, 181, 182, 183, 184, 90, 91, 92, 169, 170]

def reps : List (List ℕ) := [[], [], [45, 45, 45], [45, 45, 46], [45, 46, 46], [46, 46, 46], [], [45], [46], [45, 45, 45, 45], [45, 45, 45, 46], [45, 45, 46, 46], [45, 46, 46, 46], [46, 46, 46, 46], [45, 45], [45, 46], [46, 46], [], []]

def data : Paper8Witnesses.GeneratedData where
  m := 19
  gs := [19, 45, 46]
  C := 166
  wL := wL
  wF := fun r => wL.getD r 0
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

def G₁ : Finset ℕ := {19}
def G₂ : Finset ℕ := {45, 46}

lemma Pleft : data.NS.Pleft = G₁ ∪ G₂ := by
  have hP := Paper28.Saturation.Pleft_eq_filter data.NS data.w data.apery
    data.m data.mult data.wL (fun r => rfl)
  rw [hP, data.conductor]
  decide

lemma level_one : ∀ x ∈ G₁, data.NS.inLevel 1 x := by
  intro x hx
  simp only [G₁, Finset.mem_singleton] at hx
  subst x
  unfold NS.inLevel
  rw [data.mult, data.rho]
  decide

lemma level_two : ∀ x ∈ G₂, data.NS.inLevel 2 x := by
  intro x hx
  simp [G₂] at hx
  rcases hx with rfl | rfl
  · unfold NS.inLevel
    rw [data.mult, data.rho]
    decide
  · unfold NS.inLevel
    rw [data.mult, data.rho]
    decide

lemma q : data.NS.q = 9 := by rw [data.q]; decide
lemma rho : data.NS.rho = 5 := by rw [data.rho]; decide
lemma mult : data.NS.mult = 19 := data.mult
lemma conductor : data.NS.conductor = 166 := data.conductor

lemma profile_and_n :
    Support.Profile data.NS 9 1 2 ∧ data.NS.Pleft.card = 3 := by
  have h := Support.profile_of_Pleft_levels_one_two_card q Pleft
    level_one level_two (by norm_num)
  simpa [G₁, G₂] using h

lemma L_card : data.NS.L.card = 43 := by
  rw [data.L_card]
  decide

lemma dq : data.NS.dq = 15 := by
  rw [data.dq_count]
  decide

lemma W0 : data.NS.W0 = -1 := by
  unfold NS.W0
  rw [profile_and_n.2, L_card, q, dq, rho]
  norm_num

theorem witness : Support.Witness 9 3 1 2 (-1) :=
  ⟨data.NS, profile_and_n.1, profile_and_n.2, W0⟩

end q9_p12
namespace q8_p30

/-- Apéry table for `[34, 60, 61]` with conductor `272`. -/
def wL : List ℕ := [0, 273, 240, 241, 242, 243, 244, 279, 280, 281, 180, 181, 182, 183, 286, 287, 288, 289, 120, 121, 122, 293, 294, 295, 296, 297, 60, 61, 300, 301, 302, 303, 304, 305]

def reps : List (List ℕ) := [[], [], [60, 60, 60, 60], [60, 60, 60, 61], [60, 60, 61, 61], [60, 61, 61, 61], [61, 61, 61, 61], [], [], [], [60, 60, 60], [60, 60, 61], [60, 61, 61], [61, 61, 61], [], [], [], [], [60, 60], [60, 61], [61, 61], [], [], [], [], [], [60], [61], [60, 60, 60, 60, 60], [60, 60, 60, 60, 61], [60, 60, 60, 61, 61], [60, 60, 61, 61, 61], [60, 61, 61, 61, 61], [61, 61, 61, 61, 61]]

def data : Paper8Witnesses.GeneratedData where
  m := 34
  gs := [34, 60, 61]
  C := 272
  wL := wL
  wF := fun r => wL.getD r 0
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

def G₁ : Finset ℕ := {34, 60, 61}
def G₂ : Finset ℕ := {}

lemma Pleft : data.NS.Pleft = G₁ ∪ G₂ := by
  have hP := Paper28.Saturation.Pleft_eq_filter data.NS data.w data.apery
    data.m data.mult data.wL (fun r => rfl)
  rw [hP, data.conductor]
  decide

lemma level_one : ∀ x ∈ G₁, data.NS.inLevel 1 x := by
  intro x hx
  simp [G₁] at hx
  rcases hx with rfl | rfl | rfl
  · unfold NS.inLevel
    rw [data.mult, data.rho]
    decide
  · unfold NS.inLevel
    rw [data.mult, data.rho]
    decide
  · unfold NS.inLevel
    rw [data.mult, data.rho]
    decide

lemma level_two : ∀ x ∈ G₂, data.NS.inLevel 2 x := by
  intro x hx
  simp [G₂] at hx

lemma q : data.NS.q = 8 := by rw [data.q]; decide
lemma rho : data.NS.rho = 0 := by rw [data.rho]; decide
lemma mult : data.NS.mult = 34 := data.mult
lemma conductor : data.NS.conductor = 272 := data.conductor

lemma profile_and_n :
    Support.Profile data.NS 8 3 0 ∧ data.NS.Pleft.card = 3 := by
  have h := Support.profile_of_Pleft_levels_one_two_card q Pleft
    level_one level_two (by norm_num)
  simpa [G₁, G₂] using h

lemma L_card : data.NS.L.card = 54 := by
  rw [data.L_card]
  decide

lemma dq : data.NS.dq = 21 := by
  rw [data.dq_count]
  decide

lemma W0 : data.NS.W0 = -6 := by
  unfold NS.W0
  rw [profile_and_n.2, L_card, q, dq, rho]
  norm_num

theorem witness : Support.Witness 8 3 3 0 (-6) :=
  ⟨data.NS, profile_and_n.1, profile_and_n.2, W0⟩

end q8_p30
namespace q8_p21

/-- Apéry table for `[39, 66, 68]` with conductor `302`. -/
def wL : List ℕ := [0, 313, 314, 198, 316, 200, 318, 202, 320, 204, 322, 323, 324, 325, 326, 132, 328, 134, 330, 136, 332, 333, 334, 335, 336, 337, 338, 66, 340, 68, 264, 304, 266, 306, 268, 308, 270, 310, 272]

def reps : List (List ℕ) := [[], [], [], [66, 66, 66], [], [66, 66, 68], [], [66, 68, 68], [], [68, 68, 68], [], [], [], [], [], [66, 66], [], [66, 68], [66, 66, 66, 66, 66], [68, 68], [66, 66, 66, 66, 68], [], [66, 66, 66, 68, 68], [], [66, 66, 68, 68, 68], [], [66, 68, 68, 68, 68], [66], [68, 68, 68, 68, 68], [68], [66, 66, 66, 66], [], [66, 66, 66, 68], [], [66, 66, 68, 68], [], [66, 68, 68, 68], [], [68, 68, 68, 68]]

def data : Paper8Witnesses.GeneratedData where
  m := 39
  gs := [39, 66, 68]
  C := 302
  wL := wL
  wF := fun r => wL.getD r 0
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

def G₁ : Finset ℕ := {39, 66}
def G₂ : Finset ℕ := {68}

lemma Pleft : data.NS.Pleft = G₁ ∪ G₂ := by
  have hP := Paper28.Saturation.Pleft_eq_filter data.NS data.w data.apery
    data.m data.mult data.wL (fun r => rfl)
  rw [hP, data.conductor]
  decide

lemma level_one : ∀ x ∈ G₁, data.NS.inLevel 1 x := by
  intro x hx
  simp [G₁] at hx
  rcases hx with rfl | rfl
  · unfold NS.inLevel
    rw [data.mult, data.rho]
    decide
  · unfold NS.inLevel
    rw [data.mult, data.rho]
    decide

lemma level_two : ∀ x ∈ G₂, data.NS.inLevel 2 x := by
  intro x hx
  simp only [G₂, Finset.mem_singleton] at hx
  subst x
  unfold NS.inLevel
  rw [data.mult, data.rho]
  decide

lemma q : data.NS.q = 8 := by rw [data.q]; decide
lemma rho : data.NS.rho = 10 := by rw [data.rho]; decide
lemma mult : data.NS.mult = 39 := data.mult
lemma conductor : data.NS.conductor = 302 := data.conductor

lemma profile_and_n :
    Support.Profile data.NS 8 2 1 ∧ data.NS.Pleft.card = 3 := by
  have h := Support.profile_of_Pleft_levels_one_two_card q Pleft
    level_one level_two (by norm_num)
  simpa [G₁, G₂] using h

lemma L_card : data.NS.L.card = 53 := by
  rw [data.L_card]
  decide

lemma dq : data.NS.dq = 21 := by
  rw [data.dq_count]
  decide

lemma W0 : data.NS.W0 = 1 := by
  unfold NS.W0
  rw [profile_and_n.2, L_card, q, dq, rho]
  norm_num

theorem witness : Support.Witness 8 3 2 1 (1) :=
  ⟨data.NS, profile_and_n.1, profile_and_n.2, W0⟩

end q8_p21
namespace q8_p12

/-- Apéry table for `[30, 51, 52]` with conductor `231`. -/
def wL : List ℕ := [0, 241, 242, 153, 154, 155, 156, 247, 248, 249, 250, 251, 102, 103, 104, 255, 256, 257, 258, 259, 260, 51, 52, 233, 204, 205, 206, 207, 208, 239]

def reps : List (List ℕ) := [[], [], [], [51, 51, 51], [51, 51, 52], [51, 52, 52], [52, 52, 52], [], [], [], [], [], [51, 51], [51, 52], [52, 52], [51, 51, 51, 51, 51], [51, 51, 51, 51, 52], [51, 51, 51, 52, 52], [51, 51, 52, 52, 52], [51, 52, 52, 52, 52], [52, 52, 52, 52, 52], [51], [52], [], [51, 51, 51, 51], [51, 51, 51, 52], [51, 51, 52, 52], [51, 52, 52, 52], [52, 52, 52, 52], []]

def data : Paper8Witnesses.GeneratedData where
  m := 30
  gs := [30, 51, 52]
  C := 231
  wL := wL
  wF := fun r => wL.getD r 0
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

def G₁ : Finset ℕ := {30}
def G₂ : Finset ℕ := {51, 52}

lemma Pleft : data.NS.Pleft = G₁ ∪ G₂ := by
  have hP := Paper28.Saturation.Pleft_eq_filter data.NS data.w data.apery
    data.m data.mult data.wL (fun r => rfl)
  rw [hP, data.conductor]
  decide

lemma level_one : ∀ x ∈ G₁, data.NS.inLevel 1 x := by
  intro x hx
  simp only [G₁, Finset.mem_singleton] at hx
  subst x
  unfold NS.inLevel
  rw [data.mult, data.rho]
  decide

lemma level_two : ∀ x ∈ G₂, data.NS.inLevel 2 x := by
  intro x hx
  simp [G₂] at hx
  rcases hx with rfl | rfl
  · unfold NS.inLevel
    rw [data.mult, data.rho]
    decide
  · unfold NS.inLevel
    rw [data.mult, data.rho]
    decide

lemma q : data.NS.q = 8 := by rw [data.q]; decide
lemma rho : data.NS.rho = 9 := by rw [data.rho]; decide
lemma mult : data.NS.mult = 30 := data.mult
lemma conductor : data.NS.conductor = 231 := data.conductor

lemma profile_and_n :
    Support.Profile data.NS 8 1 2 ∧ data.NS.Pleft.card = 3 := by
  have h := Support.profile_of_Pleft_levels_one_two_card q Pleft
    level_one level_two (by norm_num)
  simpa [G₁, G₂] using h

lemma L_card : data.NS.L.card = 52 := by
  rw [data.L_card]
  decide

lemma dq : data.NS.dq = 21 := by
  rw [data.dq_count]
  decide

lemma W0 : data.NS.W0 = -3 := by
  unfold NS.W0
  rw [profile_and_n.2, L_card, q, dq, rho]
  norm_num

theorem witness : Support.Witness 8 3 1 2 (-3) :=
  ⟨data.NS, profile_and_n.1, profile_and_n.2, W0⟩

end q8_p12
namespace q10_p30

/-- Apéry table for `[47, 85, 86]` with conductor `470`. -/
def wL : List ℕ := [0, 471, 425, 426, 427, 428, 429, 430, 478, 479, 480, 340, 341, 342, 343, 344, 486, 487, 488, 489, 255, 256, 257, 258, 494, 495, 496, 497, 498, 170, 171, 172, 502, 503, 504, 505, 506, 507, 85, 86, 510, 511, 512, 513, 514, 515, 516]

def reps : List (List ℕ) := [[], [], [85, 85, 85, 85, 85], [85, 85, 85, 85, 86], [85, 85, 85, 86, 86], [85, 85, 86, 86, 86], [85, 86, 86, 86, 86], [86, 86, 86, 86, 86], [], [], [], [85, 85, 85, 85], [85, 85, 85, 86], [85, 85, 86, 86], [85, 86, 86, 86], [86, 86, 86, 86], [], [], [], [], [85, 85, 85], [85, 85, 86], [85, 86, 86], [86, 86, 86], [], [], [], [], [], [85, 85], [85, 86], [86, 86], [], [], [], [], [], [], [85], [86], [85, 85, 85, 85, 85, 85], [85, 85, 85, 85, 85, 86], [85, 85, 85, 85, 86, 86], [85, 85, 85, 86, 86, 86], [85, 85, 86, 86, 86, 86], [85, 86, 86, 86, 86, 86], [86, 86, 86, 86, 86, 86]]

def data : Paper8Witnesses.GeneratedData where
  m := 47
  gs := [47, 85, 86]
  C := 470
  wL := wL
  wF := fun r => wL.getD r 0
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

def G₁ : Finset ℕ := {47, 85, 86}
def G₂ : Finset ℕ := {}

lemma Pleft : data.NS.Pleft = G₁ ∪ G₂ := by
  have hP := Paper28.Saturation.Pleft_eq_filter data.NS data.w data.apery
    data.m data.mult data.wL (fun r => rfl)
  rw [hP, data.conductor]
  decide

lemma level_one : ∀ x ∈ G₁, data.NS.inLevel 1 x := by
  intro x hx
  simp [G₁] at hx
  rcases hx with rfl | rfl | rfl
  · unfold NS.inLevel
    rw [data.mult, data.rho]
    decide
  · unfold NS.inLevel
    rw [data.mult, data.rho]
    decide
  · unfold NS.inLevel
    rw [data.mult, data.rho]
    decide

lemma level_two : ∀ x ∈ G₂, data.NS.inLevel 2 x := by
  intro x hx
  simp [G₂] at hx

lemma q : data.NS.q = 10 := by rw [data.q]; decide
lemma rho : data.NS.rho = 0 := by rw [data.rho]; decide
lemma mult : data.NS.mult = 47 := data.mult
lemma conductor : data.NS.conductor = 470 := data.conductor

lemma profile_and_n :
    Support.Profile data.NS 10 3 0 ∧ data.NS.Pleft.card = 3 := by
  have h := Support.profile_of_Pleft_levels_one_two_card q Pleft
    level_one level_two (by norm_num)
  simpa [G₁, G₂] using h

lemma L_card : data.NS.L.card = 90 := by
  rw [data.L_card]
  decide

lemma dq : data.NS.dq = 28 := by
  rw [data.dq_count]
  decide

lemma W0 : data.NS.W0 = -10 := by
  unfold NS.W0
  rw [profile_and_n.2, L_card, q, dq, rho]
  norm_num

theorem witness : Support.Witness 10 3 3 0 (-10) :=
  ⟨data.NS, profile_and_n.1, profile_and_n.2, W0⟩

end q10_p30
namespace q10_p21

/-- Apéry table for `[59, 104, 106]` with conductor `578`. -/
def wL : List ℕ := [0, 591, 592, 416, 594, 418, 596, 420, 598, 422, 600, 424, 602, 603, 604, 605, 606, 312, 608, 314, 610, 316, 612, 318, 614, 615, 616, 617, 618, 619, 620, 208, 622, 210, 624, 212, 626, 627, 628, 629, 630, 631, 632, 633, 634, 104, 636, 106, 520, 580, 522, 582, 524, 584, 526, 586, 528, 588, 530]

def reps : List (List ℕ) := [[], [], [], [104, 104, 104, 104], [], [104, 104, 104, 106], [], [104, 104, 106, 106], [], [104, 106, 106, 106], [], [106, 106, 106, 106], [], [], [], [], [], [104, 104, 104], [], [104, 104, 106], [], [104, 106, 106], [], [106, 106, 106], [], [], [], [], [], [], [], [104, 104], [], [104, 106], [104, 104, 104, 104, 104, 104], [106, 106], [104, 104, 104, 104, 104, 106], [], [104, 104, 104, 104, 106, 106], [], [104, 104, 104, 106, 106, 106], [], [104, 104, 106, 106, 106, 106], [], [104, 106, 106, 106, 106, 106], [104], [106, 106, 106, 106, 106, 106], [106], [104, 104, 104, 104, 104], [], [104, 104, 104, 104, 106], [], [104, 104, 104, 106, 106], [], [104, 104, 106, 106, 106], [], [104, 106, 106, 106, 106], [], [106, 106, 106, 106, 106]]

def data : Paper8Witnesses.GeneratedData where
  m := 59
  gs := [59, 104, 106]
  C := 578
  wL := wL
  wF := fun r => wL.getD r 0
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

def G₁ : Finset ℕ := {59, 104}
def G₂ : Finset ℕ := {106}

lemma Pleft : data.NS.Pleft = G₁ ∪ G₂ := by
  have hP := Paper28.Saturation.Pleft_eq_filter data.NS data.w data.apery
    data.m data.mult data.wL (fun r => rfl)
  rw [hP, data.conductor]
  decide

lemma level_one : ∀ x ∈ G₁, data.NS.inLevel 1 x := by
  intro x hx
  simp [G₁] at hx
  rcases hx with rfl | rfl
  · unfold NS.inLevel
    rw [data.mult, data.rho]
    decide
  · unfold NS.inLevel
    rw [data.mult, data.rho]
    decide

lemma level_two : ∀ x ∈ G₂, data.NS.inLevel 2 x := by
  intro x hx
  simp only [G₂, Finset.mem_singleton] at hx
  subst x
  unfold NS.inLevel
  rw [data.mult, data.rho]
  decide

lemma q : data.NS.q = 10 := by rw [data.q]; decide
lemma rho : data.NS.rho = 12 := by rw [data.rho]; decide
lemma mult : data.NS.mult = 59 := data.mult
lemma conductor : data.NS.conductor = 578 := data.conductor

lemma profile_and_n :
    Support.Profile data.NS 10 2 1 ∧ data.NS.Pleft.card = 3 := by
  have h := Support.profile_of_Pleft_levels_one_two_card q Pleft
    level_one level_two (by norm_num)
  simpa [G₁, G₂] using h

lemma L_card : data.NS.L.card = 89 := by
  rw [data.L_card]
  decide

lemma dq : data.NS.dq = 28 := by
  rw [data.dq_count]
  decide

lemma W0 : data.NS.W0 = -1 := by
  unfold NS.W0
  rw [profile_and_n.2, L_card, q, dq, rho]
  norm_num

theorem witness : Support.Witness 10 3 2 1 (-1) :=
  ⟨data.NS, profile_and_n.1, profile_and_n.2, W0⟩

end q10_p21
namespace q10_p12

/-- Apéry table for `[43, 76, 77]` with conductor `420`. -/
def wL : List ℕ := [0, 431, 432, 304, 305, 306, 307, 308, 438, 439, 440, 441, 442, 228, 229, 230, 231, 447, 448, 449, 450, 451, 452, 152, 153, 154, 456, 457, 458, 459, 460, 461, 462, 76, 77, 422, 380, 381, 382, 383, 384, 385, 429]

def reps : List (List ℕ) := [[], [], [], [76, 76, 76, 76], [76, 76, 76, 77], [76, 76, 77, 77], [76, 77, 77, 77], [77, 77, 77, 77], [], [], [], [], [], [76, 76, 76], [76, 76, 77], [76, 77, 77], [77, 77, 77], [], [], [], [], [], [], [76, 76], [76, 77], [77, 77], [76, 76, 76, 76, 76, 76], [76, 76, 76, 76, 76, 77], [76, 76, 76, 76, 77, 77], [76, 76, 76, 77, 77, 77], [76, 76, 77, 77, 77, 77], [76, 77, 77, 77, 77, 77], [77, 77, 77, 77, 77, 77], [76], [77], [], [76, 76, 76, 76, 76], [76, 76, 76, 76, 77], [76, 76, 76, 77, 77], [76, 76, 77, 77, 77], [76, 77, 77, 77, 77], [77, 77, 77, 77, 77], []]

def data : Paper8Witnesses.GeneratedData where
  m := 43
  gs := [43, 76, 77]
  C := 420
  wL := wL
  wF := fun r => wL.getD r 0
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

def G₁ : Finset ℕ := {43}
def G₂ : Finset ℕ := {76, 77}

lemma Pleft : data.NS.Pleft = G₁ ∪ G₂ := by
  have hP := Paper28.Saturation.Pleft_eq_filter data.NS data.w data.apery
    data.m data.mult data.wL (fun r => rfl)
  rw [hP, data.conductor]
  decide

lemma level_one : ∀ x ∈ G₁, data.NS.inLevel 1 x := by
  intro x hx
  simp only [G₁, Finset.mem_singleton] at hx
  subst x
  unfold NS.inLevel
  rw [data.mult, data.rho]
  decide

lemma level_two : ∀ x ∈ G₂, data.NS.inLevel 2 x := by
  intro x hx
  simp [G₂] at hx
  rcases hx with rfl | rfl
  · unfold NS.inLevel
    rw [data.mult, data.rho]
    decide
  · unfold NS.inLevel
    rw [data.mult, data.rho]
    decide

lemma q : data.NS.q = 10 := by rw [data.q]; decide
lemma rho : data.NS.rho = 10 := by rw [data.rho]; decide
lemma mult : data.NS.mult = 43 := data.mult
lemma conductor : data.NS.conductor = 420 := data.conductor

lemma profile_and_n :
    Support.Profile data.NS 10 1 2 ∧ data.NS.Pleft.card = 3 := by
  have h := Support.profile_of_Pleft_levels_one_two_card q Pleft
    level_one level_two (by norm_num)
  simpa [G₁, G₂] using h

lemma L_card : data.NS.L.card = 88 := by
  rw [data.L_card]
  decide

lemma dq : data.NS.dq = 28 := by
  rw [data.dq_count]
  decide

lemma W0 : data.NS.W0 = -6 := by
  unfold NS.W0
  rw [profile_and_n.2, L_card, q, dq, rho]
  norm_num

theorem witness : Support.Witness 10 3 1 2 (-6) :=
  ⟨data.NS, profile_and_n.1, profile_and_n.2, W0⟩

end q10_p12
namespace q4_p22

/-- Apéry table for `[20, 33, 48, 49]` with conductor `80`. -/
def wL : List ℕ := [0, 81, 82, 83, 84, 85, 66, 87, 48, 49, 90, 91, 92, 33, 94, 95, 96, 97, 98, 99]

def reps : List (List ℕ) := [[], [33, 48], [33, 49], [], [], [], [33, 33], [], [48], [49], [], [], [], [33], [], [], [48, 48], [48, 49], [49, 49], [33, 33, 33]]

def data : Paper8Witnesses.GeneratedData where
  m := 20
  gs := [20, 33, 48, 49]
  C := 80
  wL := wL
  wF := fun r => wL.getD r 0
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

def G₁ : Finset ℕ := {20, 33}
def G₂ : Finset ℕ := {48, 49}

lemma Pleft : data.NS.Pleft = G₁ ∪ G₂ := by
  have hP := Paper28.Saturation.Pleft_eq_filter data.NS data.w data.apery
    data.m data.mult data.wL (fun r => rfl)
  rw [hP, data.conductor]
  decide

lemma level_one : ∀ x ∈ G₁, data.NS.inLevel 1 x := by
  intro x hx
  simp [G₁] at hx
  rcases hx with rfl | rfl
  · unfold NS.inLevel
    rw [data.mult, data.rho]
    decide
  · unfold NS.inLevel
    rw [data.mult, data.rho]
    decide

lemma level_two : ∀ x ∈ G₂, data.NS.inLevel 2 x := by
  intro x hx
  simp [G₂] at hx
  rcases hx with rfl | rfl
  · unfold NS.inLevel
    rw [data.mult, data.rho]
    decide
  · unfold NS.inLevel
    rw [data.mult, data.rho]
    decide

lemma q : data.NS.q = 4 := by rw [data.q]; decide
lemma rho : data.NS.rho = 0 := by rw [data.rho]; decide
lemma mult : data.NS.mult = 20 := data.mult
lemma conductor : data.NS.conductor = 80 := data.conductor

lemma profile_and_n :
    Support.Profile data.NS 4 2 2 ∧ data.NS.Pleft.card = 4 := by
  have h := Support.profile_of_Pleft_levels_one_two_card q Pleft
    level_one level_two (by norm_num)
  simpa [G₁, G₂] using h

lemma L_card : data.NS.L.card = 12 := by
  rw [data.L_card]
  decide

lemma dq : data.NS.dq = 11 := by
  rw [data.dq_count]
  decide

lemma W0 : data.NS.W0 = 4 := by
  unfold NS.W0
  rw [profile_and_n.2, L_card, q, dq, rho]
  norm_num

theorem witness : Support.Witness 4 4 2 2 (4) :=
  ⟨data.NS, profile_and_n.1, profile_and_n.2, W0⟩

end q4_p22
namespace q4_p13

/-- Apéry table for `[13, 27, 30, 32]` with conductor `52`. -/
def wL : List ℕ := [0, 27, 54, 55, 30, 57, 32, 59, 60, 61, 62, 63, 64]

def reps : List (List ℕ) := [[], [27], [27, 27], [], [30], [27, 30], [32], [27, 32], [30, 30], [], [30, 32], [], [32, 32]]

def data : Paper8Witnesses.GeneratedData where
  m := 13
  gs := [13, 27, 30, 32]
  C := 52
  wL := wL
  wF := fun r => wL.getD r 0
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

def G₁ : Finset ℕ := {13}
def G₂ : Finset ℕ := {27, 30, 32}

lemma Pleft : data.NS.Pleft = G₁ ∪ G₂ := by
  have hP := Paper28.Saturation.Pleft_eq_filter data.NS data.w data.apery
    data.m data.mult data.wL (fun r => rfl)
  rw [hP, data.conductor]
  decide

lemma level_one : ∀ x ∈ G₁, data.NS.inLevel 1 x := by
  intro x hx
  simp only [G₁, Finset.mem_singleton] at hx
  subst x
  unfold NS.inLevel
  rw [data.mult, data.rho]
  decide

lemma level_two : ∀ x ∈ G₂, data.NS.inLevel 2 x := by
  intro x hx
  simp [G₂] at hx
  rcases hx with rfl | rfl | rfl
  · unfold NS.inLevel
    rw [data.mult, data.rho]
    decide
  · unfold NS.inLevel
    rw [data.mult, data.rho]
    decide
  · unfold NS.inLevel
    rw [data.mult, data.rho]
    decide

lemma q : data.NS.q = 4 := by rw [data.q]; decide
lemma rho : data.NS.rho = 0 := by rw [data.rho]; decide
lemma mult : data.NS.mult = 13 := data.mult
lemma conductor : data.NS.conductor = 52 := data.conductor

lemma profile_and_n :
    Support.Profile data.NS 4 1 3 ∧ data.NS.Pleft.card = 4 := by
  have h := Support.profile_of_Pleft_levels_one_two_card q Pleft
    level_one level_two (by norm_num)
  simpa [G₁, G₂] using h

lemma L_card : data.NS.L.card = 10 := by
  rw [data.L_card]
  decide

lemma dq : data.NS.dq = 10 := by
  rw [data.dq_count]
  decide

lemma W0 : data.NS.W0 = 0 := by
  unfold NS.W0
  rw [profile_and_n.2, L_card, q, dq, rho]
  norm_num

theorem witness : Support.Witness 4 4 1 3 (0) :=
  ⟨data.NS, profile_and_n.1, profile_and_n.2, W0⟩

end q4_p13
namespace q4_p31

/-- Apéry table for `[19, 30, 31, 47]` with conductor `76`. -/
def wL : List ℕ := [0, 77, 78, 60, 61, 62, 82, 83, 84, 47, 86, 30, 31, 89, 90, 91, 92, 93, 94]

def reps : List (List ℕ) := [[], [30, 47], [31, 47], [30, 30], [30, 31], [31, 31], [], [], [], [47], [], [30], [31], [], [30, 30, 30], [30, 30, 31], [30, 31, 31], [31, 31, 31], [47, 47]]

def data : Paper8Witnesses.GeneratedData where
  m := 19
  gs := [19, 30, 31, 47]
  C := 76
  wL := wL
  wF := fun r => wL.getD r 0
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

def G₁ : Finset ℕ := {19, 30, 31}
def G₂ : Finset ℕ := {47}

lemma Pleft : data.NS.Pleft = G₁ ∪ G₂ := by
  have hP := Paper28.Saturation.Pleft_eq_filter data.NS data.w data.apery
    data.m data.mult data.wL (fun r => rfl)
  rw [hP, data.conductor]
  decide

lemma level_one : ∀ x ∈ G₁, data.NS.inLevel 1 x := by
  intro x hx
  simp [G₁] at hx
  rcases hx with rfl | rfl | rfl
  · unfold NS.inLevel
    rw [data.mult, data.rho]
    decide
  · unfold NS.inLevel
    rw [data.mult, data.rho]
    decide
  · unfold NS.inLevel
    rw [data.mult, data.rho]
    decide

lemma level_two : ∀ x ∈ G₂, data.NS.inLevel 2 x := by
  intro x hx
  simp only [G₂, Finset.mem_singleton] at hx
  subst x
  unfold NS.inLevel
  rw [data.mult, data.rho]
  decide

lemma q : data.NS.q = 4 := by rw [data.q]; decide
lemma rho : data.NS.rho = 0 := by rw [data.rho]; decide
lemma mult : data.NS.mult = 19 := data.mult
lemma conductor : data.NS.conductor = 76 := data.conductor

lemma profile_and_n :
    Support.Profile data.NS 4 3 1 ∧ data.NS.Pleft.card = 4 := by
  have h := Support.profile_of_Pleft_levels_one_two_card q Pleft
    level_one level_two (by norm_num)
  simpa [G₁, G₂] using h

lemma L_card : data.NS.L.card = 15 := by
  rw [data.L_card]
  decide

lemma dq : data.NS.dq = 14 := by
  rw [data.dq_count]
  decide

lemma W0 : data.NS.W0 = 4 := by
  unfold NS.W0
  rw [profile_and_n.2, L_card, q, dq, rho]
  norm_num

theorem witness : Support.Witness 4 4 3 1 (4) :=
  ⟨data.NS, profile_and_n.1, profile_and_n.2, W0⟩

end q4_p31
namespace farey_q4n2

/-- Apéry table for `[5, 12]` with conductor `20`. -/
def wL : List ℕ := [0, 21, 12, 23, 24]

def reps : List (List ℕ) := [[], [], [12], [], [12, 12]]

def data : Paper8Witnesses.GeneratedData where
  m := 5
  gs := [5, 12]
  C := 20
  wL := wL
  wF := fun r => wL.getD r 0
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

def G₁ : Finset ℕ := {5}
def G₂ : Finset ℕ := {12}

lemma Pleft : data.NS.Pleft = G₁ ∪ G₂ := by
  have hP := Paper28.Saturation.Pleft_eq_filter data.NS data.w data.apery
    data.m data.mult data.wL (fun r => rfl)
  rw [hP, data.conductor]
  decide

lemma level_one : ∀ x ∈ G₁, data.NS.inLevel 1 x := by
  intro x hx
  simp only [G₁, Finset.mem_singleton] at hx
  subst x
  unfold NS.inLevel
  rw [data.mult, data.rho]
  decide

lemma level_two : ∀ x ∈ G₂, data.NS.inLevel 2 x := by
  intro x hx
  simp only [G₂, Finset.mem_singleton] at hx
  subst x
  unfold NS.inLevel
  rw [data.mult, data.rho]
  decide

lemma q : data.NS.q = 4 := by rw [data.q]; decide
lemma rho : data.NS.rho = 0 := by rw [data.rho]; decide
lemma mult : data.NS.mult = 5 := data.mult
lemma conductor : data.NS.conductor = 20 := data.conductor

lemma profile_and_n :
    Support.Profile data.NS 4 1 1 ∧ data.NS.Pleft.card = 2 := by
  have h := Support.profile_of_Pleft_levels_one_two_card q Pleft
    level_one level_two (by norm_num)
  simpa [G₁, G₂] using h

lemma L_card : data.NS.L.card = 6 := by
  rw [data.L_card]
  decide

lemma dq : data.NS.dq = 3 := by
  rw [data.dq_count]
  decide

lemma W0 : data.NS.W0 = 0 := by
  unfold NS.W0
  rw [profile_and_n.2, L_card, q, dq, rho]
  norm_num

theorem witness : Support.Witness 4 2 1 1 (0) :=
  ⟨data.NS, profile_and_n.1, profile_and_n.2, W0⟩

end farey_q4n2

end NumericalSemigroup.Paper12.Support.Witnesses
