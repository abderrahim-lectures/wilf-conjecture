import NumericalSemigroup.Basic

/-!
# Paper 16: the cycle-rank counterexample

Edges are stored as canonical ordered pairs `(x,y)` with `x ≤ y`; thus a loop
is exactly an edge `(x,x)`.  This avoids quotient computations with `Sym2`.
-/

namespace NumericalSemigroup.NS.Paper16

/-- The carrier of the semigroup in `prop:cyclerefuted`. -/
def cycleCarrier : Set ℕ := {n | n = 0 ∨ (11 ≤ n ∧ n ≤ 18) ∨ 22 ≤ n}

/-- `S = {0} ∪ [11,18] ∪ [22,∞)`. -/
def cycleNS : NS where
  carrier := cycleCarrier
  zero_mem := by simp [cycleCarrier]
  add_mem := by
    intro a b ha hb
    change a = 0 ∨ (11 ≤ a ∧ a ≤ 18) ∨ 22 ≤ a at ha
    change b = 0 ∨ (11 ≤ b ∧ b ≤ 18) ∨ 22 ≤ b at hb
    change a + b = 0 ∨ (11 ≤ a + b ∧ a + b ≤ 18) ∨ 22 ≤ a + b
    omega
  finite_compl := by
    apply (Set.finite_Iic 21).subset
    intro n hn
    change n ∉ cycleCarrier at hn
    change ¬(n = 0 ∨ (11 ≤ n ∧ n ≤ 18) ∨ 22 ≤ n) at hn
    change n ≤ 21
    omega
  exists_gap := by
    refine ⟨1, ?_⟩
    change ¬(1 = 0 ∨ (11 ≤ 1 ∧ 1 ≤ 18) ∨ 22 ≤ 1)
    norm_num

theorem cycleNS_mem {x : ℕ} :
    x ∈ cycleNS ↔ x = 0 ∨ (11 ≤ x ∧ x ≤ 18) ∨ 22 ≤ x := Iff.rfl

theorem cycleNS_mult : cycleNS.mult = 11 := by
  apply le_antisymm
  · apply cycleNS.mult_le
    · exact cycleNS_mem.2 (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
    · norm_num
  · have hm := cycleNS.mult_mem
    have hp := cycleNS.mult_pos
    rw [cycleNS_mem] at hm
    omega

/-- The Apéry set is `{0,12,13,14,15,16,17,18,30,31,32}`. -/
theorem cycleNS_mem_apery {x : ℕ} :
    x ∈ cycleNS.apery ↔ x = 0 ∨ (12 ≤ x ∧ x ≤ 18) ∨ (30 ≤ x ∧ x ≤ 32) := by
  simp only [NS.mem_apery, NS.IsApery, cycleNS_mult]
  constructor
  · rintro ⟨hx, hxA⟩
    rw [cycleNS_mem] at hx
    by_cases hlt : x < 11
    · omega
    · have hnot := hxA.resolve_left hlt
      change ¬(x - 11 = 0 ∨ (11 ≤ x - 11 ∧ x - 11 ≤ 18) ∨ 22 ≤ x - 11) at hnot
      omega
  · intro hx
    have hxS : x ∈ cycleNS := by
      rw [cycleNS_mem]
      omega
    refine ⟨hxS, ?_⟩
    by_cases hlt : x < 11
    · exact Or.inl hlt
    · refine Or.inr ?_
      change ¬(x - 11 = 0 ∨ (11 ≤ x - 11 ∧ x - 11 ≤ 18) ∨ 22 ≤ x - 11)
      omega

theorem cycleNS_isPrimitive_iff {x : ℕ} :
    cycleNS.IsPrimitive x ↔ 11 ≤ x ∧ x ≤ 18 := by
  constructor
  · intro h
    have hx := h.1
    rw [cycleNS_mem] at hx
    have hxpos := h.2.1
    by_cases hx18 : x ≤ 18
    · exact ⟨by omega, hx18⟩
    · exfalso
      have hx22 : 22 ≤ x := by omega
      by_cases h29 : x ≤ 29
      · apply h.2.2 11 (x - 11)
        · rw [cycleNS_mem]; norm_num
        · rw [cycleNS_mem]; omega
        · norm_num
        · omega
        · omega
      · by_cases h33 : 33 ≤ x
        · apply h.2.2 11 (x - 11)
          · rw [cycleNS_mem]; norm_num
          · rw [cycleNS_mem]; omega
          · norm_num
          · omega
          · omega
        · have hx30 : 30 ≤ x := by omega
          have hx32 : x ≤ 32 := by omega
          interval_cases x
          · exact h.2.2 12 18 (by rw [cycleNS_mem]; norm_num)
              (by rw [cycleNS_mem]; norm_num) (by norm_num) (by norm_num) (by norm_num)
          · exact h.2.2 13 18 (by rw [cycleNS_mem]; norm_num)
              (by rw [cycleNS_mem]; norm_num) (by norm_num) (by norm_num) (by norm_num)
          · exact h.2.2 14 18 (by rw [cycleNS_mem]; norm_num)
              (by rw [cycleNS_mem]; norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rintro ⟨hx11, hx18⟩
    have hxS : x ∈ cycleNS := by rw [cycleNS_mem]; omega
    refine ⟨hxS, by omega, ?_⟩
    intro y z hy hz hypos hzpos
    rw [cycleNS_mem] at hy hz
    intro heq
    have hy11 : 11 ≤ y := by omega
    have hz11 : 11 ≤ z := by omega
    omega

theorem cycleNS_primitives :
    cycleNS.primitives = {11, 12, 13, 14, 15, 16, 17, 18} := by
  ext x
  rw [NS.mem_primitives, cycleNS_isPrimitive_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

theorem cycleNS_embeddingDim : cycleNS.embeddingDim = 8 := by
  rw [NS.embeddingDim, cycleNS_primitives]
  decide

/-- Membership in `Q(S)`. -/
theorem cycleNS_mem_Q {x : ℕ} :
    x ∈ cycleNS.apery.erase 0 ↔ (12 ≤ x ∧ x ≤ 18) ∨ (30 ≤ x ∧ x ≤ 32) := by
  simp only [Finset.mem_erase, cycleNS_mem_apery]
  omega

theorem cycleNS_Q : cycleNS.apery.erase 0 =
    {12, 13, 14, 15, 16, 17, 18, 30, 31, 32} := by
  ext x
  rw [cycleNS_mem_Q]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

/-- Canonical edges of the loopy Eliahou graph. -/
noncomputable def eliahouEdges (S : NS) : Finset (ℕ × ℕ) :=
  ((S.apery.erase 0) ×ˢ (S.apery.erase 0)).filter fun p =>
    p.1 ≤ p.2 ∧ p.1 + p.2 ∈ S.apery.erase 0

/-- Endvertices of the Eliahou graph. -/
noncomputable def eliahouVertices (S : NS) : Finset ℕ :=
  (eliahouEdges S).image Prod.fst ∪ (eliahouEdges S).image Prod.snd

/-- The ten canonical edges: two loops and eight true edges. -/
theorem cycleNS_eliahouEdges : eliahouEdges cycleNS =
    {(12, 18), (13, 17), (14, 16), (13, 18), (14, 17),
     (15, 16), (14, 18), (15, 17), (15, 15), (16, 16)} := by
  rw [eliahouEdges, cycleNS_Q]
  decide

theorem cycleNS_eliahouVertices :
    eliahouVertices cycleNS = {12, 13, 14, 15, 16, 17, 18} := by
  rw [eliahouVertices, cycleNS_eliahouEdges]
  decide

/-- Loops in a canonical edge set. -/
noncomputable def loops (S : NS) : Finset (ℕ × ℕ) :=
  (eliahouEdges S).filter fun p => p.1 = p.2

/-- Non-loop edges in a canonical edge set. -/
noncomputable def trueEdges (S : NS) : Finset (ℕ × ℕ) :=
  (eliahouEdges S).filter fun p => p.1 ≠ p.2

theorem cycleNS_edges_card : (eliahouEdges cycleNS).card = 10 := by
  rw [cycleNS_eliahouEdges]
  decide

theorem cycleNS_vertices_card : (eliahouVertices cycleNS).card = 7 := by
  rw [cycleNS_eliahouVertices]
  decide

theorem cycleNS_loops_card : (loops cycleNS).card = 2 := by
  rw [loops, cycleNS_eliahouEdges]
  decide

theorem cycleNS_trueEdges_card : (trueEdges cycleNS).card = 8 := by
  rw [trueEdges, cycleNS_eliahouEdges]
  decide

/-- Symmetric adjacency of the canonical edge set. -/
def Adjacent (E : Finset (ℕ × ℕ)) (x y : ℕ) : Prop :=
  (x, y) ∈ E ∨ (y, x) ∈ E

/-- Reachability, used to certify that the unique component is the whole graph. -/
inductive Reach (E : Finset (ℕ × ℕ)) : ℕ → ℕ → Prop where
  | refl (x : ℕ) : Reach E x x
  | tail {x y z : ℕ} : Reach E x y → Adjacent E y z → Reach E x z

/-- Connectedness of a finite loopy graph with its specified vertex set. -/
def GraphConnected (S : NS) : Prop :=
  ∃ r ∈ eliahouVertices S, ∀ v ∈ eliahouVertices S, Reach (eliahouEdges S) r v

theorem cycleNS_connected : GraphConnected cycleNS := by
  rw [GraphConnected, cycleNS_eliahouVertices]
  refine ⟨12, by decide, ?_⟩
  intro v hv
  have h18 : Reach (eliahouEdges cycleNS) 12 18 :=
    Reach.tail (Reach.refl 12) (by
      rw [Adjacent, cycleNS_eliahouEdges]
      decide)
  have h13 : Reach (eliahouEdges cycleNS) 12 13 :=
    Reach.tail h18 (by rw [Adjacent, cycleNS_eliahouEdges]; decide)
  have h14 : Reach (eliahouEdges cycleNS) 12 14 :=
    Reach.tail h18 (by rw [Adjacent, cycleNS_eliahouEdges]; decide)
  have h16 : Reach (eliahouEdges cycleNS) 12 16 :=
    Reach.tail h14 (by rw [Adjacent, cycleNS_eliahouEdges]; decide)
  have h15 : Reach (eliahouEdges cycleNS) 12 15 :=
    Reach.tail h16 (by rw [Adjacent, cycleNS_eliahouEdges]; decide)
  have h17 : Reach (eliahouEdges cycleNS) 12 17 :=
    Reach.tail h13 (by rw [Adjacent, cycleNS_eliahouEdges]; decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Reach.refl 12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
  · exact h18

/-- Paper 16, `prop:cyclerefuted`, with all finite graph data verified. -/
theorem cyclerefuted :
    cycleNS.mult = 11 ∧ cycleNS.embeddingDim = 8 ∧
      (eliahouVertices cycleNS).card = 7 ∧ (eliahouEdges cycleNS).card = 10 ∧
      (loops cycleNS).card = 2 ∧ (trueEdges cycleNS).card = 8 ∧
      GraphConnected cycleNS ∧
      (10 : ℤ) - 7 + 1 > (11 : ℤ) - 8 := by
  exact ⟨cycleNS_mult, cycleNS_embeddingDim, cycleNS_vertices_card,
    cycleNS_edges_card, cycleNS_loops_card, cycleNS_trueEdges_card,
    cycleNS_connected, by norm_num⟩

end NumericalSemigroup.NS.Paper16
