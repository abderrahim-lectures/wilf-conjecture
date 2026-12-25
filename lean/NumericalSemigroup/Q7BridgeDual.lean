import NumericalSemigroup.Q7BridgeBounds

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option linter.unusedVariables false

open scoped BigOperators
open NumericalSemigroup

namespace Q7Bridge

open GeneralProfilesD7

/-! ## Origin specifications for raw states and type entries -/

lemma rawOrigin_spec (S : NS) (n : Nat)
    (hsum : S.p 1 + S.p 2 + S.p 3 + S.p 4 + S.p 5 = n) (hn : n ≤ 7)
    {τ : Paper5Q7Sound2.TypeIdx} {raw : Nat × Nat × Nat × Nat}
    (hmem : (τ, raw) ∈ rawOrigin (profileP S)) :
    raw = (Paper5Q7Sound2.rOf τ, Paper5Q7Sound2.sumLev τ,
      Paper5Q7Sound2.n1Of τ, Paper5Q7Sound2.capOf S τ) ∧
      Paper5Q7Sound2.capOf S τ ≠ 0 := by
  rw [mem_rawOrigin_iff] at hmem
  rcases hmem with ⟨t, ht, htau, hraw⟩
  have ht_eq : t = tupleOfTau τ := by
    have htau' : tauOfTuple t = tauOfTuple (tupleOfTau τ) := by
      rw [htau, tauOfTuple_tupleOfTau]
    exact tauOfTuple_inj_on_countVecs5 ht (tupleOfTau_mem_countVecs5 τ) htau'
  subst ht_eq
  have hcapEq := capProd_tupleOfTau S τ n hsum hn
  have hraw' := hraw
  unfold rawOfTuple at hraw'
  dsimp only at hraw'
  simp only [tupleOfTau] at hraw'
  have hcapne : capFactor (bCount (profileP S) 1) (Paper5Q7Sound2.cnt τ 0) *
      capFactor (bCount (profileP S) 2) (Paper5Q7Sound2.cnt τ 1) *
      capFactor (bCount (profileP S) 3) (Paper5Q7Sound2.cnt τ 2) *
      capFactor (bCount (profileP S) 4) (Paper5Q7Sound2.cnt τ 3) *
      capFactor (bCount (profileP S) 5) (Paper5Q7Sound2.cnt τ 4) ≠ 0 := by
    intro h0
    simp [h0] at hraw'
  have hcap0 : Paper5Q7Sound2.capOf S τ ≠ 0 := by
    intro h0
    exact hcapne (by rw [hcapEq, h0])
  have hspec := rawOfTuple_tupleOfTau S τ n hsum hn hcap0
  rw [hspec] at hraw
  injection hraw with hraw'
  exact ⟨hraw'.symm, hcap0⟩

lemma tupleOfTau_mem_rawOrigin (S : NS) (n : Nat)
    (hsum : S.p 1 + S.p 2 + S.p 3 + S.p 4 + S.p 5 = n) (hn : n ≤ 7)
    (τ : Paper5Q7Sound2.TypeIdx) (hcap0 : Paper5Q7Sound2.capOf S τ ≠ 0) :
    (τ, (Paper5Q7Sound2.rOf τ, Paper5Q7Sound2.sumLev τ,
      Paper5Q7Sound2.n1Of τ, Paper5Q7Sound2.capOf S τ)) ∈ rawOrigin (profileP S) := by
  rw [mem_rawOrigin_iff]
  refine ⟨tupleOfTau τ, tupleOfTau_mem_countVecs5 τ, tauOfTuple_tupleOfTau τ, ?_⟩
  exact rawOfTuple_tupleOfTau S τ n hsum hn hcap0

lemma typesOrigin_mem_of_tau (S : NS) (n : Nat)
    (hsum : S.p 1 + S.p 2 + S.p 3 + S.p 4 + S.p 5 = n) (hn : n ≤ 7)
    {i : Nat} (hi : i < 24) {τ : Paper5Q7Sound2.TypeIdx}
    (hcap0 : Paper5Q7Sound2.capOf S τ ≠ 0)
    (hsurv : rawLo (cellAt i) (Paper5Q7Sound2.rOf τ, Paper5Q7Sound2.sumLev τ,
        Paper5Q7Sound2.n1Of τ, Paper5Q7Sound2.capOf S τ) ≤
      rawHi (cellAt i) (Paper5Q7Sound2.rOf τ, Paper5Q7Sound2.sumLev τ,
        Paper5Q7Sound2.n1Of τ, Paper5Q7Sound2.capOf S τ)) :
    (τ, rawTypeInfo (cellAt i) (Paper5Q7Sound2.rOf τ, Paper5Q7Sound2.sumLev τ,
        Paper5Q7Sound2.n1Of τ, Paper5Q7Sound2.capOf S τ)) ∈
      typesOrigin (profileP S) (cellAt i) := by
  unfold typesOrigin
  apply typesOriginFromRaw_mem_of_mem
  · exact tupleOfTau_mem_rawOrigin S n hsum hn τ hcap0
  · exact hsurv

lemma typesOrigin_mem_fields (S : NS) (n : Nat)
    (hsum : S.p 1 + S.p 2 + S.p 3 + S.p 4 + S.p 5 = n) (hn : n ≤ 7)
    {i : Nat} (hi : i < 24)
    {q : Paper5Q7Sound2.TypeIdx × TypeInfo}
    (hq : q ∈ typesOrigin (profileP S) (cellAt i)) :
    q.2.r = Paper5Q7Sound2.rOf q.1 ∧
    q.2.lo = Paper5Q7Sound2.loOf (semCellAt i) q.1 ∧
    q.2.hi = Paper5Q7Sound2.hiOf (semCellAt i) q.1 ∧
    q.2.cap = Paper5Q7Sound2.capOf S q.1 := by
  classical
  rcases q with ⟨τ, info⟩
  have hrec : ∀ (L : List (Paper5Q7Sound2.TypeIdx × (Nat × Nat × Nat × Nat))),
      (τ, info) ∈ typesOriginFromRaw (cellAt i) L →
      ∃ (τ0 : Paper5Q7Sound2.TypeIdx) (raw0 : Nat × Nat × Nat × Nat),
        (τ0, raw0) ∈ L ∧ (τ, info) = (τ0, rawTypeInfo (cellAt i) raw0) := by
    intro L
    induction L with
    | nil => intro h; simp [typesOriginFromRaw] at h
    | cons p rest ih =>
        intro h
        unfold typesOriginFromRaw at h
        by_cases hp : rawLo (cellAt i) p.2 ≤ rawHi (cellAt i) p.2
        · rw [if_pos hp] at h
          rw [List.mem_cons] at h
          rcases h with h | h
          · exact ⟨p.1, p.2, List.mem_cons_self, h⟩
          · rcases ih h with ⟨τ0, raw0, hm, hq⟩
            exact ⟨τ0, raw0, List.mem_cons_of_mem _ hm, hq⟩
        · rw [if_neg hp] at h
          rcases ih h with ⟨τ0, raw0, hm, hq⟩
          exact ⟨τ0, raw0, List.mem_cons_of_mem _ hm, hq⟩
  have hqTO : (τ, info) ∈ typesOrigin (profileP S) (cellAt i) := hq
  unfold typesOrigin at hqTO
  rcases hrec (rawOrigin (profileP S)) hqTO with ⟨τ0, raw0, hmraw, heq⟩
  injection heq with hτ hinfo
  rw [hτ, hinfo]
  dsimp only
  have hspec := rawOrigin_spec S n hsum hn hmraw
  rcases hspec with ⟨hrawEq, hcap0⟩
  have hlo := rawLo_eq_loOf (i := i) hi (τ := τ0)
    (raw := (Paper5Q7Sound2.rOf τ0, Paper5Q7Sound2.sumLev τ0,
      Paper5Q7Sound2.n1Of τ0, Paper5Q7Sound2.capOf S τ0)) rfl rfl rfl
  have hhi := rawHi_eq_hiOf (i := i) hi (τ := τ0)
    (raw := (Paper5Q7Sound2.rOf τ0, Paper5Q7Sound2.sumLev τ0,
      Paper5Q7Sound2.n1Of τ0, Paper5Q7Sound2.capOf S τ0)) rfl rfl
  rw [← hrawEq] at hlo hhi
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [rawTypeInfo]; rw [hrawEq]
  · dsimp only [rawTypeInfo]; rw [hlo]
  · dsimp only [rawTypeInfo]; rw [hhi]
  · dsimp only [rawTypeInfo]; rw [hrawEq]

/-! ## Extraction from the checker predicates -/

lemma checkTypes_spec {p : List Nat} {n : Nat} {c : Cell} {L : Nat}
    {rsumW : List Nat} {hW : List (List (Nat × Nat))} :
    ∀ {types : List TypeInfo} {typeW : List Nat},
      checkTypes p n c L rsumW hW types typeW = true →
      typeW.length = types.length ∧
      ∀ (idx : Nat) (hidx : idx < types.length),
        checkTypeBlock p n c L rsumW hW (types[idx]'hidx) (typeW.getD idx 0) = true := by
  intro types
  induction types with
  | nil =>
      intro typeW h
      cases typeW with
      | nil => simp [checkTypes] at h ⊢
      | cons w ws => simp [checkTypes] at h
  | cons t ts ih =>
      intro typeW h
      cases typeW with
      | nil => simp [checkTypes] at h
      | cons w ws =>
          unfold checkTypes at h
          simp only [Bool.and_eq_true] at h
          rcases h with ⟨hhead, htail⟩
          have htailSpec := ih htail
          constructor
          · simp only [List.length_cons]
            rw [htailSpec.1]
          · intro idx hidx
            cases idx with
            | zero =>
                simpa using hhead
            | succ j =>
                have hj : j < ts.length := by simpa using hidx
                simpa using htailSpec.2 j hj

lemma checkLevels_spec {p : List Nat} {n : Nat} {c : Cell} {L : Nat}
    {hW : List (List (Nat × Nat))} {r base : Nat} :
    ∀ {j k : Nat},
      checkLevels p n c L hW r base j k = true →
      ∀ j' : Nat, j ≤ j' → j' < j + k →
        c.ld * (hNegSum p r j' (hW.getD (r - 1) []) + 7 * L) ≤
          c.ld * (hPosSum r j' (hW.getD (r - 2) []) + base +
            L * n * (7 - j')) + L * c.ln := by
  intro j k
  induction k generalizing j with
  | zero =>
      intro h j' hle hlt
      omega
  | succ k ih =>
      intro h j' hle hlt
      unfold checkLevels at h
      simp only [Bool.and_eq_true] at h
      rcases h with ⟨hhead, htail⟩
      by_cases hjeq : j' = j
      · subst hjeq
        simpa [checkLevels] using hhead
      · have hj' : j + 1 ≤ j' := by omega
        exact ih htail j' hj' (by omega)

lemma checkTypeBlock_spec {p : List Nat} {n : Nat} {c : Cell} {L : Nat}
    {rsumW : List Nat} {hW : List (List (Nat × Nat))}
    {t : TypeInfo} {tw : Nat}
    (h : checkTypeBlock p n c L rsumW hW t tw = true) :
    ∀ j', t.lo ≤ j' → j' ≤ t.hi →
      c.ld * (hNegSum p t.r j' (hW.getD (t.r - 1) []) + 7 * L) ≤
        c.ld * (hPosSum t.r j' (hW.getD (t.r - 2) []) +
          (tw + rsumW.getD (t.r - 2) 0) + L * n * (7 - j')) + L * c.ln := by
  intro j' hlo hhi
  unfold checkTypeBlock at h
  have hlen : t.hi + 1 - t.lo = (t.hi - t.lo) + 1 := by omega
  have hspec := checkLevels_spec h j' hlo (by omega)
  simpa [Nat.add_sub_assoc (le_of_lt (Nat.lt_succ_of_le hhi))] using hspec

end Q7Bridge
