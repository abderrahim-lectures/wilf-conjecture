import NumericalSemigroup.Q7BridgeBase

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option linter.unusedVariables false

open scoped BigOperators
open NumericalSemigroup

namespace Q7Bridge

open GeneralProfilesD7

/-! ## Raw multiset states and their type origins -/

def rawOfTuple (p : List Nat) (t : Nat × Nat × Nat × Nat × Nat × Nat) :
    Option (Nat × Nat × Nat × Nat) :=
  let b1 := bCount p 1
  let b2 := bCount p 2
  let b3 := bCount p 3
  let b4 := bCount p 4
  let b5 := bCount p 5
  let (r, c1, c2, c3, c4, c5) := t
  let cap := capFactor b1 c1 * capFactor b2 c2 * capFactor b3 c3 *
    capFactor b4 c4 * capFactor b5 c5
  if cap = 0 then none
  else some (r, c1 + 2 * c2 + 3 * c3 + 4 * c4 + 5 * c5, c1, cap)

def rawOrigin (p : List Nat) :
    List (Paper5Q7Sound2.TypeIdx × (Nat × Nat × Nat × Nat)) :=
  countVecs5.filterMap (fun t =>
    match rawOfTuple p t with
    | none => none
    | some raw => some (tauOfTuple t, raw))

lemma rawOrigin_map_snd (p : List Nat) :
    (rawOrigin p).map Prod.snd = rawStates p := by
  unfold rawOrigin rawStates
  rw [List.map_filterMap]
  apply List.filterMap_congr rfl
  intro t ht
  unfold rawOfTuple
  dsimp only
  split_ifs <;> rfl

lemma mem_rawOrigin_iff {p : List Nat} {τ : Paper5Q7Sound2.TypeIdx}
    {raw : Nat × Nat × Nat × Nat} :
    (τ, raw) ∈ rawOrigin p ↔
      ∃ t ∈ countVecs5, tauOfTuple t = τ ∧ rawOfTuple p t = some raw := by
  unfold rawOrigin
  rw [List.mem_filterMap]
  constructor
  · intro h
    rcases h with ⟨t, ht, hf⟩
    refine ⟨t, ht, ?_⟩
    cases hr : rawOfTuple p t with
    | none => simp [hr] at hf
    | some r =>
        simp [hr] at hf
        rcases hf with ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        rw [h2]
  · rintro ⟨t, ht, heq, hr⟩
    refine ⟨t, ht, ?_⟩
    simp [hr, heq]

lemma filterMap_fst_nodup {α β γ : Type} :
    ∀ (l : List α), l.Nodup → ∀ (f : α → Option (β × γ)),
      (∀ a ∈ l, ∀ b ∈ l, ∀ x y z, f a = some (x, y) → f b = some (x, z) → a = b) →
      ((l.filterMap f).map Prod.fst).Nodup := by
  intro l
  induction l with
  | nil => intro _ f _; simp
  | cons a rest ih =>
      intro hn f hf
      rw [List.nodup_cons] at hn
      rcases hn with ⟨hnotmem, hnrest⟩
      simp only [List.filterMap_cons]
      cases hfa : f a with
      | none =>
          exact ih hnrest f (fun x hx y hy =>
            hf x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))
      | some pair =>
          rcases pair with ⟨x, y⟩
          simp only [List.map_cons, List.nodup_cons]
          constructor
          · intro hmem
            rw [List.mem_map] at hmem
            rcases hmem with ⟨b', hb', hxb⟩
            rcases b' with ⟨x', z⟩
            have hx' : x' = x := by simpa using hxb
            rw [List.mem_filterMap] at hb'
            rcases hb' with ⟨b, hb_rest, hfb⟩
            rw [hx'] at hfb
            have hab : a = b := hf a List.mem_cons_self b (List.mem_cons_of_mem a hb_rest)
              x y z hfa hfb
            rw [← hab] at hb_rest
            exact hnotmem hb_rest
          · exact ih hnrest f (fun x hx y hy =>
              hf x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))

lemma rawOrigin_fst_nodup (p : List Nat) :
    ((rawOrigin p).map Prod.fst).Nodup := by
  unfold rawOrigin
  apply filterMap_fst_nodup countVecs5 countVecs5_nodup
  intro a ha b hb x y z hfa hfb
  cases hra : rawOfTuple p a with
  | none => simp [hra] at hfa
  | some r =>
      simp only [hra, Option.some.injEq, Prod.mk.injEq] at hfa
      rcases hfa with ⟨h1, h2⟩
      cases hrb : rawOfTuple p b with
      | none => simp [hrb] at hfb
      | some r' =>
          simp only [hrb, Option.some.injEq, Prod.mk.injEq] at hfb
          rcases hfb with ⟨h3, h4⟩
          have hx : tauOfTuple a = tauOfTuple b := by rw [h1, h3]
          exact tauOfTuple_inj_on_countVecs5 ha hb hx

/-! ## Type lists retaining `TypeIdx` origins -/

def rawLo (c : GeneralProfilesD7.Cell) (raw : Nat × Nat × Nat × Nat) : Nat :=
  let r := raw.1
  let S := raw.2.1
  let n1 := raw.2.2.1
  let tmin : Nat := if n1 + 1 ≥ r then S else S - ceilMult c (r - (n1 + 1))
  if r ≤ tmin then tmin else r

def rawHi (c : GeneralProfilesD7.Cell) (raw : Nat × Nat × Nat × Nat) : Nat :=
  let r := raw.1
  let S := raw.2.1
  let tmax : Nat := S + tmaxOff c r
  if tmax ≤ 7 then tmax else 7

def rawTypeInfo (c : GeneralProfilesD7.Cell) (raw : Nat × Nat × Nat × Nat) :
    TypeInfo :=
  { r := raw.1, lo := rawLo c raw, hi := rawHi c raw, cap := raw.2.2.2 }

def typesOriginFromRaw (c : GeneralProfilesD7.Cell) :
    List (Paper5Q7Sound2.TypeIdx × (Nat × Nat × Nat × Nat)) →
      List (Paper5Q7Sound2.TypeIdx × TypeInfo)
  | [] => []
  | p :: rest =>
      if rawLo c p.2 ≤ rawHi c p.2 then
        (p.1, rawTypeInfo c p.2) :: typesOriginFromRaw c rest
      else typesOriginFromRaw c rest

def typesOrigin (p : List Nat) (c : GeneralProfilesD7.Cell) :
    List (Paper5Q7Sound2.TypeIdx × TypeInfo) :=
  typesOriginFromRaw c (rawOrigin p)

lemma typesFromRaw_cons (c : GeneralProfilesD7.Cell)
    (raw : Nat × Nat × Nat × Nat) (rest : List (Nat × Nat × Nat × Nat)) :
    typesFromRaw c (raw :: rest) =
      if rawLo c raw ≤ rawHi c raw then
        rawTypeInfo c raw :: typesFromRaw c rest
      else typesFromRaw c rest := by
  rcases raw with ⟨r, S, n1, cap⟩
  rw [typesFromRaw.eq_2]
  simp only [rawLo, rawHi, rawTypeInfo]

lemma typesOriginFromRaw_map_snd (c : GeneralProfilesD7.Cell) :
    ∀ (L : List (Paper5Q7Sound2.TypeIdx × (Nat × Nat × Nat × Nat))),
      (typesOriginFromRaw c L).map Prod.snd =
        typesFromRaw c (L.map Prod.snd) := by
  intro L
  induction L with
  | nil => rfl
  | cons p rest ih =>
      simp only [List.map_cons]
      rw [typesFromRaw_cons]
      unfold typesOriginFromRaw
      split_ifs with h
      · simp only [List.map_cons, ih]
      · exact ih

lemma typesOrigin_map_snd (p : List Nat) (c : GeneralProfilesD7.Cell) :
    (typesOrigin p c).map Prod.snd = typesFromRaw c (rawStates p) := by
  unfold typesOrigin
  rw [typesOriginFromRaw_map_snd, rawOrigin_map_snd]

lemma typesOriginFromRaw_fst_mem (c : GeneralProfilesD7.Cell) :
    ∀ {L : List (Paper5Q7Sound2.TypeIdx × (Nat × Nat × Nat × Nat))}
      {q : Paper5Q7Sound2.TypeIdx × TypeInfo},
      q ∈ typesOriginFromRaw c L → q.1 ∈ L.map Prod.fst := by
  intro L
  induction L with
  | nil =>
      intro q hq
      simp [typesOriginFromRaw] at hq
  | cons p rest ih =>
      intro q hq
      unfold typesOriginFromRaw at hq
      by_cases h : rawLo c p.2 ≤ rawHi c p.2
      · rw [if_pos h] at hq
        rw [List.map_cons]
        rw [List.mem_cons] at hq
        rcases hq with hq | hq
        · rw [hq]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih hq)
      · rw [if_neg h] at hq
        rw [List.map_cons]
        exact List.mem_cons_of_mem _ (ih hq)

lemma typesOriginFromRaw_fst_nodup (c : GeneralProfilesD7.Cell) :
    ∀ (L : List (Paper5Q7Sound2.TypeIdx × (Nat × Nat × Nat × Nat))),
      (L.map Prod.fst).Nodup →
      ((typesOriginFromRaw c L).map Prod.fst).Nodup := by
  intro L
  induction L with
  | nil =>
      intro h
      simp [typesOriginFromRaw]
  | cons p rest ih =>
      intro hn
      rw [List.map_cons] at hn
      rw [List.nodup_cons] at hn
      rcases hn with ⟨hnot, hnrest⟩
      unfold typesOriginFromRaw
      by_cases h : rawLo c p.2 ≤ rawHi c p.2
      · rw [if_pos h]
        simp only [List.map_cons, List.nodup_cons]
        constructor
        · intro hmem
          rw [List.mem_map] at hmem
          rcases hmem with ⟨q, hq, hqe⟩
          have hqin : q.1 ∈ rest.map Prod.fst := typesOriginFromRaw_fst_mem c hq
          have hpeq : q.1 = p.1 := hqe
          rw [hpeq] at hqin
          exact hnot hqin
        · exact ih hnrest
      · rw [if_neg h]
        exact ih hnrest

lemma typesOrigin_fst_nodup (p : List Nat) (c : GeneralProfilesD7.Cell) :
    ((typesOrigin p c).map Prod.fst).Nodup := by
  unfold typesOrigin
  exact typesOriginFromRaw_fst_nodup c _ (rawOrigin_fst_nodup p)

lemma typesOriginFromRaw_mem_of_mem (c : GeneralProfilesD7.Cell) :
    ∀ {L : List (Paper5Q7Sound2.TypeIdx × (Nat × Nat × Nat × Nat))}
      {τ : Paper5Q7Sound2.TypeIdx} {raw : Nat × Nat × Nat × Nat},
      (τ, raw) ∈ L → rawLo c raw ≤ rawHi c raw →
      (τ, rawTypeInfo c raw) ∈ typesOriginFromRaw c L := by
  intro L
  induction L with
  | nil =>
      intro τ raw hmem _
      simp at hmem
  | cons p rest ih =>
      rcases p with ⟨pτ, praw⟩
      intro τ raw hmem hsurv
      rw [List.mem_cons] at hmem
      unfold typesOriginFromRaw
      by_cases hp : rawLo c praw ≤ rawHi c praw
      · rw [if_pos hp]
        rcases hmem with heq | hrest
        · injection heq with h1 h2
          subst h1; subst h2
          exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih hrest hsurv)
      · rw [if_neg hp]
        rcases hmem with heq | hrest
        · injection heq with h1 h2
          subst h1; subst h2
          exact False.elim (hp hsurv)
        · exact ih hrest hsurv

end Q7Bridge
