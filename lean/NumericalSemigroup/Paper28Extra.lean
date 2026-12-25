import NumericalSemigroup.Paper28Certificates
open NumericalSemigroup NumericalSemigroup.AperyCertificate
open M15

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false

namespace M15

/-! ### Special gaps from Apéry tables -/

def IsSpecialGap (S : NS) (h : ℕ) : Prop :=
  h ∉ S ∧ 2 * h ∈ S ∧ ∀ s ∈ S, 0 < s → h + s ∈ S

lemma mem_iff_memWB {S : NS} {w : List ℕ}
    (ht : IsAperyTable S (fun r => w.getD r 0)) {m : ℕ}
    (hm : S.mult = m) (x : ℕ) :
    x ∈ S ↔ memWB w m x = true := by
  rw [mem_iff_table ht x, hm]
  constructor
  · intro h; simpa [memWB] using h
  · intro h; simpa [memWB] using h

def isSpecialGapBool (w : List ℕ) (m : ℕ) (L : List ℕ) (h : ℕ) : Bool :=
  (!memWB w m h) && memWB w m (2 * h) &&
    L.all (fun s => (s == 0) || memWB w m (h + s))

lemma bool_not_true_iff_false (b : Bool) : (!b) = true ↔ b = false := by
  cases b <;> simp

lemma isSpecialGap_iff {S : NS} {w : List ℕ}
    (ht : IsAperyTable S (fun r => w.getD r 0)) {m C : ℕ}
    (hm : S.mult = m) (hc : S.conductor = C)
    (L : List ℕ) (hL : L.toFinset = S.L) (h : ℕ) :
    isSpecialGapBool w m L h = true ↔ IsSpecialGap S h := by
  have hmem : ∀ x, x ∈ S ↔ memWB w m x = true := fun x => mem_iff_memWB ht hm x
  have hLmem : ∀ s, s ∈ L ↔ s ∈ S ∧ s < S.conductor := by
    intro s
    rw [← List.mem_toFinset, hL, NS.mem_L]
  unfold isSpecialGapBool IsSpecialGap
  rw [Bool.and_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨hn, h2⟩, hall⟩
    refine ⟨?_, (hmem (2 * h)).mpr h2, ?_⟩
    · intro hs
      have hb : memWB w m h = true := (hmem h).mp hs
      have hf : memWB w m h = false := (bool_not_true_iff_false _).mp hn
      rw [hb] at hf
      exact Bool.noConfusion hf
    · intro s hs hspos
      by_cases hsc : s < S.conductor
      · have hsL : s ∈ L := (hLmem s).mpr ⟨hs, hsc⟩
        have hall' := (List.all_eq_true.mp hall) s hsL
        have hsne : (s == 0) = false := by
          have : s ≠ 0 := Nat.pos_iff_ne_zero.mp hspos
          simp [this]
        rw [hsne] at hall'
        exact (hmem (h + s)).mpr (by simpa using hall')
      · have hc_le : S.conductor ≤ s := Nat.le_of_not_gt hsc
        have hle : S.conductor ≤ h + s := by omega
        exact S.mem_of_conductor_le hle
  · rintro ⟨hn, h2, hall⟩
    have hn' : (!memWB w m h) = true := by
      rw [bool_not_true_iff_false]
      cases hb : memWB w m h with
      | false => rfl
      | true =>
          exact False.elim (hn ((hmem h).mpr hb))
    refine ⟨⟨hn', (hmem (2 * h)).mp h2⟩, ?_⟩
    rw [List.all_eq_true]
    intro s hsL
    have hsS : s ∈ S := (hLmem s).mp hsL |>.1
    by_cases hs0 : s = 0
    · simp [hs0]
    · have hsne : (s == 0) = false := by simp [hs0]
      have hsLt : s < S.conductor := (hLmem s).mp hsL |>.2
      have hspos : 0 < s := by omega
      have hmem' : memWB w m (h + s) = true := (hmem (h + s)).mp (hall s hsS hspos)
      simp [hsne, hmem']

lemma isSpecialGap_iff_mem_filter {S : NS} {w : List ℕ}
    (ht : IsAperyTable S (fun r => w.getD r 0)) {m C : ℕ}
    (hm : S.mult = m) (hc : S.conductor = C)
    (L : List ℕ) (hL : L.toFinset = S.L) (sg : List ℕ)
    (hfilter : (List.range C).filter (isSpecialGapBool w m L) = sg)
    (h : ℕ) :
    IsSpecialGap S h ↔ h ∈ sg := by
  rw [← isSpecialGap_iff ht hm hc L hL h]
  constructor
  · intro hb
    have hs := (isSpecialGap_iff ht hm hc L hL h).mp hb
    have hnotS : h ∉ S := hs.1
    have hle : h ≤ S.frob := S.le_frob hnotS
    have hltC : h < C := by
      rw [← hc]
      unfold NS.conductor
      omega
    have hmemrange : h ∈ List.range C := List.mem_range.mpr hltC
    have hf : h ∈ (List.range C).filter (isSpecialGapBool w m L) :=
      List.mem_filter.mpr ⟨hmemrange, hb⟩
    rwa [hfilter] at hf
  · intro hmem
    have hfil : h ∈ (List.range C).filter (isSpecialGapBool w m L) := by
      rw [hfilter]
      exact hmem
    exact (List.mem_filter.mp hfil).2

lemma T_specialGap_filter :
    (List.range 38).filter (isSpecialGapBool wT 12 LT) = [10, 27, 37] := by decide

lemma T_specialGap_iff (h : ℕ) :
    IsSpecialGap NST h ↔ h = 10 ∨ h = 27 ∨ h = 37 := by
  have hh := isSpecialGap_iff_mem_filter T_ht T_mult T_c LT T_Llist [10, 27, 37]
    T_specialGap_filter h
  rw [hh]
  simp [List.mem_cons, or_assoc]

lemma SB_specialGap_filter :
    (List.range 12).filter (isSpecialGapBool wSB 6 LSB) = [3, 8, 11] := by decide

lemma SB_specialGap_iff (h : ℕ) :
    IsSpecialGap NSSB h ↔ h = 3 ∨ h = 8 ∨ h = 11 := by
  have hh := isSpecialGap_iff_mem_filter SB_ht SB_mult SB_c LSB SB_Llist [3, 8, 11]
    SB_specialGap_filter h
  rw [hh]
  simp [List.mem_cons, or_assoc]

lemma SA_specialGap_filter :
    (List.range 15).filter (isSpecialGapBool wSA 6 LSA) = [10, 14] := by decide

lemma SA_specialGap_iff (h : ℕ) :
    IsSpecialGap NSSA h ↔ h = 10 ∨ h = 14 := by
  have hh := isSpecialGap_iff_mem_filter SA_ht SA_mult SA_c LSA SA_Llist [10, 14]
    SA_specialGap_filter h
  rw [hh]
  simp [List.mem_cons, or_assoc]

lemma Achild_specialGap_filter :
    (List.range 12).filter (isSpecialGapBool wAchild 3 LAchild) = [7, 11] := by decide

lemma Achild_specialGap_iff (h : ℕ) :
    IsSpecialGap NSAchild h ↔ h = 7 ∨ h = 11 := by
  have hh := isSpecialGap_iff_mem_filter Achild_ht Achild_mult Achild_c LAchild Achild_Llist [7, 11]
    Achild_specialGap_filter h
  rw [hh]
  simp [List.mem_cons, or_assoc]

lemma Bchild_specialGap_filter :
    (List.range 15).filter (isSpecialGapBool wBchild 3 LBchild) = [10, 14] := by decide

lemma Bchild_specialGap_iff (h : ℕ) :
    IsSpecialGap NSBchild h ↔ h = 10 ∨ h = 14 := by
  have hh := isSpecialGap_iff_mem_filter Bchild_ht Bchild_mult Bchild_c LBchild Bchild_Llist [10, 14]
    Bchild_specialGap_filter h
  rw [hh]
  simp [List.mem_cons, or_assoc]

/-! ### Concrete tree-transform carrier certificates -/

def transformCheck (wP wS : List ℕ) (mP mS C h : ℕ) : Bool :=
  (List.range C).all (fun n =>
    memWB wP mP n == ((n == h) || ((memWB wS mS n) && !(n == mS))))

lemma carrier_eq_insert_remove {S P : NS} {wS wP : List ℕ} {mS mP C h : ℕ}
    (htS : IsAperyTable S (fun r => wS.getD r 0)) (hmS : S.mult = mS)
    (hcS : S.conductor = C)
    (htP : IsAperyTable P (fun r => wP.getD r 0)) (hmP : P.mult = mP)
    (hcP : P.conductor = C)
    (hhC : h < C) (hmC : mS < C)
    (hcheck : transformCheck wP wS mP mS C h = true) :
    ∀ n, n ∈ P ↔ n = h ∨ (n ∈ S ∧ n ≠ mS) := by
  intro n
  by_cases hn : n < C
  · unfold transformCheck at hcheck
    have hb := (List.all_eq_true.mp hcheck) n (List.mem_range.mpr hn)
    have hbool : memWB wP mP n =
        ((n == h) || ((memWB wS mS n) && !(n == mS))) := by
      simpa using hb
    rw [mem_iff_memWB htP hmP n, hbool]
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true]
    constructor
    · rintro (hnh | ⟨hws, hnm⟩)
      · exact Or.inl hnh
      · refine Or.inr ⟨(mem_iff_memWB htS hmS n).mpr hws, ?_⟩
        have hf : (!(n == mS)) = true := hnm
        intro heq
        subst heq
        simp at hf
    · rintro (rfl | ⟨hnS, hne⟩)
      · simp
      · refine Or.inr ⟨(mem_iff_memWB htS hmS n).mp hnS, ?_⟩
        simp [hne]
  · have hnC : C ≤ n := Nat.le_of_not_gt hn
    have hP : n ∈ P := P.mem_of_conductor_le (by rw [hcP]; exact hnC)
    have hS : n ∈ S := S.mem_of_conductor_le (by rw [hcS]; exact hnC)
    have hnm : n ≠ mS := by omega
    exact ⟨fun _ => Or.inr ⟨hS, hnm⟩, fun _ => hP⟩

lemma Achild_transform_SB :
    ∀ n, n ∈ NSSB ↔ n = 7 ∨ (n ∈ NSAchild ∧ n ≠ 3) := by
  exact carrier_eq_insert_remove Achild_ht Achild_mult Achild_c
    SB_ht SB_mult SB_c (h := 7) (by decide) (by decide) (by decide)

lemma Bchild_transform_SA :
    ∀ n, n ∈ NSSA ↔ n = 11 ∨ (n ∈ NSBchild ∧ n ≠ 3) := by
  exact carrier_eq_insert_remove Bchild_ht Bchild_mult Bchild_c
    SA_ht SA_mult SA_c (h := 11) (by decide) (by decide) (by decide)

lemma SC_transform_T :
    ∀ n, n ∈ NST ↔ n = 19 ∨ (n ∈ NSSC ∧ n ≠ 10) := by
  exact carrier_eq_insert_remove SC_ht SC_mult SC_c
    T_ht T_mult T_c (h := 19) (by decide) (by decide) (by decide)

/-! ### Residue levels, sumsets, Kneser mu and Pollard rows -/

def levelResidues (w : List ℕ) (m rho j : ℕ) : Finset ℕ :=
  (Finset.range m).filter (fun i => (w.getD i 0 + rho) / m = j)

def sumsetMod (m : ℕ) (X Y : Finset ℕ) : Finset ℕ :=
  (X.product Y).image (fun p => (p.1 + p.2) % m)

def kneserMuLoop (m a b : ℕ) : List ℕ → ℕ
  | [] => m
  | h :: t =>
      let cur := if h > 0 ∧ m % h = 0
        then h * ((a + h - 1) / h + (b + h - 1) / h - 1)
        else m
      min cur (kneserMuLoop m a b t)

def kneserMu (m a b : ℕ) : ℕ :=
  min m (kneserMuLoop m a b (List.range (m + 1)))

lemma S1_level2_residues : levelResidues wS1 26 18 2 = {8, 21} := by decide

lemma S1_level2_sumset :
    sumsetMod 26 (levelResidues wS1 26 18 2) (levelResidues wS1 26 18 2) = {3, 16} := by
  rw [S1_level2_residues]
  decide

lemma S9_level1_res : levelResidues wS9 61 0 1 = {25, 26} := by decide
lemma S9_level2_res : levelResidues wS9 61 0 2 = {50, 51, 52} := by decide
lemma S9_level4_res : levelResidues wS9 61 0 4 = {14, 15, 16, 17} := by decide
lemma S9_level5_res : levelResidues wS9 61 0 5 = {39, 40, 41, 42, 43} := by decide
lemma S9_level7_res : levelResidues wS9 61 0 7 = {3, 4, 5, 6, 7, 8} := by decide
lemma S9_level8_res : levelResidues wS9 61 0 8 = {28, 29, 30, 31, 32, 33, 34} := by decide


def cumResidues (w : List ℕ) (m rho r : ℕ) : Finset ℕ :=
  (Finset.range m).filter (fun i => (w.getD i 0 + rho) / m ≤ r)

lemma S9_exact_pairs_tight :
    (sumsetMod 61 {25, 26} {25, 26}).card = kneserMu 61 2 2 ∧
    (sumsetMod 61 {25, 26} {50, 51, 52}).card = kneserMu 61 2 3 ∧
    (sumsetMod 61 {25, 26} {14, 15, 16, 17}).card = kneserMu 61 2 4 ∧
    (sumsetMod 61 {25, 26} {39, 40, 41, 42, 43}).card = kneserMu 61 2 5 ∧
    (sumsetMod 61 {25, 26} {3, 4, 5, 6, 7, 8}).card = kneserMu 61 2 6 ∧
    (sumsetMod 61 {25, 26} {28, 29, 30, 31, 32, 33, 34}).card = kneserMu 61 2 7 ∧
    (sumsetMod 61 {50, 51, 52} {50, 51, 52}).card = kneserMu 61 3 3 ∧
    (sumsetMod 61 {50, 51, 52} {14, 15, 16, 17}).card = kneserMu 61 3 4 ∧
    (sumsetMod 61 {50, 51, 52} {39, 40, 41, 42, 43}).card = kneserMu 61 3 5 ∧
    (sumsetMod 61 {50, 51, 52} {3, 4, 5, 6, 7, 8}).card = kneserMu 61 3 6 ∧
    (sumsetMod 61 {50, 51, 52} {28, 29, 30, 31, 32, 33, 34}).card = kneserMu 61 3 7 ∧
    (sumsetMod 61 {14, 15, 16, 17} {14, 15, 16, 17}).card = kneserMu 61 4 4 ∧
    (sumsetMod 61 {14, 15, 16, 17} {39, 40, 41, 42, 43}).card = kneserMu 61 4 5 ∧
    (sumsetMod 61 {14, 15, 16, 17} {3, 4, 5, 6, 7, 8}).card = kneserMu 61 4 6 ∧
    (sumsetMod 61 {14, 15, 16, 17} {28, 29, 30, 31, 32, 33, 34}).card = kneserMu 61 4 7 ∧
    (sumsetMod 61 {39, 40, 41, 42, 43} {39, 40, 41, 42, 43}).card = kneserMu 61 5 5 ∧
    (sumsetMod 61 {39, 40, 41, 42, 43} {3, 4, 5, 6, 7, 8}).card = kneserMu 61 5 6 ∧
    (sumsetMod 61 {39, 40, 41, 42, 43} {28, 29, 30, 31, 32, 33, 34}).card = kneserMu 61 5 7 ∧
    (sumsetMod 61 {3, 4, 5, 6, 7, 8} {3, 4, 5, 6, 7, 8}).card = kneserMu 61 6 6 ∧
    (sumsetMod 61 {3, 4, 5, 6, 7, 8} {28, 29, 30, 31, 32, 33, 34}).card = kneserMu 61 6 7 ∧
    (sumsetMod 61 {28, 29, 30, 31, 32, 33, 34} {28, 29, 30, 31, 32, 33, 34}).card = kneserMu 61 7 7 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

lemma S9_cum1_res : cumResidues wS9 61 0 1 = {0, 25, 26} := by decide

lemma S9_cum2_res : cumResidues wS9 61 0 2 = {0, 25, 26, 50, 51, 52} := by decide

lemma S9_cum3_res : cumResidues wS9 61 0 3 = {0, 25, 26, 50, 51, 52} := by decide

lemma S9_cum4_res : cumResidues wS9 61 0 4 = {0, 14, 15, 16, 17, 25, 26, 50, 51, 52} := by decide

lemma S9_cum5_res : cumResidues wS9 61 0 5 = {0, 14, 15, 16, 17, 25, 26, 39, 40, 41, 42, 43, 50, 51, 52} := by decide

lemma S9_cum6_res : cumResidues wS9 61 0 6 = {0, 14, 15, 16, 17, 25, 26, 39, 40, 41, 42, 43, 50, 51, 52} := by decide

lemma S9_cumulative_slack :
    1 ≤ (sumsetMod 61 {0, 25, 26} {0, 25, 26}).card - kneserMu 61 3 3 ∧
    1 ≤ (sumsetMod 61 {0, 25, 26} {0, 25, 26, 50, 51, 52}).card - kneserMu 61 3 6 ∧
    1 ≤ (sumsetMod 61 {0, 25, 26} {0, 25, 26, 50, 51, 52}).card - kneserMu 61 3 6 ∧
    1 ≤ (sumsetMod 61 {0, 25, 26} {0, 14, 15, 16, 17, 25, 26, 50, 51, 52}).card - kneserMu 61 3 10 ∧
    1 ≤ (sumsetMod 61 {0, 25, 26} {0, 14, 15, 16, 17, 25, 26, 39, 40, 41, 42, 43, 50, 51, 52}).card - kneserMu 61 3 15 ∧
    1 ≤ (sumsetMod 61 {0, 25, 26} {0, 14, 15, 16, 17, 25, 26, 39, 40, 41, 42, 43, 50, 51, 52}).card - kneserMu 61 3 15 ∧
    1 ≤ (sumsetMod 61 {0, 25, 26, 50, 51, 52} {0, 25, 26, 50, 51, 52}).card - kneserMu 61 6 6 ∧
    1 ≤ (sumsetMod 61 {0, 25, 26, 50, 51, 52} {0, 25, 26, 50, 51, 52}).card - kneserMu 61 6 6 ∧
    1 ≤ (sumsetMod 61 {0, 25, 26, 50, 51, 52} {0, 14, 15, 16, 17, 25, 26, 50, 51, 52}).card - kneserMu 61 6 10 ∧
    1 ≤ (sumsetMod 61 {0, 25, 26, 50, 51, 52} {0, 14, 15, 16, 17, 25, 26, 39, 40, 41, 42, 43, 50, 51, 52}).card - kneserMu 61 6 15 ∧
    1 ≤ (sumsetMod 61 {0, 25, 26, 50, 51, 52} {0, 25, 26, 50, 51, 52}).card - kneserMu 61 6 6 ∧
    1 ≤ (sumsetMod 61 {0, 25, 26, 50, 51, 52} {0, 14, 15, 16, 17, 25, 26, 50, 51, 52}).card - kneserMu 61 6 10 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩


def pairResidues (m : ℕ) (X Y : List ℕ) : List ℕ :=
  X.flatMap (fun x => Y.map (fun y => (x + y) % m))

def pollardPairOK (m : ℕ) (X Y : List ℕ) : Bool :=
  let rs := pairResidues m X Y
  let uniq := rs.eraseDups
  let counts := uniq.map (fun r => rs.count r)
  let a := X.length
  let b := Y.length
  (List.range (min a b + 1)).all fun t =>
    (t == 0) || ((counts.map (fun c => min c t)).sum == t * min m (a + b - t))

lemma S9_pollard_rows_all :
    pollardPairOK 61 [25, 26] [25, 26] = true ∧
    pollardPairOK 61 [25, 26] [50, 51, 52] = true ∧
    pollardPairOK 61 [25, 26] [14, 15, 16, 17] = true ∧
    pollardPairOK 61 [25, 26] [39, 40, 41, 42, 43] = true ∧
    pollardPairOK 61 [25, 26] [3, 4, 5, 6, 7, 8] = true ∧
    pollardPairOK 61 [25, 26] [28, 29, 30, 31, 32, 33, 34] = true ∧
    pollardPairOK 61 [50, 51, 52] [50, 51, 52] = true ∧
    pollardPairOK 61 [50, 51, 52] [14, 15, 16, 17] = true ∧
    pollardPairOK 61 [50, 51, 52] [39, 40, 41, 42, 43] = true ∧
    pollardPairOK 61 [50, 51, 52] [3, 4, 5, 6, 7, 8] = true ∧
    pollardPairOK 61 [50, 51, 52] [28, 29, 30, 31, 32, 33, 34] = true ∧
    pollardPairOK 61 [14, 15, 16, 17] [14, 15, 16, 17] = true ∧
    pollardPairOK 61 [14, 15, 16, 17] [39, 40, 41, 42, 43] = true ∧
    pollardPairOK 61 [14, 15, 16, 17] [3, 4, 5, 6, 7, 8] = true ∧
    pollardPairOK 61 [14, 15, 16, 17] [28, 29, 30, 31, 32, 33, 34] = true ∧
    pollardPairOK 61 [39, 40, 41, 42, 43] [39, 40, 41, 42, 43] = true ∧
    pollardPairOK 61 [39, 40, 41, 42, 43] [3, 4, 5, 6, 7, 8] = true ∧
    pollardPairOK 61 [39, 40, 41, 42, 43] [28, 29, 30, 31, 32, 33, 34] = true ∧
    pollardPairOK 61 [3, 4, 5, 6, 7, 8] [3, 4, 5, 6, 7, 8] = true ∧
    pollardPairOK 61 [3, 4, 5, 6, 7, 8] [28, 29, 30, 31, 32, 33, 34] = true ∧
    pollardPairOK 61 [28, 29, 30, 31, 32, 33, 34] [28, 29, 30, 31, 32, 33, 34] = true := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

lemma S2_refutes_dq_le_L : NSS2.L.card < NSS2.dq := by
  rw [S2_Lcard, S2_dq]
  decide

lemma S3_refutes_dq_le_L : NSS3.L.card < NSS3.dq := by
  rw [S3_Lcard, S3_dq]
  decide

lemma S1_A2_res_card : (levelResidues wS1 26 18 2).card = 2 := by
  rw [S1_level2_residues]
  decide

lemma S1_A2_sumset_card :
    (sumsetMod 26 (levelResidues wS1 26 18 2) (levelResidues wS1 26 18 2)).card = 2 := by
  rw [S1_level2_sumset]
  decide

lemma S1_refutes_mfree_cauchy_davenport :
    (sumsetMod 26 (levelResidues wS1 26 18 2) (levelResidues wS1 26 18 2)).card <
      min 26 ((levelResidues wS1 26 18 2).card + (levelResidues wS1 26 18 2).card - 1) := by
  rw [S1_level2_residues]
  decide

lemma S9_invariants :
    NSS9.mult = 61 ∧ NSS9.conductor = 549 ∧ NSS9.q = 9 ∧ NSS9.rho = 0 ∧
    NSS9.Pleft.card = 3 ∧ NSS9.L.card = 105 ∧ NSS9.dq = 36 ∧
    NSS9.p NSS9.q = 25 ∧ NSS9.W0 = -9 ∧ NSS9.W = 2391 := by
  exact ⟨S9_mult, S9_c, S9_q, S9_rho, S9_n, S9_Lcard, S9_dq, S9_pq, S9_W0, S9_W⟩

lemma S9_cumulative_slack_levels :
    1 ≤ (sumsetMod 61 (cumResidues wS9 61 0 1) (cumResidues wS9 61 0 1)).card -
          kneserMu 61 (cumResidues wS9 61 0 1).card (cumResidues wS9 61 0 1).card ∧
    1 ≤ (sumsetMod 61 (cumResidues wS9 61 0 1) (cumResidues wS9 61 0 2)).card -
          kneserMu 61 (cumResidues wS9 61 0 1).card (cumResidues wS9 61 0 2).card ∧
    1 ≤ (sumsetMod 61 (cumResidues wS9 61 0 1) (cumResidues wS9 61 0 3)).card -
          kneserMu 61 (cumResidues wS9 61 0 1).card (cumResidues wS9 61 0 3).card ∧
    1 ≤ (sumsetMod 61 (cumResidues wS9 61 0 1) (cumResidues wS9 61 0 4)).card -
          kneserMu 61 (cumResidues wS9 61 0 1).card (cumResidues wS9 61 0 4).card ∧
    1 ≤ (sumsetMod 61 (cumResidues wS9 61 0 1) (cumResidues wS9 61 0 5)).card -
          kneserMu 61 (cumResidues wS9 61 0 1).card (cumResidues wS9 61 0 5).card ∧
    1 ≤ (sumsetMod 61 (cumResidues wS9 61 0 1) (cumResidues wS9 61 0 6)).card -
          kneserMu 61 (cumResidues wS9 61 0 1).card (cumResidues wS9 61 0 6).card ∧
    1 ≤ (sumsetMod 61 (cumResidues wS9 61 0 2) (cumResidues wS9 61 0 2)).card -
          kneserMu 61 (cumResidues wS9 61 0 2).card (cumResidues wS9 61 0 2).card ∧
    1 ≤ (sumsetMod 61 (cumResidues wS9 61 0 2) (cumResidues wS9 61 0 3)).card -
          kneserMu 61 (cumResidues wS9 61 0 2).card (cumResidues wS9 61 0 3).card ∧
    1 ≤ (sumsetMod 61 (cumResidues wS9 61 0 2) (cumResidues wS9 61 0 4)).card -
          kneserMu 61 (cumResidues wS9 61 0 2).card (cumResidues wS9 61 0 4).card ∧
    1 ≤ (sumsetMod 61 (cumResidues wS9 61 0 2) (cumResidues wS9 61 0 5)).card -
          kneserMu 61 (cumResidues wS9 61 0 2).card (cumResidues wS9 61 0 5).card ∧
    1 ≤ (sumsetMod 61 (cumResidues wS9 61 0 3) (cumResidues wS9 61 0 3)).card -
          kneserMu 61 (cumResidues wS9 61 0 3).card (cumResidues wS9 61 0 3).card ∧
    1 ≤ (sumsetMod 61 (cumResidues wS9 61 0 3) (cumResidues wS9 61 0 4)).card -
          kneserMu 61 (cumResidues wS9 61 0 3).card (cumResidues wS9 61 0 4).card := by
  simpa [S9_cum1_res, S9_cum2_res, S9_cum3_res, S9_cum4_res, S9_cum5_res, S9_cum6_res]
    using S9_cumulative_slack

lemma S19_invariants :
    NSS19.mult = 19 ∧ NSS19.conductor = 76 ∧ NSS19.q = 4 ∧ NSS19.rho = 0 ∧
    NSS19.Pleft.card = 4 ∧ NSS19.L.card = 30 ∧ NSS19.dq = 19 ∧
    NSS19.p NSS19.q = 0 ∧ NSS19.embeddingDim = 4 ∧ NSS19.W0 = 44 ∧ NSS19.W = 44 := by
  exact ⟨S19_mult, S19_c, S19_q, S19_rho, S19_n, S19_Lcard, S19_dq, S19_pq, S19_e, S19_W0, S19_W⟩

lemma tree_Remark511_certificate :
    NST.mult = 12 ∧ NST.conductor = 38 ∧ NST.Pleft.card = 7 ∧
    NST.L.card = 18 ∧ NST.q = 4 ∧ NST.rho = 10 ∧ NST.embeddingDim = 7 ∧ NST.W = 88 ∧
    NSSC.mult = 10 ∧ NSSC.conductor = 38 ∧ NSSC.Pleft.card = 8 ∧
    NSSC.L.card = 18 ∧ NSSC.q = 4 ∧ NSSC.rho = 2 ∧ NSSC.embeddingDim = 8 ∧ NSSC.W = 106 ∧
    NST.embeddingDim < NSSC.embeddingDim ∧
    (∀ n, n ∈ NST ↔ n = 19 ∨ (n ∈ NSSC ∧ n ≠ 10)) ∧
    (∀ h, IsSpecialGap NST h ↔ h = 10 ∨ h = 27 ∨ h = 37) := by
  exact ⟨T_mult, T_c, T_n, T_Lcard, T_q, T_rho, T_e, T_W,
    SC_mult, SC_c, SC_n, SC_Lcard, SC_q, SC_rho, SC_e, SC_W,
    by rw [T_e, SC_e]; decide, SC_transform_T, T_specialGap_iff⟩

lemma tree_Remark610_certificate :
    NSSB.mult = 6 ∧ NSSB.conductor = 12 ∧ NSSB.L.card = 5 ∧ NSSB.q = 2 ∧
    NSSB.rho = 0 ∧ NSSB.embeddingDim = 4 ∧ NSSB.W = 8 ∧
    NSAchild.embeddingDim = 3 ∧ NSAchild.W = 3 ∧
    (∀ n, n ∈ NSSB ↔ n = 7 ∨ (n ∈ NSAchild ∧ n ≠ 3)) ∧
    (∀ h, IsSpecialGap NSSB h ↔ h = 3 ∨ h = 8 ∨ h = 11) ∧
    NSSA.mult = 6 ∧ NSSA.conductor = 15 ∧ NSSA.L.card = 6 ∧ NSSA.q = 3 ∧
    NSSA.rho = 3 ∧ NSSA.embeddingDim = 5 ∧ NSSA.W = 15 ∧
    NSBchild.embeddingDim = 3 ∧ NSBchild.W = 3 ∧
    (∀ n, n ∈ NSSA ↔ n = 11 ∨ (n ∈ NSBchild ∧ n ≠ 3)) ∧
    (∀ h, IsSpecialGap NSSA h ↔ h = 10 ∨ h = 14) := by
  exact ⟨SB_mult, SB_c, SB_Lcard, SB_q, SB_rho, SB_e, SB_W,
    Achild_e, Achild_W, Achild_transform_SB, SB_specialGap_iff,
    SA_mult, SA_c, SA_Lcard, SA_q, SA_rho, SA_e, SA_W,
    Bchild_e, Bchild_W, Bchild_transform_SA, SA_specialGap_iff⟩

end M15

