import NumericalSemigroup.Paper8Q12DqChunks

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
open NumericalSemigroup
namespace Paper8Witnesses.Q12Rho3074

private lemma countP_range_add (p : ℕ → Bool) (s a b : ℕ) :
    List.countP p (List.range' s (a + b)) = List.countP p (List.range' s a) +
      List.countP p (List.range' (s + a) b) := by
  rw [← List.range'_append, List.countP_append]
  simp

private lemma countP_decide_true (f : ℕ → Bool) (l : List ℕ) :
    List.countP (fun x => decide (f x = true)) l = List.countP f l := by
  congr 1

private lemma dq_chunk_0' : List.countP (fun x => data.decompBool x)
    (List.range' 46762 256) = 59 := by
  have hf : (fun x => data.decompBool x) =
      (fun x => decide (data.decompBool x = true)) := by
    funext x
    exact Bool.decide_eq_true.symm
  rw [hf]
  exact dq_chunk_0

private lemma dq_chunk_1' : List.countP (fun x => data.decompBool x)
    (List.range' 47018 256) = 25 := by
  have hf : (fun x => data.decompBool x) =
      (fun x => decide (data.decompBool x = true)) := by
    funext x
    exact Bool.decide_eq_true.symm
  rw [hf]
  exact dq_chunk_1

private lemma dq_chunk_2' : List.countP (fun x => data.decompBool x)
    (List.range' 47274 256) = 7 := by
  have hf : (fun x => data.decompBool x) =
      (fun x => decide (data.decompBool x = true)) := by
    funext x
    exact Bool.decide_eq_true.symm
  rw [hf]
  exact dq_chunk_2

private lemma dq_chunk_3' : List.countP (fun x => data.decompBool x)
    (List.range' 47530 256) = 43 := by
  have hf : (fun x => data.decompBool x) =
      (fun x => decide (data.decompBool x = true)) := by
    funext x
    exact Bool.decide_eq_true.symm
  rw [hf]
  exact dq_chunk_3

private lemma dq_chunk_4' : List.countP (fun x => data.decompBool x)
    (List.range' 47786 256) = 73 := by
  have hf : (fun x => data.decompBool x) =
      (fun x => decide (data.decompBool x = true)) := by
    funext x
    exact Bool.decide_eq_true.symm
  rw [hf]
  exact dq_chunk_4

private lemma dq_chunk_5' : List.countP (fun x => data.decompBool x)
    (List.range' 48042 256) = 7 := by
  have hf : (fun x => data.decompBool x) =
      (fun x => decide (data.decompBool x = true)) := by
    funext x
    exact Bool.decide_eq_true.symm
  rw [hf]
  exact dq_chunk_5

private lemma dq_chunk_6' : List.countP (fun x => data.decompBool x)
    (List.range' 48298 256) = 29 := by
  have hf : (fun x => data.decompBool x) =
      (fun x => decide (data.decompBool x = true)) := by
    funext x
    exact Bool.decide_eq_true.symm
  rw [hf]
  exact dq_chunk_6

private lemma dq_chunk_7' : List.countP (fun x => data.decompBool x)
    (List.range' 48554 256) = 92 := by
  have hf : (fun x => data.decompBool x) =
      (fun x => decide (data.decompBool x = true)) := by
    funext x
    exact Bool.decide_eq_true.symm
  rw [hf]
  exact dq_chunk_7

private lemma dq_chunk_8' : List.countP (fun x => data.decompBool x)
    (List.range' 48810 256) = 64 := by
  have hf : (fun x => data.decompBool x) =
      (fun x => decide (data.decompBool x = true)) := by
    funext x
    exact Bool.decide_eq_true.symm
  rw [hf]
  exact dq_chunk_8

private lemma dq_chunk_9' : List.countP (fun x => data.decompBool x)
    (List.range' 49066 256) = 22 := by
  have hf : (fun x => data.decompBool x) =
      (fun x => decide (data.decompBool x = true)) := by
    funext x
    exact Bool.decide_eq_true.symm
  rw [hf]
  exact dq_chunk_9

private lemma dq_chunk_10' : List.countP (fun x => data.decompBool x)
    (List.range' 49322 256) = 83 := by
  have hf : (fun x => data.decompBool x) =
      (fun x => decide (data.decompBool x = true)) := by
    funext x
    exact Bool.decide_eq_true.symm
  rw [hf]
  exact dq_chunk_10

private lemma dq_chunk_11' : List.countP (fun x => data.decompBool x)
    (List.range' 49578 256) = 117 := by
  have hf : (fun x => data.decompBool x) =
      (fun x => decide (data.decompBool x = true)) := by
    funext x
    exact Bool.decide_eq_true.symm
  rw [hf]
  exact dq_chunk_11

private lemma dq_chunk_12' : List.countP (fun x => data.decompBool x)
    (List.range' 49834 256) = 40 := by
  have hf : (fun x => data.decompBool x) =
      (fun x => decide (data.decompBool x = true)) := by
    funext x
    exact Bool.decide_eq_true.symm
  rw [hf]
  exact dq_chunk_12

private lemma dq_chunk_13' : List.countP (fun x => data.decompBool x)
    (List.range' 50090 256) = 77 := by
  have hf : (fun x => data.decompBool x) =
      (fun x => decide (data.decompBool x = true)) := by
    funext x
    exact Bool.decide_eq_true.symm
  rw [hf]
  exact dq_chunk_13

private lemma dq_chunk_14' : List.countP (fun x => data.decompBool x)
    (List.range' 50346 256) = 136 := by
  have hf : (fun x => data.decompBool x) =
      (fun x => decide (data.decompBool x = true)) := by
    funext x
    exact Bool.decide_eq_true.symm
  rw [hf]
  exact dq_chunk_14

private lemma dq_chunk_15' : List.countP (fun x => data.decompBool x)
    (List.range' 50602 256) = 120 := by
  have hf : (fun x => data.decompBool x) =
      (fun x => decide (data.decompBool x = true)) := by
    funext x
    exact Bool.decide_eq_true.symm
  rw [hf]
  exact dq_chunk_15

private lemma dq_chunk_16' : List.countP (fun x => data.decompBool x)
    (List.range' 50858 57) = 7 := by
  have hf : (fun x => data.decompBool x) =
      (fun x => decide (data.decompBool x = true)) := by
    funext x
    exact Bool.decide_eq_true.symm
  rw [hf]
  exact dq_chunk_16

lemma dq_card : data.NS.dq = 1001 := by
  rw [data.dq_count]
  change List.countP (fun x => decide (data.decompBool x = true))
    (List.range' 46762 4153) = 1001
  rw [show 4153 = 256 + 3897 by norm_num, countP_range_add]
  rw [show 3897 = 256 + 3641 by norm_num, countP_range_add]
  rw [show 3641 = 256 + 3385 by norm_num, countP_range_add]
  rw [show 3385 = 256 + 3129 by norm_num, countP_range_add]
  rw [show 3129 = 256 + 2873 by norm_num, countP_range_add]
  rw [show 2873 = 256 + 2617 by norm_num, countP_range_add]
  rw [show 2617 = 256 + 2361 by norm_num, countP_range_add]
  rw [show 2361 = 256 + 2105 by norm_num, countP_range_add]
  rw [show 2105 = 256 + 1849 by norm_num, countP_range_add]
  rw [show 1849 = 256 + 1593 by norm_num, countP_range_add]
  rw [show 1593 = 256 + 1337 by norm_num, countP_range_add]
  rw [show 1337 = 256 + 1081 by norm_num, countP_range_add]
  rw [show 1081 = 256 + 825 by norm_num, countP_range_add]
  rw [show 825 = 256 + 569 by norm_num, countP_range_add]
  rw [show 569 = 256 + 313 by norm_num, countP_range_add]
  rw [show 313 = 256 + 57 by norm_num, countP_range_add]
  norm_num
  rw [dq_chunk_0', dq_chunk_1', dq_chunk_2', dq_chunk_3', dq_chunk_4', dq_chunk_5', dq_chunk_6', dq_chunk_7', dq_chunk_8', dq_chunk_9', dq_chunk_10', dq_chunk_11', dq_chunk_12', dq_chunk_13', dq_chunk_14', dq_chunk_15', dq_chunk_16']

end Paper8Witnesses.Q12Rho3074
