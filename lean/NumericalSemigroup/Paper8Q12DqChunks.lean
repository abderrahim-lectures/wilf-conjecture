import NumericalSemigroup.Paper8Q12Data

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
open NumericalSemigroup
namespace Paper8Witnesses.Q12Rho3074

lemma dq_chunk_0 : List.countP (fun x => decide (data.decompBool x = true))
    (List.range' 46762 256) = 59 := by decide

lemma dq_chunk_1 : List.countP (fun x => decide (data.decompBool x = true))
    (List.range' 47018 256) = 25 := by decide

lemma dq_chunk_2 : List.countP (fun x => decide (data.decompBool x = true))
    (List.range' 47274 256) = 7 := by decide

lemma dq_chunk_3 : List.countP (fun x => decide (data.decompBool x = true))
    (List.range' 47530 256) = 43 := by decide

lemma dq_chunk_4 : List.countP (fun x => decide (data.decompBool x = true))
    (List.range' 47786 256) = 73 := by decide

lemma dq_chunk_5 : List.countP (fun x => decide (data.decompBool x = true))
    (List.range' 48042 256) = 7 := by decide

lemma dq_chunk_6 : List.countP (fun x => decide (data.decompBool x = true))
    (List.range' 48298 256) = 29 := by decide

lemma dq_chunk_7 : List.countP (fun x => decide (data.decompBool x = true))
    (List.range' 48554 256) = 92 := by decide

lemma dq_chunk_8 : List.countP (fun x => decide (data.decompBool x = true))
    (List.range' 48810 256) = 64 := by decide

lemma dq_chunk_9 : List.countP (fun x => decide (data.decompBool x = true))
    (List.range' 49066 256) = 22 := by decide

lemma dq_chunk_10 : List.countP (fun x => decide (data.decompBool x = true))
    (List.range' 49322 256) = 83 := by decide

lemma dq_chunk_11 : List.countP (fun x => decide (data.decompBool x = true))
    (List.range' 49578 256) = 117 := by decide

lemma dq_chunk_12 : List.countP (fun x => decide (data.decompBool x = true))
    (List.range' 49834 256) = 40 := by decide

lemma dq_chunk_13 : List.countP (fun x => decide (data.decompBool x = true))
    (List.range' 50090 256) = 77 := by decide

lemma dq_chunk_14 : List.countP (fun x => decide (data.decompBool x = true))
    (List.range' 50346 256) = 136 := by decide

lemma dq_chunk_15 : List.countP (fun x => decide (data.decompBool x = true))
    (List.range' 50602 256) = 120 := by decide

lemma dq_chunk_16 : List.countP (fun x => decide (data.decompBool x = true))
    (List.range' 50858 57) = 7 := by decide

end Paper8Witnesses.Q12Rho3074
