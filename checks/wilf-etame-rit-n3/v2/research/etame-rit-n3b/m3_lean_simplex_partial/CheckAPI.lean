import Dev
def mask (n : Fin 3 → ℤ) : ℕ :=
  (if 0 ≤ n 0 then 1 else 0) + (if 0 ≤ n 1 then 2 else 0) + (if 0 ≤ n 2 then 4 else 0)
example (a b c : ℕ) : mask ![-(a:ℤ)-1, -(b:ℤ)-1, -(c:ℤ)-1] = 0 := by
  simp [mask]
  repeat (split_ifs with h)
  all_goals omega
example (a : ℕ) (b c : ℕ) : mask ![(a:ℤ), -(b:ℤ)-1, -(c:ℤ)-1] = 1 := by
  simp [mask]
  repeat (split_ifs with h)
  all_goals omega
example (a b c : ℕ) : mask ![(a:ℤ),(b:ℤ),(c:ℤ)] = 7 := by
  simp [mask]
