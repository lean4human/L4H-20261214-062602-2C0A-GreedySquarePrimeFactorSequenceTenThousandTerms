import Arithmetic

def squareSumsIn (start length : ℕ) : List ℕ :=
  (List.range' start length).filter fun n =>
    let sum := greedyDistinctPrimeSum n
    Nat.sqrt sum * Nat.sqrt sum == sum

theorem squareSumsIn_spec {start length n : ℕ} :
    n ∈ squareSumsIn start length ↔
      start ≤ n ∧ n < start+length ∧ IsSquare (greedyDistinctPrimeSum n) := by
  simp only [squareSumsIn, List.mem_filter, List.mem_range'_1, beq_iff_eq]
  rw [greedy_square_decision]
  tauto
