import Rows
import Target

theorem greedy_square_decision (n : ℕ) :
    IsSquare n ↔ Nat.sqrt n * Nat.sqrt n = n := by
  constructor
  · rintro ⟨m,rfl⟩
    simp
  · intro h
    exact ⟨Nat.sqrt n,h.symm⟩
