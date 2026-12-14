import PackedValues
import PackedPositions
import PackedCutoffs
import PackedLower
import PackedUpper
import PackedSums
import Rows

def packedRowValid (i : ℕ) : Bool :=
  greedyRowCheck packedValue packedSum packedPosition packedCutoff packedLower packedUpper i &&
    decide (2 ≤ packedValue i + packedCutoff i ∧ packedUpper i < 777)

def packedRowBatch (start length : ℕ) : Bool :=
  (List.range' start length).all packedRowValid

theorem packedRowBatch_of_append (start m n : ℕ)
    (hm : packedRowBatch start m = true) (hn : packedRowBatch (start+m) n = true) :
    packedRowBatch start (m+n) = true := by
  simp only [packedRowBatch] at *
  rw [← List.range'_append_1, List.all_append, hm, hn]
  rfl
