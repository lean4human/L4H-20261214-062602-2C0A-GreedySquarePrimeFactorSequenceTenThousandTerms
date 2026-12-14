import Target
import FrozenTable

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  rw [frozenTable_eq_packed]
  constructor
  · simp [packedValuesFrom]
  · intro a ha i
    have hi : i.val < (packedValuesFrom 0 10000).length := by
      simpa [packedValuesFrom] using i.isLt
    rw [List.getElem?_toArray, List.getElem?_eq_getElem hi]
    congr 1
    unfold packedValuesFrom at hi ⊢
    rw [List.getElem_map, List.getElem_range'_1, Nat.zero_add]
    exact (packedValue_is_greedy a ha i.val i.isLt).symm
