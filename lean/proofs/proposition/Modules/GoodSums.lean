import ArithmeticAll

def certifiedGoodSum (i : ℕ) : ℕ := greedyGoodSums.getD i 20127

theorem certifiedGoodSum_complete {n : ℕ} (hn : 2 ≤ n) (hn' : n ≤ 20126)
    (hs : IsSquare (greedyDistinctPrimeSum n)) :
    ∃ i < greedyGoodSums.length, certifiedGoodSum i = n := by
  have hm : n ∈ greedyGoodSums := by
    rw [← greedyGoodSumsVerified, squareSumsIn_spec]
    exact ⟨hn, by omega, hs⟩
  obtain ⟨i,hi,hv⟩ := List.mem_iff_getElem.mp hm
  exact ⟨i,hi,(List.getD_eq_getElem _ _ hi).trans hv⟩

theorem certifiedGoodSum_square {i : ℕ} (hi : i < greedyGoodSums.length) :
    IsSquare (greedyDistinctPrimeSum (certifiedGoodSum i)) := by
  have hm : certifiedGoodSum i ∈ greedyGoodSums := by
    unfold certifiedGoodSum
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi
  rw [← greedyGoodSumsVerified, squareSumsIn_spec] at hm
  exact hm.2.2

theorem certifiedGoodSum_monotone : Monotone certifiedGoodSum := by
  have hs : greedyGoodSums.Pairwise (· ≤ ·) := by
    rw [← greedyGoodSumsVerified]
    exact (List.pairwise_le_range' _).filter _
  intro i j hij
  by_cases hj : j < greedyGoodSums.length
  · have hi := lt_of_le_of_lt hij hj
    unfold certifiedGoodSum
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
    rcases lt_or_eq_of_le hij with h | rfl
    · exact hs.rel_getElem_of_lt hi hj h
    · exact le_rfl
  · have hdefault : greedyGoodSums.getD j 20127 = 20127 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none_iff.mpr (by omega : greedyGoodSums.length ≤ j)]
    unfold certifiedGoodSum
    rw [hdefault]
    by_cases hi : i < greedyGoodSums.length
    · rw [List.getD_eq_getElem _ _ hi]
      have hm := List.getElem_mem hi
      have hmem : greedyGoodSums[i] ∈ squareSumsIn 2 20125 :=
        (List.Subset.refl _ : greedyGoodSums ⊆ greedyGoodSums) hm |>
          fun h => (congrArg (Membership.mem · greedyGoodSums[i]) greedyGoodSumsVerified).mpr h
      exact Nat.le_of_lt (squareSumsIn_spec.mp hmem).2.1
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none_iff.mpr (by omega : greedyGoodSums.length ≤ i)]
