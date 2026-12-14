import Target

theorem greedy_agrees_with_verified_prefix (a b : ℕ → ℕ) (ha : greedySquareRule a)
    (hzero : b 0 = 1) (length : ℕ)
    (hstep : ∀ i, i+1 < length → IsLeast
      {value | 0 < value ∧ (∀ j ≤ i, b j ≠ value) ∧
        IsSquare (greedyDistinctPrimeSum (b i + value))} (b (i+1))) :
    ∀ i, i < length → a i = b i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    cases i with
    | zero => exact ha.1.trans hzero.symm
    | succ i =>
      have hprefix (j : ℕ) (hj : j ≤ i) : a j = b j :=
        ih j (by omega) (by omega)
      have hset :
          {value : ℕ | 0 < value ∧ (∀ j ≤ i, a j ≠ value) ∧
            IsSquare (greedyDistinctPrimeSum (a i + value))} =
          {value : ℕ | 0 < value ∧ (∀ j ≤ i, b j ≠ value) ∧
            IsSquare (greedyDistinctPrimeSum (b i + value))} := by
        ext value
        simp only [Set.mem_ofPred_eq, hprefix i le_rfl]
        constructor <;> rintro ⟨hp, hnew, hsq⟩
        · exact ⟨hp, fun j hj => hprefix j hj ▸ hnew j hj, hsq⟩
        · exact ⟨hp, fun j hj => (hprefix j hj).symm ▸ hnew j hj, hsq⟩
      have hleast := ha.2 i
      rw [hset] at hleast
      exact hleast.unique (hstep i hi)

theorem greedy_step_from_cutoff (b : ℕ → ℕ) (i cutoff : ℕ)
    (hpos : 0 < b (i+1))
    (hnew : ∀ j ≤ i, b j ≠ b (i+1))
    (hsquare : IsSquare (greedyDistinctPrimeSum (b i + b (i+1))))
    (hbelow : ∀ n, 0 < n → n < cutoff → ∃ j ≤ i, b j = n)
    (hwindow : ∀ n, cutoff ≤ n → n < b (i+1) →
      (∃ j ≤ i, b j = n) ∨ ¬ IsSquare (greedyDistinctPrimeSum (b i + n))) :
    IsLeast {n | 0 < n ∧ (∀ j ≤ i, b j ≠ n) ∧
      IsSquare (greedyDistinctPrimeSum (b i + n))} (b (i+1)) := by
  refine ⟨⟨hpos,hnew,hsquare⟩, ?_⟩
  intro n hn
  obtain ⟨hnpos,hnnew,hnsquare⟩ := hn
  by_contra! hlt
  by_cases hb : n < cutoff
  · obtain ⟨j,hj,hval⟩ := hbelow n hnpos hb
    exact hnnew j hj hval
  · rcases hwindow n (by omega) hlt with ⟨j,hj,hval⟩ | hnonsquare
    · exact hnnew j hj hval
    · exact hnonsquare hnsquare
