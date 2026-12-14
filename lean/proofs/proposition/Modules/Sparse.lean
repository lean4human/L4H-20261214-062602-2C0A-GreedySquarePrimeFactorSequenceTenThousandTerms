import Induction

theorem greedy_step_from_sparse_window (b sums : ℕ → ℕ)
    {i cutoff lo hi total : ℕ}
    (hsorted : Monotone sums)
    (hcomplete : ∀ s, b i + cutoff ≤ s → s < b i + b (i+1) →
      IsSquare (greedyDistinctPrimeSum s) → ∃ k < total, sums k = s)
    (hlo : lo = 0 ∨ sums (lo-1) < b i + cutoff)
    (hhi : sums hi = b i + b (i+1))
    (hused : ∀ k, lo ≤ k → k < hi → ∃ j ≤ i, b j = sums k - b i)
    (hpos : 0 < b (i+1))
    (hnew : ∀ j ≤ i, b j ≠ b (i+1))
    (hsquare : IsSquare (greedyDistinctPrimeSum (b i + b (i+1))))
    (hbelow : ∀ n, 0 < n → n < cutoff → ∃ j ≤ i, b j = n) :
    IsLeast {n | 0 < n ∧ (∀ j ≤ i, b j ≠ n) ∧
      IsSquare (greedyDistinctPrimeSum (b i + n))} (b (i+1)) := by
  apply greedy_step_from_cutoff b i cutoff hpos hnew hsquare hbelow
  intro n hlow hhigh
  by_cases hs : IsSquare (greedyDistinctPrimeSum (b i+n))
  · obtain ⟨k, _, hk⟩ := hcomplete (b i+n) (by omega) (by omega) hs
    have hkl : lo ≤ k := by
      rcases hlo with rfl | hlo
      · exact Nat.zero_le _
      · by_contra! h
        have hm := hsorted (show k ≤ lo-1 by omega)
        omega
    have hkh : k < hi := by
      by_contra! h
      have hm := hsorted h
      omega
    obtain ⟨j,hj,hej⟩ := hused k hkl hkh
    exact Or.inl ⟨j,hj,by omega⟩
  · exact Or.inr hs

theorem greedy_cutoffs_sound (b cutoff : ℕ → ℕ) {length : ℕ}
    (hzero : ∀ n, 0 < n → n < cutoff 0 → b 0 = n)
    (hcheck : ∀ i, i+1 < length → ∀ n, 0 < n → cutoff i ≤ n → n < cutoff (i+1) →
      ∃ j ≤ i+1, b j = n) :
    ∀ i, i < length → ∀ n, 0 < n → n < cutoff i → ∃ j ≤ i, b j = n := by
  intro i
  induction i with
  | zero =>
    intro _ n hn hl
    exact ⟨0, le_rfl, hzero n hn hl⟩
  | succ i ih =>
    intro hi n hn hl
    by_cases hprev : n < cutoff i
    · obtain ⟨j,hj,hval⟩ := ih (by omega) n hn hprev
      exact ⟨j,by omega,hval⟩
    · exact hcheck i hi n hn (by omega) hl
