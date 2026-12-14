import Sparse

theorem greedy_step_from_positions (b sums pos : ℕ → ℕ)
    {i cutoff lo hi total length : ℕ}
    (hlen : i+1 < length)
    (hinv : ∀ j < length, pos (b j) = j)
    (hsorted : Monotone sums)
    (hcomplete : ∀ s, b i + cutoff ≤ s → s < b i + b (i+1) →
      IsSquare (greedyDistinctPrimeSum s) → ∃ k < total, sums k = s)
    (hlo : lo = 0 ∨ sums (lo-1) < b i + cutoff)
    (hhi : sums hi = b i + b (i+1))
    (hused : ∀ k, lo ≤ k → k < hi →
      let n := sums k - b i
      pos n ≤ i ∧ b (pos n) = n)
    (hpos : 0 < b (i+1))
    (hsquare : IsSquare (greedyDistinctPrimeSum (b i + b (i+1))))
    (hbelow : ∀ n, 0 < n → n < cutoff → ∃ j ≤ i, b j = n) :
    IsLeast {n | 0 < n ∧ (∀ j ≤ i, b j ≠ n) ∧
      IsSquare (greedyDistinctPrimeSum (b i + n))} (b (i+1)) := by
  apply greedy_step_from_sparse_window b sums hsorted hcomplete hlo hhi ?_ hpos ?_ hsquare hbelow
  · intro k hkl hkh
    obtain ⟨hle, heq⟩ := hused k hkl hkh
    exact ⟨_,hle,heq⟩
  · intro j hj heq
    have hleft := hinv j (by omega)
    rw [heq, hinv (i+1) hlen] at hleft
    omega
