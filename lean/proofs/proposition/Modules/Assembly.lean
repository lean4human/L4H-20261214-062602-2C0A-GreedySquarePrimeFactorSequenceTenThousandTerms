import GoodSums
import Rows

theorem greedy_table_from_certificates (b pos cutoff lo hi : ℕ → ℕ)
    (hzero : b 0 = 1) (hpzero : pos (b 0) = 0) (hc0 : ∀ n, 0 < n → n < cutoff 0 → b 0 = n)
    (hrows : ∀ i, i < 9999 →
      greedyRowCheck b certifiedGoodSum pos cutoff lo hi i = true ∧
      2 ≤ b i + cutoff i ∧ hi i < greedyGoodSums.length) :
    ∀ a : ℕ → ℕ, greedySquareRule a → ∀ i < 10000, a i = b i := by
  have hInv : ∀ j < 10000, pos (b j) = j := by
    intro j hj
    cases j with
    | zero => exact hpzero
    | succ k =>
      exact (greedyRowCheck_sound (hrows k (by omega)).1).1.2.1
  have hBelow := greedy_cutoffs_sound b cutoff (length := 10000) hc0
    (fun i hi n _ hn hcut => (greedyRowCheck_sound (hrows i (by omega)).1).2.2 n hn hcut)
  intro a ha
  apply greedy_agrees_with_verified_prefix a b ha hzero 10000
  intro i hi'
  obtain ⟨hc, hmin, hbound⟩ := hrows i (by omega)
  obtain ⟨⟨hpos, _, hlo, hhi⟩, hused, _⟩ := greedyRowCheck_sound hc
  have hMem : certifiedGoodSum (hi i) ∈ greedyGoodSums := by
    unfold certifiedGoodSum
    rw [List.getD_eq_getElem _ _ hbound]
    exact List.getElem_mem hbound
  have hInterval := squareSumsIn_spec.mp
    ((congrArg (Membership.mem · (certifiedGoodSum (hi i))) greedyGoodSumsVerified).mpr hMem)
  rw [hhi] at hInterval
  exact greedy_step_from_positions b certifiedGoodSum pos hi' hInv certifiedGoodSum_monotone
    (fun s hs hs' hsq => certifiedGoodSum_complete (by omega) (by omega) hsq)
    hlo hhi hused hpos hInterval.2.2 (hBelow i (by omega))
