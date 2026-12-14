import Positions

def greedyRowCheck (b sums pos cutoff lo hi : ℕ → ℕ) (i : ℕ) : Bool :=
  let next := b (i+1)
  let prev := b i
  let lower := lo i
  let upper := hi i
  decide (0 < next ∧ pos next = i+1 ∧
    (lower = 0 ∨ sums (lower-1) < prev+cutoff i) ∧ sums upper = prev+next) &&
  ((List.range' lower (upper-lower)).all fun k =>
    let n := sums k-prev
    decide (pos n ≤ i ∧ b (pos n) = n)) &&
  ((List.range' (cutoff i) (cutoff (i+1)-cutoff i)).all fun n =>
    decide (pos n ≤ i+1 ∧ b (pos n) = n))

theorem greedyRowCheck_sound {b sums pos cutoff lo hi : ℕ → ℕ} {i : ℕ}
    (hc : greedyRowCheck b sums pos cutoff lo hi i = true) :
    (0 < b (i+1) ∧ pos (b (i+1)) = i+1 ∧
      (lo i = 0 ∨ sums (lo i-1) < b i+cutoff i) ∧ sums (hi i) = b i+b (i+1)) ∧
    (∀ k, lo i ≤ k → k < hi i →
      let n := sums k-b i
      pos n ≤ i ∧ b (pos n) = n) ∧
    (∀ n, cutoff i ≤ n → n < cutoff (i+1) → ∃ j ≤ i+1, b j = n) := by
  simp only [greedyRowCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  refine ⟨hc.1.1, ?_, ?_⟩
  · intro k hkl hkh
    have hmem : k ∈ List.range' (lo i) (hi i-lo i) :=
      List.mem_range'_1.mpr ⟨hkl,by omega⟩
    exact of_decide_eq_true (List.all_eq_true.mp hc.1.2 k hmem)
  · intro n hnl hnh
    have hmem : n ∈ List.range' (cutoff i) (cutoff (i+1)-cutoff i) :=
      List.mem_range'_1.mpr ⟨hnl,by omega⟩
    have h := of_decide_eq_true (List.all_eq_true.mp hc.2 n hmem)
    exact ⟨pos n,h.1,h.2⟩
