import AllRows
import Assembly

def packedSumsMatch (start length : ℕ) : Bool :=
  (List.range' start length).all (fun i => packedSum i == certifiedGoodSum i)

theorem packedSumsMatch_append (start m n : ℕ)
    (hm : packedSumsMatch start m = true) (hn : packedSumsMatch (start+m) n = true) :
    packedSumsMatch start (m+n) = true := by
  simp only [packedSumsMatch] at *
  rw [← List.range'_append_1, List.all_append, hm, hn]
  rfl

theorem packedSumsAllMatchLLLLL : packedSumsMatch 0 24 = true := by
  decide +kernel

theorem packedSumsAllMatchLLLLR : packedSumsMatch 24 24 = true := by
  decide +kernel

theorem packedSumsAllMatchLLLL : packedSumsMatch 0 48 = true :=
  packedSumsMatch_append 0 24 24 packedSumsAllMatchLLLLL packedSumsAllMatchLLLLR

theorem packedSumsAllMatchLLLRL : packedSumsMatch 48 24 = true := by
  decide +kernel

theorem packedSumsAllMatchLLLRR : packedSumsMatch 72 25 = true := by
  decide +kernel

theorem packedSumsAllMatchLLLR : packedSumsMatch 48 49 = true :=
  packedSumsMatch_append 48 24 25 packedSumsAllMatchLLLRL packedSumsAllMatchLLLRR

theorem packedSumsAllMatchLLL : packedSumsMatch 0 97 = true :=
  packedSumsMatch_append 0 48 49 packedSumsAllMatchLLLL packedSumsAllMatchLLLR

theorem packedSumsAllMatchLLRLL : packedSumsMatch 97 24 = true := by
  decide +kernel

theorem packedSumsAllMatchLLRLR : packedSumsMatch 121 24 = true := by
  decide +kernel

theorem packedSumsAllMatchLLRL : packedSumsMatch 97 48 = true :=
  packedSumsMatch_append 97 24 24 packedSumsAllMatchLLRLL packedSumsAllMatchLLRLR

theorem packedSumsAllMatchLLRRL : packedSumsMatch 145 24 = true := by
  decide +kernel

theorem packedSumsAllMatchLLRRR : packedSumsMatch 169 25 = true := by
  decide +kernel

theorem packedSumsAllMatchLLRR : packedSumsMatch 145 49 = true :=
  packedSumsMatch_append 145 24 25 packedSumsAllMatchLLRRL packedSumsAllMatchLLRRR

theorem packedSumsAllMatchLLR : packedSumsMatch 97 97 = true :=
  packedSumsMatch_append 97 48 49 packedSumsAllMatchLLRL packedSumsAllMatchLLRR

theorem packedSumsAllMatchLL : packedSumsMatch 0 194 = true :=
  packedSumsMatch_append 0 97 97 packedSumsAllMatchLLL packedSumsAllMatchLLR

theorem packedSumsAllMatchLRLLL : packedSumsMatch 194 24 = true := by
  decide +kernel

theorem packedSumsAllMatchLRLLR : packedSumsMatch 218 24 = true := by
  decide +kernel

theorem packedSumsAllMatchLRLL : packedSumsMatch 194 48 = true :=
  packedSumsMatch_append 194 24 24 packedSumsAllMatchLRLLL packedSumsAllMatchLRLLR

theorem packedSumsAllMatchLRLRL : packedSumsMatch 242 24 = true := by
  decide +kernel

theorem packedSumsAllMatchLRLRR : packedSumsMatch 266 25 = true := by
  decide +kernel

theorem packedSumsAllMatchLRLR : packedSumsMatch 242 49 = true :=
  packedSumsMatch_append 242 24 25 packedSumsAllMatchLRLRL packedSumsAllMatchLRLRR

theorem packedSumsAllMatchLRL : packedSumsMatch 194 97 = true :=
  packedSumsMatch_append 194 48 49 packedSumsAllMatchLRLL packedSumsAllMatchLRLR

theorem packedSumsAllMatchLRRLL : packedSumsMatch 291 24 = true := by
  decide +kernel

theorem packedSumsAllMatchLRRLR : packedSumsMatch 315 24 = true := by
  decide +kernel

theorem packedSumsAllMatchLRRL : packedSumsMatch 291 48 = true :=
  packedSumsMatch_append 291 24 24 packedSumsAllMatchLRRLL packedSumsAllMatchLRRLR

theorem packedSumsAllMatchLRRRL : packedSumsMatch 339 24 = true := by
  decide +kernel

theorem packedSumsAllMatchLRRRR : packedSumsMatch 363 25 = true := by
  decide +kernel

theorem packedSumsAllMatchLRRR : packedSumsMatch 339 49 = true :=
  packedSumsMatch_append 339 24 25 packedSumsAllMatchLRRRL packedSumsAllMatchLRRRR

theorem packedSumsAllMatchLRR : packedSumsMatch 291 97 = true :=
  packedSumsMatch_append 291 48 49 packedSumsAllMatchLRRL packedSumsAllMatchLRRR

theorem packedSumsAllMatchLR : packedSumsMatch 194 194 = true :=
  packedSumsMatch_append 194 97 97 packedSumsAllMatchLRL packedSumsAllMatchLRR

theorem packedSumsAllMatchL : packedSumsMatch 0 388 = true :=
  packedSumsMatch_append 0 194 194 packedSumsAllMatchLL packedSumsAllMatchLR

theorem packedSumsAllMatchRLLLL : packedSumsMatch 388 24 = true := by
  decide +kernel

theorem packedSumsAllMatchRLLLR : packedSumsMatch 412 24 = true := by
  decide +kernel

theorem packedSumsAllMatchRLLL : packedSumsMatch 388 48 = true :=
  packedSumsMatch_append 388 24 24 packedSumsAllMatchRLLLL packedSumsAllMatchRLLLR

theorem packedSumsAllMatchRLLRL : packedSumsMatch 436 24 = true := by
  decide +kernel

theorem packedSumsAllMatchRLLRR : packedSumsMatch 460 25 = true := by
  decide +kernel

theorem packedSumsAllMatchRLLR : packedSumsMatch 436 49 = true :=
  packedSumsMatch_append 436 24 25 packedSumsAllMatchRLLRL packedSumsAllMatchRLLRR

theorem packedSumsAllMatchRLL : packedSumsMatch 388 97 = true :=
  packedSumsMatch_append 388 48 49 packedSumsAllMatchRLLL packedSumsAllMatchRLLR

theorem packedSumsAllMatchRLRLL : packedSumsMatch 485 24 = true := by
  decide +kernel

theorem packedSumsAllMatchRLRLR : packedSumsMatch 509 24 = true := by
  decide +kernel

theorem packedSumsAllMatchRLRL : packedSumsMatch 485 48 = true :=
  packedSumsMatch_append 485 24 24 packedSumsAllMatchRLRLL packedSumsAllMatchRLRLR

theorem packedSumsAllMatchRLRRL : packedSumsMatch 533 24 = true := by
  decide +kernel

theorem packedSumsAllMatchRLRRR : packedSumsMatch 557 25 = true := by
  decide +kernel

theorem packedSumsAllMatchRLRR : packedSumsMatch 533 49 = true :=
  packedSumsMatch_append 533 24 25 packedSumsAllMatchRLRRL packedSumsAllMatchRLRRR

theorem packedSumsAllMatchRLR : packedSumsMatch 485 97 = true :=
  packedSumsMatch_append 485 48 49 packedSumsAllMatchRLRL packedSumsAllMatchRLRR

theorem packedSumsAllMatchRL : packedSumsMatch 388 194 = true :=
  packedSumsMatch_append 388 97 97 packedSumsAllMatchRLL packedSumsAllMatchRLR

theorem packedSumsAllMatchRRLLL : packedSumsMatch 582 24 = true := by
  decide +kernel

theorem packedSumsAllMatchRRLLR : packedSumsMatch 606 24 = true := by
  decide +kernel

theorem packedSumsAllMatchRRLL : packedSumsMatch 582 48 = true :=
  packedSumsMatch_append 582 24 24 packedSumsAllMatchRRLLL packedSumsAllMatchRRLLR

theorem packedSumsAllMatchRRLRL : packedSumsMatch 630 24 = true := by
  decide +kernel

theorem packedSumsAllMatchRRLRR : packedSumsMatch 654 25 = true := by
  decide +kernel

theorem packedSumsAllMatchRRLR : packedSumsMatch 630 49 = true :=
  packedSumsMatch_append 630 24 25 packedSumsAllMatchRRLRL packedSumsAllMatchRRLRR

theorem packedSumsAllMatchRRL : packedSumsMatch 582 97 = true :=
  packedSumsMatch_append 582 48 49 packedSumsAllMatchRRLL packedSumsAllMatchRRLR

theorem packedSumsAllMatchRRRLL : packedSumsMatch 679 24 = true := by
  decide +kernel

theorem packedSumsAllMatchRRRLR : packedSumsMatch 703 25 = true := by
  decide +kernel

theorem packedSumsAllMatchRRRL : packedSumsMatch 679 49 = true :=
  packedSumsMatch_append 679 24 25 packedSumsAllMatchRRRLL packedSumsAllMatchRRRLR

theorem packedSumsAllMatchRRRRL : packedSumsMatch 728 24 = true := by
  decide +kernel

theorem packedSumsAllMatchRRRRR : packedSumsMatch 752 25 = true := by
  decide +kernel

theorem packedSumsAllMatchRRRR : packedSumsMatch 728 49 = true :=
  packedSumsMatch_append 728 24 25 packedSumsAllMatchRRRRL packedSumsAllMatchRRRRR

theorem packedSumsAllMatchRRR : packedSumsMatch 679 98 = true :=
  packedSumsMatch_append 679 49 49 packedSumsAllMatchRRRL packedSumsAllMatchRRRR

theorem packedSumsAllMatchRR : packedSumsMatch 582 195 = true :=
  packedSumsMatch_append 582 97 98 packedSumsAllMatchRRL packedSumsAllMatchRRR

theorem packedSumsAllMatchR : packedSumsMatch 388 389 = true :=
  packedSumsMatch_append 388 194 195 packedSumsAllMatchRL packedSumsAllMatchRR

theorem packedSumsAllMatch : packedSumsMatch 0 777 = true :=
  packedSumsMatch_append 0 388 389 packedSumsAllMatchL packedSumsAllMatchR


theorem greedyGoodSums_length : greedyGoodSums.length = 777 := by decide +kernel

theorem packedSum_eq_certifiedGoodSum : packedSum = certifiedGoodSum := by
  funext i
  by_cases hi : i < 777
  · have h := List.all_eq_true.mp packedSumsAllMatch i
      (List.mem_range'_1.mpr ⟨Nat.zero_le _, by simpa using hi⟩)
    exact beq_iff_eq.mp h
  · unfold packedSum certifiedGoodSum
    have hlen : greedyGoodSums.length ≤ i := by rw [greedyGoodSums_length]; omega
    simp [hi, List.getD_eq_getElem?_getD, List.getElem?_eq_none_iff.mpr hlen]

theorem packedValue_is_greedy (a : ℕ → ℕ) (ha : greedySquareRule a) :
    ∀ i < 10000, a i = packedValue i := by
  apply greedy_table_from_certificates packedValue packedPosition packedCutoff packedLower packedUpper
  · decide +kernel
  · decide +kernel
  · intro n hn hl
    have hb : packedValue 0 = 1 := by decide +kernel
    have hc : packedCutoff 0 = 2 := by decide +kernel
    omega
  · intro i hi
    have h := packedRowValid_all hi
    unfold packedRowValid at h
    rw [packedSum_eq_certifiedGoodSum] at h
    rw [greedyGoodSums_length]
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using h
  · exact ha
