import Ascii

theorem splitOnAux_comma_model (s : String) (hs : SingleByte s.toList)
    (fuel b i : ℕ) (r : List String) (hbi : b ≤ i) (hi : s.toList.length = i+fuel) :
    String.splitOnAux s "," ⟨b⟩ ⟨i⟩ 0 r =
      r.reverse ++
        ((s.toList.drop i).splitOnPPrepend (· == ',')
          ((s.toList.drop b).take (i-b)).reverse).map String.ofList := by
  induction fuel generalizing b i r with
  | zero =>
    have hi' : s.toList.length = i := by simpa using hi
    have hEnd : (⟨i⟩ : String.Pos.Raw).atEnd s = true := by
      simp [String.Pos.Raw.atEnd, byteSize_singleByte s hs, hi']
    rw [String.splitOnAux, if_pos hEnd, List.drop_eq_nil_iff.mpr (by omega)]
    rw [show i = b+(i-b) by omega, rawExtract_singleByte s hs]
    simp [List.splitOnPPrepend]
  | succ fuel ih =>
    have hn : i < s.toList.length := by omega
    have hEnd : (⟨i⟩ : String.Pos.Raw).atEnd s = false := by
      simp [String.Pos.Raw.atEnd, byteSize_singleByte s hs, Nat.not_le.mpr hn]
    let c := s.toList[i]
    have hc : c.utf8Size = 1 := hs c (List.getElem_mem hn)
    have hGet : (⟨i⟩ : String.Pos.Raw).get s = c := by
      rw [rawGet_at_singleByte s hs, List.getElem?_eq_getElem hn]
      rfl
    have hNext : (⟨i⟩ : String.Pos.Raw).next s = ⟨i+1⟩ := by
      rw [String.Pos.Raw.next, hGet, rawAdd_singleByte i hc]
    have hSep : (0 : String.Pos.Raw).get "," = ',' := by cbv
    have hSepNext : (0 : String.Pos.Raw).next "," = ⟨1⟩ := by cbv
    have hSepEnd : (⟨1⟩ : String.Pos.Raw).atEnd "," = true := by cbv
    have hTail : s.toList.drop i = c :: s.toList.drop (i+1) :=
      List.drop_eq_getElem_cons hn
    have hBase : (⟨b⟩ : String.Pos.Raw).extract s ⟨i⟩ =
        String.ofList ((s.toList.drop b).take (i-b)) := by
      conv_lhs => arg 3; rw [show i = b+(i-b) by omega]
      exact rawExtract_singleByte s hs b (i-b)
    rw [String.splitOnAux, if_neg (by simp [hEnd]), hGet, hSep, hTail]
    by_cases he : c = ','
    · have hm : (c == ',') = true := beq_iff_eq.mpr he
      rw [if_pos hm, hNext, hSepNext, if_pos hSepEnd]
      have hoff : (⟨i+1⟩ : String.Pos.Raw).unoffsetBy ⟨1⟩ = ⟨i⟩ := by
        apply String.Pos.Raw.ext
        simp [String.Pos.Raw.byteIdx_unoffsetBy]
      rw [hoff, hBase]
      rw [ih (i+1) (i+1) _ le_rfl (by omega)]
      rw [List.splitOnPPrepend_cons_pos (p := fun x => x == ',') hm]
      simp only [Nat.sub_self, List.take_zero, List.reverse_nil, List.reverse_cons,
        List.map_cons, List.append_assoc, List.singleton_append, List.reverse_reverse, List.splitOnP]
    · have hm : (c == ',') = false := Bool.eq_false_iff.mpr (fun h => he (beq_iff_eq.mp h))
      rw [if_neg (by simp [hm]), String.Pos.Raw.unoffsetBy_zero, hNext]
      rw [ih b (i+1) r (by omega) (by omega), List.splitOnPPrepend_cons_neg (p := fun x => x == ',') hm]
      have hoff : i+1-b = (i-b)+1 := by omega
      have hDrop : i-b < (s.toList.drop b).length := by
        simp only [List.length_drop]
        omega
      have hlook : (s.toList.drop b)[i-b] = c := by
        simp only [List.getElem_drop]
        congr 1
        omega
      rw [hoff, List.take_succ_eq_append_getElem hDrop, hlook, List.reverse_append]
      rfl

theorem legacySplit_comma (s : String) (hs : SingleByte s.toList) :
    s.splitOn "," = (s.toList.splitOn ',').map String.ofList := by
  have hSep : (("," : String) == "") = false := by cbv
  unfold String.splitOn
  rw [if_neg (by simp [hSep])]
  rw [List.splitOn_eq_splitOnP]
  change String.splitOnAux s "," ⟨0⟩ ⟨0⟩ 0 [] = _

  simpa only [List.splitOnP, List.drop_zero, Nat.sub_self, List.take_zero, List.reverse_nil, List.nil_append] using
    splitOnAux_comma_model s hs s.toList.length 0 0 [] le_rfl (by simp)
