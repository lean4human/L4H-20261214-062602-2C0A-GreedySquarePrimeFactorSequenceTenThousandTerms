import PackedAssembly
import Target

def SingleByte (cs : List Char) : Prop := ∀ c ∈ cs, c.utf8Size = 1

theorem rawAdd_singleByte (i : ℕ) {c : Char} (hc : c.utf8Size = 1) :
    (⟨i⟩ : String.Pos.Raw) + c = ⟨i+1⟩ := by
  change String.Pos.Raw.mk (i+c.utf8Size) = _
  rw [hc]

theorem rawGet_singleByte (cs : List Char) (hc : SingleByte cs) (i k : ℕ) :
    String.Pos.Raw.utf8GetAux cs ⟨i⟩ ⟨i+k⟩ = cs[k]?.getD default := by
  induction cs generalizing i k with
  | nil => rfl
  | cons c cs ih =>
    have hhead := hc c (by simp)
    have htail : SingleByte cs := fun a ha => hc a (by simp [ha])
    cases k with
    | zero => simp [String.Pos.Raw.utf8GetAux]
    | succ k =>
      simp only [String.Pos.Raw.utf8GetAux, rawAdd_singleByte _ hhead, String.Pos.Raw.mk.injEq,
        List.getElem?_cons_succ]
      rw [if_neg (by omega : i ≠ i+(k+1))]
      rw [show i+(k+1) = i+1+k by omega]
      exact ih htail (i+1) k

theorem rawExtractTake_singleByte (cs : List Char) (hc : SingleByte cs) (i k : ℕ) :
    String.Pos.Raw.extract.go₂ cs ⟨i⟩ ⟨i+k⟩ = cs.take k := by
  induction cs generalizing i k with
  | nil => simp [String.Pos.Raw.extract.go₂]
  | cons c cs ih =>
    have hhead := hc c (by simp)
    have htail : SingleByte cs := fun a ha => hc a (by simp [ha])
    cases k with
    | zero => simp [String.Pos.Raw.extract.go₂]
    | succ k =>
      simp only [String.Pos.Raw.extract.go₂, rawAdd_singleByte _ hhead,
        String.Pos.Raw.mk.injEq, List.take_succ_cons]
      rw [if_neg (by omega : i ≠ i+(k+1))]
      rw [show i+(k+1) = i+1+k by omega, ih htail]

theorem rawExtractDrop_singleByte (cs : List Char) (hc : SingleByte cs) (i k width : ℕ) :
    String.Pos.Raw.extract.go₁ cs ⟨i⟩ ⟨i+k⟩ ⟨i+k+width⟩ = (cs.drop k).take width := by
  induction cs generalizing i k with
  | nil => simp [String.Pos.Raw.extract.go₁]
  | cons c cs ih =>
    have hhead := hc c (by simp)
    have htail : SingleByte cs := fun a ha => hc a (by simp [ha])
    cases k with
    | zero =>
      simp only [Nat.add_zero, String.Pos.Raw.extract.go₁, if_true, List.drop_zero]
      exact rawExtractTake_singleByte _ hc i width
    | succ k =>
      simp only [String.Pos.Raw.extract.go₁, rawAdd_singleByte _ hhead, String.Pos.Raw.mk.injEq,
        List.drop_succ_cons]
      rw [if_neg (by omega : i ≠ i+(k+1))]
      rw [show i+(k+1) = i+1+k by omega]
      exact ih htail (i+1) k

theorem rawExtract_singleByte (s : String) (hs : SingleByte s.toList) (start width : ℕ) :
    (⟨start⟩ : String.Pos.Raw).extract s ⟨start+width⟩ =
      String.ofList ((s.toList.drop start).take width) := by
  cases width with
  | zero => simp [String.Pos.Raw.extract]
  | succ width =>
    simp only [String.Pos.Raw.extract]
    rw [if_neg (by omega : ¬ start ≥ start+(width+1))]
    simpa using congrArg String.ofList (rawExtractDrop_singleByte s.toList hs 0 start (width+1))

theorem byteSize_ofList_singleByte (cs : List Char) (hc : SingleByte cs) :
    (String.ofList cs).utf8ByteSize = cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hhead := hc c (by simp)
    have htail : SingleByte cs := fun a ha => hc a (by simp [ha])
    rw [String.ofList_cons, String.utf8ByteSize_append, String.utf8ByteSize_singleton, hhead, ih htail]
    simp [Nat.add_comm]

theorem byteSize_singleByte (s : String) (hs : SingleByte s.toList) :
    s.utf8ByteSize = s.toList.length := by
  simpa only [String.ofList_toList] using byteSize_ofList_singleByte s.toList hs

theorem rawGet_at_singleByte (s : String) (hs : SingleByte s.toList) (i : ℕ) :
    (⟨i⟩ : String.Pos.Raw).get s = s.toList[i]?.getD default := by
  unfold String.Pos.Raw.get
  simpa using rawGet_singleByte s.toList hs 0 i
