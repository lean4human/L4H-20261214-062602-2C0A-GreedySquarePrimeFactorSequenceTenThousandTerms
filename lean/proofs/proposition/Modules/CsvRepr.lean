import FrozenParse
import Std.Data.String.ToNat

theorem repr_digits (n : ℕ) {c : Char} (hc : c ∈ (Nat.repr n).toList) :
    c.isDigit = true := by
  rw [Nat.toList_repr] at hc
  exact Nat.isDigit_of_mem_toDigits (by omega) (by omega) hc

theorem repr_singleByte (n : ℕ) : SingleByte (Nat.repr n).toList := by
  intro c hc
  have hd := repr_digits n hc
  rw [Char.utf8Size_eq_one_iff]
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at hd
  exact UInt32.le_trans hd.2 (by decide +kernel)

theorem comma_not_mem_repr (n : ℕ) : ',' ∉ (Nat.repr n).toList := by
  intro hc
  have h := repr_digits n hc
  contradiction

def csvRepr (ns : List ℕ) : String := ",".intercalate (ns.map Nat.repr)

theorem csvRepr_singleByte (ns : List ℕ) : SingleByte (csvRepr ns).toList := by
  induction ns with
  | nil => simp [SingleByte, csvRepr]
  | cons n ns ih =>
    cases ns with
    | nil => simpa [csvRepr] using repr_singleByte n
    | cons m ns =>
      have he : csvRepr (n :: m :: ns) = Nat.repr n ++ "," ++ csvRepr (m :: ns) := by
        simp only [csvRepr, List.map_cons, String.intercalate_cons_cons]
      rw [he]
      exact singleByte_append_comma (repr_singleByte n) ih

theorem csvValues_csvRepr (ns : List ℕ) : csvValues (csvRepr ns) = ns := by
  induction ns with
  | nil => cbv
  | cons n ns ih =>
    cases ns with
    | nil =>
      have hsplit : (Nat.repr n).toList.splitOn ',' = [(Nat.repr n).toList] :=
        List.splitOn_eq_singleton (comma_not_mem_repr n)
      simp only [csvRepr, List.map_cons, List.map_nil, String.intercalate_singleton,
        csvValues, hsplit, String.ofList_toList, List.filterMap_cons, Nat.toNat?_repr,
        List.filterMap_nil]
    | cons m ns =>
      have he : csvRepr (n :: m :: ns) = csvRepr [n] ++ "," ++ csvRepr (m :: ns) := by
        simp only [csvRepr, List.map_cons, List.map_nil, String.intercalate_singleton,
          String.intercalate_cons_cons]
      have hsplit : (Nat.repr n).toList.splitOn ',' = [(Nat.repr n).toList] :=
        List.splitOn_eq_singleton (comma_not_mem_repr n)
      rw [he, csvValues_append_comma, ih]
      simp only [csvRepr, List.map_cons, List.map_nil, String.intercalate_singleton,
        csvValues, hsplit, String.ofList_toList, List.filterMap_cons, Nat.toNat?_repr,
        List.filterMap_nil, List.singleton_append]
