import CommaParser
import PackedAssembly

def csvValues (s : String) : List ℕ :=
  ((s.toList.splitOn ',').map String.ofList).filterMap String.toNat?

theorem csvValues_append_comma (a b : String) :
    csvValues (a ++ "," ++ b) = csvValues a ++ csvValues b := by
  unfold csvValues
  simp only [String.toList_append, List.append_assoc, List.singleton_append, List.map_append,
    List.filterMap_append, show (("," : String).toList = [',']) from rfl]
  rw [List.splitOn_append_cons_self, List.map_append, List.filterMap_append]

theorem singleByte_append_comma {a b : String} (ha : SingleByte a.toList)
    (hb : SingleByte b.toList) : SingleByte (a ++ "," ++ b).toList := by
  intro c hc
  simp only [String.toList_append, show (("," : String).toList = [',']) from rfl,
    List.mem_append, List.mem_singleton] at hc
  rcases hc with (hc | rfl) | hc
  · exact ha c hc
  · decide +kernel
  · exact hb c hc

def packedValuesFrom (start length : ℕ) : List ℕ :=
  (List.range' start length).map packedValue

theorem packedValuesFrom_append (start m n : ℕ) :
    packedValuesFrom start m ++ packedValuesFrom (start+m) n =
      packedValuesFrom start (m+n) := by
  unfold packedValuesFrom
  rw [← List.map_append, List.range'_append_1]
