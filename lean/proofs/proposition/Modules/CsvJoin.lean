import CsvRepr

theorem csvRepr_append {a b : List ℕ} (ha : a ≠ []) (hb : b ≠ []) :
    csvRepr (a ++ b) = csvRepr a ++ "," ++ csvRepr b := by
  unfold csvRepr
  rw [List.map_append, String.intercalate_append_of_ne_nil (by simpa using ha) (by simpa using hb)]

theorem packedValuesFrom_nonempty (start length : ℕ) (h : 0 < length) :
    packedValuesFrom start length ≠ [] := by
  intro he
  have hl := congrArg List.length he
  simp [packedValuesFrom] at hl
  omega

theorem joinCheckedCsv {a b : List String} {start m n : ℕ}
    (ha : a ≠ []) (hb : b ≠ []) (hm : 0 < m) (hn : 0 < n)
    (hea : ",".intercalate a = csvRepr (packedValuesFrom start m))
    (heb : ",".intercalate b = csvRepr (packedValuesFrom (start+m) n)) :
    ",".intercalate (a ++ b) = csvRepr (packedValuesFrom start (m+n)) := by
  rw [String.intercalate_append_of_ne_nil ha hb, hea, heb, ← packedValuesFrom_append]
  exact (csvRepr_append (packedValuesFrom_nonempty _ _ hm) (packedValuesFrom_nonempty _ _ hn)).symm
