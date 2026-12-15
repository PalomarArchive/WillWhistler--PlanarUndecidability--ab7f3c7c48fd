module

public import Undec.Core.Holant.Statement.RawCodeEncoding

/-!
# A structural upper bound for serialized bipartite rows

If labels are bounded and edge names lie in `Fin edgeCount`, the official
statement encoding has length bounded by a quadratic expression in the
number of rows and port entries. The bound is deliberately in terms of
structural fields so a numeric shape recovery can use it directly.
-/

@[expose] public section

namespace Undec.Core.Holant.Statement

/-- Every edge index needs at most `edgeCount` binary digits; the list
framing adds one delimiter per port and two outer delimiters. -/
theorem encodePortList_length_le_structure
    {edgeCount : ℕ} (ports : List (Fin edgeCount)) :
    (encodeList (fun edge : Fin edgeCount => encodeNat edge.val)
      ports).length ≤
      2 + (edgeCount + 1) * ports.length := by
  induction ports with
  | nil =>
      simp [encodeList_length]
  | cons edge ports ih =>
      rw [encodeList_length_cons]
      have hindex := encodeNat_length_le_self_add_one edge.val
      simp only [List.length_cons, Nat.mul_succ]
      omega

/-- A row's label and port table have an explicit structural size bound. -/
theorem encodeRow_length_le_structure
    {edgeCount labelBound : ℕ}
    (row : Row edgeCount) (hlabel : row.label ≤ labelBound) :
    (encodeRow row).length ≤
      6 + labelBound + (edgeCount + 1) * row.ports.length := by
  rw [encodeRow_length]
  have hlabelSize := encodeNat_length_le_self_add_one row.label
  have hports := encodePortList_length_le_structure row.ports
  omega

/-- A row list has one delimiter per row, plus the sizes of its labels
and port tables. -/
theorem encodeRows_length_le_structure
    {edgeCount labelBound : ℕ}
    (rows : List (Row edgeCount))
    (hlabels : ∀ row ∈ rows, row.label ≤ labelBound) :
    (encodeList encodeRow rows).length ≤
      2 + (7 + labelBound) * rows.length +
        (edgeCount + 1) * (sidePorts rows).length := by
  induction rows with
  | nil =>
      simp [encodeList_length, sidePorts]
  | cons row rows ih =>
      have hrow := encodeRow_length_le_structure row
        (hlabels row (List.mem_cons_self))
      have htail := ih (by
        intro item hitem
        exact hlabels item (List.mem_cons_of_mem row hitem))
      rw [encodeList_length_cons]
      simp only [List.length_cons, sidePorts, List.flatMap_cons,
        List.length_append, Nat.mul_succ, Nat.mul_add] at *
      omega

/-- The official raw-code word has quadratic growth in edge count,
vertex-row count, and total port entries when labels are bounded. -/
theorem encodeRawCode_length_le_structure
    (code : RawCode) (labelBound : ℕ)
    (hleft : ∀ row ∈ code.left, row.label ≤ labelBound)
    (hright : ∀ row ∈ code.right, row.label ≤ labelBound) :
    (encodeRawCode code).length ≤
      9 + code.edgeCount +
        (7 + labelBound) *
          (code.left.length + code.right.length) +
        (code.edgeCount + 1) *
          ((sidePorts code.left).length +
            (sidePorts code.right).length) := by
  rw [encodeRawCode_length]
  have hedge := encodeNat_length_le_self_add_one code.edgeCount
  have hl := encodeRows_length_le_structure code.left hleft
  have hr := encodeRows_length_le_structure code.right hright
  simp only [Nat.mul_add] at *
  omega

end Undec.Core.Holant.Statement
