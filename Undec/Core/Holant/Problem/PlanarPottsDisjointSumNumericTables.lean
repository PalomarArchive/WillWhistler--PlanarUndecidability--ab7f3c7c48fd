module

public import Undec.Core.Holant.Problem.PlanarPottsDisjointSumJoin
public import Undec.Core.Holant.Problem.PlanarPottsDartExpansionNumeric
public import Undec.Core.Holant.Problem.PlanarPottsVertexCornerNumericTables
public import Undec.Core.Holant.Complexity.Structured.AdditionRow

/-!
# Numeric tables for a disjoint numbered plane-map sum

The left dart interval is unchanged. Every successor in the right
interval is shifted by the length of the left rotation row. This
total list operation is the table stage before the cross-component
vertex join and its official public-word serializer.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts

open Undec.Core.Holant.Source

/-- Total numeric successor tables for the numbered disjoint sum. -/
def disjointSumNumericTables
    (left right : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let offset := left.1.length
  (left.1 ++ right.1.map (offset + ·),
    left.2 ++ right.2.map (offset + ·))

/-- Numeric successor rows of any closed map, including a temporary
disconnected map before its first cross-component join. -/
def rawPottsTables (code : MapCode) : List ℕ × List ℕ :=
  (List.ofFn (fun dart : Fin code.dartCount => (code.rotation dart).val),
    List.ofFn (fun dart : Fin code.dartCount => (code.pairing dart).val))

@[simp] theorem rawPottsTables_input (input : PlanarPottsInput) :
    rawPottsTables input.val = numericPottsTables input := rfl

private theorem sumAction_numericTable {n m : ℕ}
    (left : Fin n → Fin n) (right : Fin m → Fin m) :
    List.ofFn (fun dart : Fin (n + m) =>
      (MapCode.sumAction left right dart).val) =
    List.ofFn (fun dart : Fin n => (left dart).val) ++
      (List.ofFn (fun dart : Fin m => (right dart).val)).map
        (n + ·) := by
  rw [List.ofFn_add]
  congr 1
  · congr 1
    funext index
    have hcast :
        Fin.castLE (by omega : n ≤ n + m) index =
          Fin.castAdd m index := Fin.ext rfl
    rw [hcast]
    simp [MapCode.sumAction,
      finSumFinEquiv_symm_apply_castAdd]
  · apply List.ext_getElem
    · simp
    · intro index hleft hright
      have hi : index < m := by simpa using hleft
      simp [MapCode.sumAction]

/-- The total list operation equals the two literal successor tables
of the disjoint map. No planarity premise is needed for this numeric
identity. -/
theorem disjointSumNumericTables_correct
    (left right : PlanarPottsInput) :
    disjointSumNumericTables
        (numericPottsTables left) (numericPottsTables right) =
      rawPottsTables (left.val.disjointSum right.val) := by
  apply Prod.ext
  · simpa only [disjointSumNumericTables, numericPottsTables,
      MapCode.disjointSum, rawPottsTables, List.length_ofFn] using
      (sumAction_numericTable left.val.rotation right.val.rotation).symm
  · simpa only [disjointSumNumericTables, numericPottsTables,
      MapCode.disjointSum, rawPottsTables, List.length_ofFn] using
      (sumAction_numericTable left.val.pairing right.val.pairing).symm

/-- The disjoint-sum table identity does not require either map to
be connected or planar. This form can print the complete inventory
before its finite list of physical joins. -/
theorem disjointSumNumericTables_raw
    (left right : MapCode) :
    disjointSumNumericTables
        (rawPottsTables left) (rawPottsTables right) =
      rawPottsTables (left.disjointSum right) := by
  apply Prod.ext
  · simpa only [disjointSumNumericTables, MapCode.disjointSum,
      rawPottsTables, List.length_ofFn] using
      (sumAction_numericTable left.rotation right.rotation).symm
  · simpa only [disjointSumNumericTables, MapCode.disjointSum,
      rawPottsTables, List.length_ofFn] using
      (sumAction_numericTable left.pairing right.pairing).symm

/-- The same total numeric vertex-join operation works on a
disconnected temporary map; same-face geometry is needed only to
prove planarity, not to print the successor tables. -/
theorem joinVertexNumericTables_raw
    (code : MapCode) (hwell : code.WellFormed)
    (first second : Fin code.dartCount) (hdistinct : first ≠ second) :
    joinVertexNumericTables first.val second.val
        (rawPottsTables code) =
      rawPottsTables (code.joinVertexCorners first second) := by
  apply Prod.ext
  · simpa [joinVertexNumericTables, rawPottsTables] using
      (joinVertexRotationTable_eq_two_sets code hwell
        first second hdistinct).symm
  · rfl

end Undec.Core.Holant.Problem.Potts
