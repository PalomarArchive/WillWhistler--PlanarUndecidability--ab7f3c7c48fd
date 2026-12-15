module

public import Undec.Core.Holant.Statement.RawCodeLabelRenamingPlane

/-!
# Holant value after a row-label change

A relabelling may move each row to a different palette index. If the
new indexed row has the same value for every edge assignment, then the
full Holant sum is unchanged. This lemma does not presume that the two
palettes have the same signature-list lengths.
-/

@[expose] public section

namespace Undec.Core.Holant.Statement

/-- Pointwise equality of relabelled row values lifts through the full
finite edge-assignment sum. -/
theorem RawCode.holant_mapLabels
    {K : Type} [CommSemiring K] {d : ℕ}
    (code : RawCode)
    (source target : Palette K d)
    (left right : ℕ → ℕ)
    (hleft : ∀ assignment : Fin code.edgeCount → Fin d,
      ∀ row ∈ code.left,
        rowValue target.left assignment (row.mapLabel left) =
          rowValue source.left assignment row)
    (hright : ∀ assignment : Fin code.edgeCount → Fin d,
      ∀ row ∈ code.right,
        rowValue target.right assignment (row.mapLabel right) =
          rowValue source.right assignment row) :
    holant target (code.mapLabels left right) =
      holant source code := by
  classical
  change
    (∑ assignment : Fin code.edgeCount → Fin d,
      ((code.left.map (Row.mapLabel left)).map
        (rowValue target.left assignment)).prod *
      ((code.right.map (Row.mapLabel right)).map
        (rowValue target.right assignment)).prod) =
    ∑ assignment : Fin code.edgeCount → Fin d,
      (code.left.map (rowValue source.left assignment)).prod *
      (code.right.map (rowValue source.right assignment)).prod
  apply Finset.sum_congr rfl
  intro assignment _
  have hleftMap :
      ((code.left.map (Row.mapLabel left)).map
        (rowValue target.left assignment)) =
      code.left.map (rowValue source.left assignment) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro row hrow
    exact hleft assignment row hrow
  have hrightMap :
      ((code.right.map (Row.mapLabel right)).map
        (rowValue target.right assignment)) =
      code.right.map (rowValue source.right assignment) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro row hrow
    exact hright assignment row hrow
  exact congrArg₂ (· * ·)
    (congrArg List.prod hleftMap)
    (congrArg List.prod hrightMap)

end Undec.Core.Holant.Statement
