module

public import Undec.Core.Holant.Bridge.ChallengePaletteRawRecoveryPlanarity

/-!
# Vertex numbering of a recovered statement code

Rows enumerate all original side-tagged vertices, including nullary ones.
The explicit vertex equivalence below identifies the two row families with
the original numeric vertex table and preserves their source-palette labels
and arities. These facts are independent of planarity and prepare the exact
Holant evaluation bridge.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Diagram

/-- A recovered left or right row names exactly one original vertex. -/
noncomputable def recoveredVertexEquiv
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (hclosed : code.shape.boundaryCount = 0)
    (hbipartite : BipartiteEdges code) :
    let raw := recoverClosedRawCode code hwell hclosed hbipartite
    Fin (raw.left.length + raw.right.length) ≃
      Fin code.shape.vertexCount := by
  let raw := recoverClosedRawCode code hwell hclosed hbipartite
  have hrows := recoverClosedRawCode_rowCounts code hwell hclosed hbipartite
  let left : Fin raw.left.length ≃
      {vertex : Fin code.shape.vertexCount //
        labelledVertexSide code vertex = false} :=
    (Equiv.cast (congrArg Fin hrows.1)).trans
      (labelledSideVertexEquiv code false).symm
  let right : Fin raw.right.length ≃
      {vertex : Fin code.shape.vertexCount //
        labelledVertexSide code vertex = true} :=
    (Equiv.cast (congrArg Fin hrows.2)).trans
      (labelledSideVertexEquiv code true).symm
  exact finSumFinEquiv.symm.trans
    ((Equiv.sumCongr left right).trans
      (code.shape.splitVerticesByColour (labelledVertexSide code)).symm)

/-- A left row maps to the corresponding false-side vertex. -/
theorem recoveredVertexEquiv_left
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (hclosed : code.shape.boundaryCount = 0)
    (hbipartite : BipartiteEdges code)
    (index : Fin (recoverClosedRawCode code hwell hclosed hbipartite).left.length) :
    (recoveredVertexEquiv code hwell hclosed hbipartite)
      (Fin.castAdd
        (recoverClosedRawCode code hwell hclosed hbipartite).right.length index) =
      ((labelledSideVertexEquiv code false).symm
        (Fin.cast (recoverClosedRawCode_rowCounts code hwell hclosed
          hbipartite).1 index)).val := by
  simp [recoveredVertexEquiv, finSumFinEquiv_symm_apply_castAdd,
    ShapeCode.splitVerticesByColour]
  apply congrArg
  apply congrArg
  apply Fin.ext
  rw [← Fin.cast_eq_cast]

/-- A right row maps to the corresponding true-side vertex. -/
theorem recoveredVertexEquiv_right
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (hclosed : code.shape.boundaryCount = 0)
    (hbipartite : BipartiteEdges code)
    (index : Fin (recoverClosedRawCode code hwell hclosed hbipartite).right.length) :
    (recoveredVertexEquiv code hwell hclosed hbipartite)
      (Fin.natAdd
        (recoverClosedRawCode code hwell hclosed hbipartite).left.length index) =
      ((labelledSideVertexEquiv code true).symm
        (Fin.cast (recoverClosedRawCode_rowCounts code hwell hclosed
          hbipartite).2 index)).val := by
  simp [recoveredVertexEquiv, finSumFinEquiv_symm_apply_natAdd,
    ShapeCode.splitVerticesByColour]
  apply congrArg
  apply congrArg
  apply Fin.ext
  rw [← Fin.cast_eq_cast]

/-- The recovered row lookup agrees with the original false-side vertex. -/
theorem recoveredLeftRow_get
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (hclosed : code.shape.boundaryCount = 0)
    (hbipartite : BipartiteEdges code)
    (index : Fin (recoverClosedRawCode code hwell hclosed hbipartite).left.length) :
    let hrows := (recoverClosedRawCode_rowCounts code hwell hclosed hbipartite).1
    (recoverClosedRawCode code hwell hclosed hbipartite).left.get index =
      recoverFalseRow code
        ((labelledSideVertexEquiv code false).symm (Fin.cast hrows index)) := by
  dsimp only
  have h := recoverClosedRawCode_left_get code hwell hclosed hbipartite
    (Fin.cast (recoverClosedRawCode_rowCounts code hwell hclosed hbipartite).1
      index)
  simpa using h

/-- The analogous lookup on true-side rows. -/
theorem recoveredRightRow_get
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (hclosed : code.shape.boundaryCount = 0)
    (hbipartite : BipartiteEdges code)
    (index : Fin (recoverClosedRawCode code hwell hclosed hbipartite).right.length) :
    let hrows := (recoverClosedRawCode_rowCounts code hwell hclosed hbipartite).2
    (recoverClosedRawCode code hwell hclosed hbipartite).right.get index =
      recoverTrueRow code hwell hclosed hbipartite
        ((labelledSideVertexEquiv code true).symm (Fin.cast hrows index)) := by
  dsimp only
  have h := recoverClosedRawCode_right_get code hwell hclosed hbipartite
    (Fin.cast (recoverClosedRawCode_rowCounts code hwell hclosed hbipartite).2
      index)
  simpa using h

/-- A recovered left row retains its Boolean side and palette index. -/
theorem recoveredLeftLabel
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (hclosed : code.shape.boundaryCount = 0)
    (hbipartite : BipartiteEdges code)
    (index : Fin (recoverClosedRawCode code hwell hclosed hbipartite).left.length) :
    let raw := recoverClosedRawCode code hwell hclosed hbipartite
    let E := recoveredVertexEquiv code hwell hclosed hbipartite
    code.signatureCode (E (Fin.castAdd raw.right.length index)) =
      (false, (raw.left.get index).label) := by
  dsimp only
  rw [recoveredVertexEquiv_left]
  rw [recoveredLeftRow_get]
  let vertex := (labelledSideVertexEquiv code false).symm
    (Fin.cast (recoverClosedRawCode_rowCounts code hwell hclosed hbipartite).1
      index)
  have hside : (code.signatureCode vertex.val).1 = false := vertex.property
  exact Prod.ext hside rfl

/-- A recovered right row retains its Boolean side and palette index. -/
theorem recoveredRightLabel
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (hclosed : code.shape.boundaryCount = 0)
    (hbipartite : BipartiteEdges code)
    (index : Fin (recoverClosedRawCode code hwell hclosed hbipartite).right.length) :
    let raw := recoverClosedRawCode code hwell hclosed hbipartite
    let E := recoveredVertexEquiv code hwell hclosed hbipartite
    code.signatureCode (E (Fin.natAdd raw.left.length index)) =
      (true, (raw.right.get index).label) := by
  dsimp only
  rw [recoveredVertexEquiv_right]
  rw [recoveredRightRow_get]
  let vertex := (labelledSideVertexEquiv code true).symm
    (Fin.cast (recoverClosedRawCode_rowCounts code hwell hclosed hbipartite).2
      index)
  have hside : (code.signatureCode vertex.val).1 = true := vertex.property
  exact Prod.ext hside rfl

/-- A recovered left row retains the arity of its original vertex. -/
theorem recoveredLeftArity
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (hclosed : code.shape.boundaryCount = 0)
    (hbipartite : BipartiteEdges code)
    (index : Fin (recoverClosedRawCode code hwell hclosed hbipartite).left.length) :
    let raw := recoverClosedRawCode code hwell hclosed hbipartite
    let E := recoveredVertexEquiv code hwell hclosed hbipartite
    code.shape.arity (E (Fin.castAdd raw.right.length index)) =
      (raw.left.get index).ports.length := by
  dsimp only
  rw [recoveredVertexEquiv_left, recoveredLeftRow_get]
  exact (recoverFalseRow_ports_length code _).symm

/-- A recovered right row retains the arity of its original vertex. -/
theorem recoveredRightArity
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (hclosed : code.shape.boundaryCount = 0)
    (hbipartite : BipartiteEdges code)
    (index : Fin (recoverClosedRawCode code hwell hclosed hbipartite).right.length) :
    let raw := recoverClosedRawCode code hwell hclosed hbipartite
    let E := recoveredVertexEquiv code hwell hclosed hbipartite
    code.shape.arity (E (Fin.natAdd raw.left.length index)) =
      (raw.right.get index).ports.length := by
  dsimp only
  rw [recoveredVertexEquiv_right, recoveredRightRow_get]
  exact (recoverTrueRow_ports_length code hwell hclosed hbipartite _).symm

/-- Every recovered vertex carries the same source-palette label. -/
theorem recoveredVertex_label
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (hclosed : code.shape.boundaryCount = 0)
    (hbipartite : BipartiteEdges code)
    (vertex : Fin ((recoverClosedRawCode code hwell hclosed
      hbipartite).left.length +
      (recoverClosedRawCode code hwell hclosed hbipartite).right.length)) :
    let raw := recoverClosedRawCode code hwell hclosed hbipartite
    code.signatureCode
        (recoveredVertexEquiv code hwell hclosed hbipartite vertex) =
      closedVertexLabel raw vertex := by
  dsimp only
  refine Fin.addCases ?_ ?_ vertex
  · intro index
    simpa [closedVertexLabel] using
      recoveredLeftLabel code hwell hclosed hbipartite index
  · intro index
    simpa [closedVertexLabel] using
      recoveredRightLabel code hwell hclosed hbipartite index

/-- Every recovered vertex has the same physical arity. -/
theorem recoveredVertex_arity
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (hclosed : code.shape.boundaryCount = 0)
    (hbipartite : BipartiteEdges code)
    (vertex : Fin ((recoverClosedRawCode code hwell hclosed
      hbipartite).left.length +
      (recoverClosedRawCode code hwell hclosed hbipartite).right.length)) :
    let raw := recoverClosedRawCode code hwell hclosed hbipartite
    code.shape.arity
        (recoveredVertexEquiv code hwell hclosed hbipartite vertex) =
      closedVertexArity raw vertex := by
  dsimp only
  refine Fin.addCases ?_ ?_ vertex
  · intro index
    simpa [closedVertexArity] using
      recoveredLeftArity code hwell hclosed hbipartite index
  · intro index
    simpa [closedVertexArity] using
      recoveredRightArity code hwell hclosed hbipartite index

end Undec.Core.Holant.Bridge
