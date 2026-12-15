module

public import Undec.Core.Holant.Bridge.ChallengePaletteRawRecoveryDarts

/-!
# Port order of recovered statement rows

The recovered rows list original physical ports in reverse order. These
lemmas identify their `List.get` entries under the dependent arity cast
and show that advancing one statement row port is the predecessor step
of the original physical port cycle. They are the row-level input to the
map-isomorphism and reverse planarity bridge.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Diagram

theorem recoverFalseRow_ports_length
    (code : LabelledCode (fun _ => Bool × ℕ))
    (vertex : {vertex : Fin code.shape.vertexCount //
      labelledVertexSide code vertex = false}) :
    (recoverFalseRow code vertex).ports.length =
      code.shape.arity vertex.val := by
  change (List.ofFn fun port : Fin (code.shape.arity vertex.val) =>
    (code.shape.leftEdgeNumbering (labelledVertexSide code))
      ⟨vertex, Fin.rev port⟩).length = _
  exact List.length_ofFn

theorem recoverFalseRow_ports_get
    (code : LabelledCode (fun _ => Bool × ℕ))
    (vertex : {vertex : Fin code.shape.vertexCount //
      labelledVertexSide code vertex = false})
    (port : Fin (code.shape.arity vertex.val)) :
    (recoverFalseRow code vertex).ports.get
      (Fin.cast (recoverFalseRow_ports_length code vertex).symm port) =
      (code.shape.leftEdgeNumbering (labelledVertexSide code))
        ⟨vertex, Fin.rev port⟩ := by
  dsimp only [recoverFalseRow]
  rw [List.get_ofFn]
  apply congrArg
  congr 1

theorem recoverTrueRow_ports_length
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (hclosed : code.shape.boundaryCount = 0)
    (hbipartite : BipartiteEdges code)
    (vertex : {vertex : Fin code.shape.vertexCount //
      labelledVertexSide code vertex = true}) :
    (recoverTrueRow code hwell hclosed hbipartite vertex).ports.length =
      code.shape.arity vertex.val := by
  change (List.ofFn fun port : Fin (code.shape.arity vertex.val) =>
    (code.shape.rightEdgeNumbering hwell
      (labelledVertexSide code) hclosed hbipartite)
      ⟨vertex, Fin.rev port⟩).length = _
  exact List.length_ofFn

theorem recoverTrueRow_ports_get
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (hclosed : code.shape.boundaryCount = 0)
    (hbipartite : BipartiteEdges code)
    (vertex : {vertex : Fin code.shape.vertexCount //
      labelledVertexSide code vertex = true})
    (port : Fin (code.shape.arity vertex.val)) :
    (recoverTrueRow code hwell hclosed hbipartite vertex).ports.get
      (Fin.cast (recoverTrueRow_ports_length code hwell hclosed
        hbipartite vertex).symm port) =
      (code.shape.rightEdgeNumbering hwell (labelledVertexSide code)
        hclosed hbipartite) ⟨vertex, Fin.rev port⟩ := by
  dsimp only [recoverTrueRow]
  rw [List.get_ofFn]
  apply congrArg
  congr 1

theorem row_nextPort_eq_get_rotate
    {e : ℕ} (row : Row e) (i : Fin row.ports.length) :
    row.nextPort i = row.ports.get (finRotate row.ports.length i) := by
  unfold Row.nextPort
  congr 1
  ext
  simp [finRotate_apply, Fin.add_def]

theorem recoverFalseRow_nextPort
    (code : LabelledCode (fun _ => Bool × ℕ))
    (vertex : {vertex : Fin code.shape.vertexCount //
      labelledVertexSide code vertex = false})
    (port : Fin (code.shape.arity vertex.val)) :
    (recoverFalseRow code vertex).nextPort
        (Fin.cast (recoverFalseRow_ports_length code vertex).symm port) =
      (code.shape.leftEdgeNumbering (labelledVertexSide code))
        ⟨vertex,
          (finRotate (code.shape.arity vertex.val)).symm
            (Fin.rev port)⟩ := by
  let row := recoverFalseRow code vertex
  let hlen := recoverFalseRow_ports_length code vertex
  change row.ports.length = code.shape.arity vertex.val at hlen
  let index : Fin row.ports.length := Fin.cast hlen.symm port
  have hcast :
      Fin.cast hlen (finRotate row.ports.length index) =
        finRotate (code.shape.arity vertex.val) port := by
    apply Fin.ext
    simp [index, finRotate_apply, Fin.add_def, hlen]
  have hget := recoverFalseRow_ports_get code vertex
    (Fin.cast hlen (finRotate row.ports.length index))
  change row.ports.get _ = _ at hget
  have hcancel :
      Fin.cast hlen.symm
          (Fin.cast hlen (finRotate row.ports.length index)) =
        finRotate row.ports.length index := by
    simp
  rw [hcancel, hcast] at hget
  have hrev := Undec.Core.Holant.Source.Permutation.finRotate_symm_apply_rev
    (code.shape.arity vertex.val) port
  rw [row_nextPort_eq_get_rotate]
  exact hget.trans (congrArg
    (fun p => (code.shape.leftEdgeNumbering (labelledVertexSide code))
      ⟨vertex, p⟩) hrev.symm)

theorem recoverTrueRow_nextPort
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (hclosed : code.shape.boundaryCount = 0)
    (hbipartite : BipartiteEdges code)
    (vertex : {vertex : Fin code.shape.vertexCount //
      labelledVertexSide code vertex = true})
    (port : Fin (code.shape.arity vertex.val)) :
    (recoverTrueRow code hwell hclosed hbipartite vertex).nextPort
        (Fin.cast (recoverTrueRow_ports_length code hwell hclosed
          hbipartite vertex).symm port) =
      (code.shape.rightEdgeNumbering hwell
        (labelledVertexSide code) hclosed hbipartite)
        ⟨vertex,
          (finRotate (code.shape.arity vertex.val)).symm
            (Fin.rev port)⟩ := by
  let row := recoverTrueRow code hwell hclosed hbipartite vertex
  let hlen := recoverTrueRow_ports_length code hwell hclosed hbipartite vertex
  change row.ports.length = code.shape.arity vertex.val at hlen
  let index : Fin row.ports.length := Fin.cast hlen.symm port
  have hcast :
      Fin.cast hlen (finRotate row.ports.length index) =
        finRotate (code.shape.arity vertex.val) port := by
    apply Fin.ext
    simp [index, finRotate_apply, Fin.add_def, hlen]
  have hget := recoverTrueRow_ports_get code hwell hclosed hbipartite vertex
    (Fin.cast hlen (finRotate row.ports.length index))
  change row.ports.get _ = _ at hget
  have hcancel :
      Fin.cast hlen.symm
          (Fin.cast hlen (finRotate row.ports.length index)) =
        finRotate row.ports.length index := by
    simp
  rw [hcancel, hcast] at hget
  have hrev := Undec.Core.Holant.Source.Permutation.finRotate_symm_apply_rev
    (code.shape.arity vertex.val) port
  rw [row_nextPort_eq_get_rotate]
  exact hget.trans (congrArg
    (fun p => (code.shape.rightEdgeNumbering hwell
      (labelledVertexSide code) hclosed hbipartite)
      ⟨vertex, p⟩) hrev.symm)

/-- A false-side row at its canonical index is the row recovered from
the corresponding original side-tagged vertex. -/
theorem recoverClosedRawCode_left_get
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (hclosed : code.shape.boundaryCount = 0)
    (hbipartite : BipartiteEdges code)
    (index : Fin (Fintype.card
      {vertex : Fin code.shape.vertexCount //
        labelledVertexSide code vertex = false})) :
    let raw := recoverClosedRawCode code hwell hclosed hbipartite
    let hlen := (recoverClosedRawCode_rowCounts code hwell hclosed hbipartite).1
    raw.left.get (Fin.cast hlen.symm index) =
      recoverFalseRow code ((labelledSideVertexEquiv code false).symm index) := by
  dsimp only [recoverClosedRawCode]
  rw [List.get_ofFn]
  congr 1

/-- The analogous canonical row lookup on the true side. -/
theorem recoverClosedRawCode_right_get
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (hclosed : code.shape.boundaryCount = 0)
    (hbipartite : BipartiteEdges code)
    (index : Fin (Fintype.card
      {vertex : Fin code.shape.vertexCount //
        labelledVertexSide code vertex = true})) :
    let raw := recoverClosedRawCode code hwell hclosed hbipartite
    let hlen := (recoverClosedRawCode_rowCounts code hwell hclosed hbipartite).2
    raw.right.get (Fin.cast hlen.symm index) =
      recoverTrueRow code hwell hclosed hbipartite
        ((labelledSideVertexEquiv code true).symm index) := by
  dsimp only [recoverClosedRawCode]
  rw [List.get_ofFn]
  congr 1

end Undec.Core.Holant.Bridge
