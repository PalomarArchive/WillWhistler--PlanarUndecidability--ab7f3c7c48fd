module

public import Undec.Core.Holant.Bridge.ChallengePaletteRawRecoveryVertices

/-!
# Flags at recovered row ports

At each physical vertex port, the recovered row's reversed entry is the
edge name whose dart denotes that same original numeric flag. These local
equations are the ordered-port part of the eventual half-edge evaluation
isomorphism.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Diagram

/-- The recovered false-side row denotes the original flag at every port. -/
theorem recoveredFalseRow_flag
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (hclosed : code.shape.boundaryCount = 0)
    (hbipartite : BipartiteEdges code)
    (vertex : {vertex : Fin code.shape.vertexCount //
      labelledVertexSide code vertex = false})
    (port : Fin (code.shape.arity vertex.val)) :
    let E := recoveredDartFlagEquiv code hwell hclosed hbipartite
    E (((recoverFalseRow code vertex).ports.get
      (Fin.cast (recoverFalseRow_ports_length code vertex).symm
        (Fin.rev port))), false) =
      code.shape.portFlag vertex.val port := by
  dsimp only
  rw [recoverFalseRow_ports_get]
  simp only [Fin.rev_rev]
  calc
    _ = code.shape.sidePortFlag (labelledVertexSide code) false
          ((code.shape.leftEdgeNumbering (labelledVertexSide code)).symm
            ((code.shape.leftEdgeNumbering (labelledVertexSide code))
              ⟨vertex, port⟩)) :=
      code.shape.bipartiteDartFlagEquiv_false hwell
        (labelledVertexSide code) hclosed hbipartite _
    _ = code.shape.portFlag vertex.val port := by
      rw [(code.shape.leftEdgeNumbering
        (labelledVertexSide code)).symm_apply_apply]
      rfl

/-- The recovered true-side row denotes the original flag at every port. -/
theorem recoveredTrueRow_flag
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (hclosed : code.shape.boundaryCount = 0)
    (hbipartite : BipartiteEdges code)
    (vertex : {vertex : Fin code.shape.vertexCount //
      labelledVertexSide code vertex = true})
    (port : Fin (code.shape.arity vertex.val)) :
    let E := recoveredDartFlagEquiv code hwell hclosed hbipartite
    E (((recoverTrueRow code hwell hclosed hbipartite vertex).ports.get
      (Fin.cast (recoverTrueRow_ports_length code hwell hclosed
        hbipartite vertex).symm (Fin.rev port))), true) =
      code.shape.portFlag vertex.val port := by
  dsimp only
  rw [recoverTrueRow_ports_get]
  simp only [Fin.rev_rev]
  calc
    _ = code.shape.sidePortFlag (labelledVertexSide code) true
          ((code.shape.rightEdgeNumbering hwell
            (labelledVertexSide code) hclosed hbipartite).symm
            ((code.shape.rightEdgeNumbering hwell
              (labelledVertexSide code) hclosed hbipartite)
              ⟨vertex, port⟩)) :=
      code.shape.bipartiteDartFlagEquiv_true hwell
        (labelledVertexSide code) hclosed hbipartite _
    _ = code.shape.portFlag vertex.val port := by
      rw [(code.shape.rightEdgeNumbering hwell
        (labelledVertexSide code) hclosed hbipartite).symm_apply_apply]
      rfl

/-- The direct closed shape of the recovered `RawCode` has the same flag
carrier as the original numeric shape, under the deterministic edge names. -/
noncomputable def recoveredFlagEquiv
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (hclosed : code.shape.boundaryCount = 0)
    (hbipartite : BipartiteEdges code) :
    let raw := recoverClosedRawCode code hwell hclosed hbipartite
    let hleft := recoverClosedRawCode_leftIncidence code hwell hclosed hbipartite
    let hright := recoverClosedRawCode_rightIncidence code hwell hclosed hbipartite
    Fin (closedShape raw hleft hright).flagCount ≃
      Fin code.shape.flagCount := by
  dsimp only
  exact (dartEquiv (recoverClosedRawCode code hwell hclosed hbipartite)).symm.trans
    (recoveredDartFlagEquiv code hwell hclosed hbipartite)

/-- The flag equivalence intertwines the direct closed shape's pairing
with the original shape's pairing. -/
theorem recoveredFlagEquiv_pairing
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (hclosed : code.shape.boundaryCount = 0)
    (hbipartite : BipartiteEdges code)
    (flag : Fin (closedShape
      (recoverClosedRawCode code hwell hclosed hbipartite)
      (recoverClosedRawCode_leftIncidence code hwell hclosed hbipartite)
      (recoverClosedRawCode_rightIncidence code hwell hclosed hbipartite)).flagCount) :
    let raw := recoverClosedRawCode code hwell hclosed hbipartite
    let hleft := recoverClosedRawCode_leftIncidence code hwell hclosed hbipartite
    let hright := recoverClosedRawCode_rightIncidence code hwell hclosed hbipartite
    let F := recoveredFlagEquiv code hwell hclosed hbipartite
    code.shape.pairing (F flag) =
      F ((closedShape raw hleft hright).pairing flag) := by
  dsimp only
  exact (recoveredCanonicalMapIsomorphism code hwell hclosed
    hbipartite).pairing_commutes flag |>.symm

end Undec.Core.Holant.Bridge
