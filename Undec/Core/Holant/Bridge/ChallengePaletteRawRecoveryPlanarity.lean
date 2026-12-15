module

public import Undec.Core.Holant.Bridge.ChallengePaletteRawRecoveryRows
public import Undec.Core.Holant.Source.MapComponentQuotient

/-!
# Planarity of a recovered statement code

The deterministic edge numbering identifies the recovered statement's
darts with the original closed shape's flags. Reversed row port order
intertwines their canonical rotations; the finite matching intertwines
edge pairing. These give a combinatorial-map isomorphism, hence transport
planarity from a certified numeric palette code to its recovered `RawCode`.
The proof includes nullary rows, whose absence from dart cycles does not
affect the componentwise planarity predicate.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Diagram

/-- Every recovered false-side vertex appears as a statement row. -/
theorem recoverFalseRow_mem
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (hclosed : code.shape.boundaryCount = 0)
    (hbipartite : BipartiteEdges code)
    (vertex : {vertex : Fin code.shape.vertexCount //
      labelledVertexSide code vertex = false}) :
    recoverFalseRow code vertex ∈
      (recoverClosedRawCode code hwell hclosed hbipartite).left := by
  change recoverFalseRow code vertex ∈ List.ofFn
    (fun index => recoverFalseRow code
      ((labelledSideVertexEquiv code false).symm index))
  apply List.mem_ofFn.mpr
  refine ⟨(labelledSideVertexEquiv code false) vertex, ?_⟩
  simp

/-- Every recovered true-side vertex appears as a statement row. -/
theorem recoverTrueRow_mem
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (hclosed : code.shape.boundaryCount = 0)
    (hbipartite : BipartiteEdges code)
    (vertex : {vertex : Fin code.shape.vertexCount //
      labelledVertexSide code vertex = true}) :
    recoverTrueRow code hwell hclosed hbipartite vertex ∈
      (recoverClosedRawCode code hwell hclosed hbipartite).right := by
  change recoverTrueRow code hwell hclosed hbipartite vertex ∈ List.ofFn
    (fun index => recoverTrueRow code hwell hclosed hbipartite
      ((labelledSideVertexEquiv code true).symm index))
  apply List.mem_ofFn.mpr
  refine ⟨(labelledSideVertexEquiv code true) vertex, ?_⟩
  simp

/-- The recovered rotation agrees with the original rotation on a
false-side physical port. -/
theorem recoveredDartFlagEquiv_rotateFalsePort
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (hclosed : code.shape.boundaryCount = 0)
    (hbipartite : BipartiteEdges code)
    (position : code.shape.SidePort (labelledVertexSide code) false) :
    let raw := recoverClosedRawCode code hwell hclosed hbipartite
    let E := recoveredDartFlagEquiv code hwell hclosed hbipartite
    E ((canonicalRotation raw
        (recoverClosedRawCode_leftIncidence code hwell hclosed hbipartite)
        (recoverClosedRawCode_rightIncidence code hwell hclosed hbipartite))
      ((code.shape.leftEdgeNumbering (labelledVertexSide code)) position,
        false)) =
      Undec.Core.Holant.Source.canonicalRotation code.shape hwell
        (E ((code.shape.leftEdgeNumbering (labelledVertexSide code))
          position, false)) := by
  dsimp only
  let raw := recoverClosedRawCode code hwell hclosed hbipartite
  let E := recoveredDartFlagEquiv code hwell hclosed hbipartite
  let rotation := canonicalRotation raw
    (recoverClosedRawCode_leftIncidence code hwell hclosed hbipartite)
    (recoverClosedRawCode_rightIncidence code hwell hclosed hbipartite)
  let row := recoverFalseRow code position.1
  let j : Fin row.ports.length :=
    Fin.cast (recoverFalseRow_ports_length code position.1).symm
      (Fin.rev position.2)
  have hmem : row ∈ raw.left :=
    recoverFalseRow_mem code hwell hclosed hbipartite position.1
  have hget : row.ports.get j =
      (code.shape.leftEdgeNumbering (labelledVertexSide code)) position := by
    simpa [row, j] using
      (recoverFalseRow_ports_get code position.1 (Fin.rev position.2))
  have hnext : row.nextPort j =
      (code.shape.leftEdgeNumbering (labelledVertexSide code))
        ⟨position.1,
          (finRotate (code.shape.arity position.1.val)).symm
            position.2⟩ := by
    simpa [row, j] using
      (recoverFalseRow_nextPort code position.1 (Fin.rev position.2))
  have hrot :=
    (canonicalRotation_matches raw
      (recoverClosedRawCode_leftIncidence code hwell hclosed hbipartite)
      (recoverClosedRawCode_rightIncidence code hwell hclosed hbipartite)).1
      row hmem j
  change rotation (row.ports.get j, false) = (row.nextPort j, false)
    at hrot
  rw [hget, hnext] at hrot
  calc
    E (rotation
        ((code.shape.leftEdgeNumbering (labelledVertexSide code))
          position, false)) =
      E ((code.shape.leftEdgeNumbering (labelledVertexSide code))
        ⟨position.1,
          (finRotate (code.shape.arity position.1.val)).symm
            position.2⟩, false) := congrArg E hrot
    _ = Undec.Core.Holant.Source.canonicalRotation code.shape hwell
        (E ((code.shape.leftEdgeNumbering (labelledVertexSide code))
          position, false)) := by
      exact (shapeDartFlagEquiv_rotateFalsePort code.shape hwell
        (labelledVertexSide code) hclosed hbipartite position).symm

/-- The recovered rotation agrees with the original rotation on a
true-side physical port. -/
theorem recoveredDartFlagEquiv_rotateTruePort
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (hclosed : code.shape.boundaryCount = 0)
    (hbipartite : BipartiteEdges code)
    (position : code.shape.SidePort (labelledVertexSide code) true) :
    let raw := recoverClosedRawCode code hwell hclosed hbipartite
    let E := recoveredDartFlagEquiv code hwell hclosed hbipartite
    E ((canonicalRotation raw
        (recoverClosedRawCode_leftIncidence code hwell hclosed hbipartite)
        (recoverClosedRawCode_rightIncidence code hwell hclosed hbipartite))
      ((code.shape.rightEdgeNumbering hwell (labelledVertexSide code)
          hclosed hbipartite) position, true)) =
      Undec.Core.Holant.Source.canonicalRotation code.shape hwell
        (E ((code.shape.rightEdgeNumbering hwell
          (labelledVertexSide code) hclosed hbipartite)
          position, true)) := by
  dsimp only
  let raw := recoverClosedRawCode code hwell hclosed hbipartite
  let E := recoveredDartFlagEquiv code hwell hclosed hbipartite
  let rotation := canonicalRotation raw
    (recoverClosedRawCode_leftIncidence code hwell hclosed hbipartite)
    (recoverClosedRawCode_rightIncidence code hwell hclosed hbipartite)
  let row := recoverTrueRow code hwell hclosed hbipartite position.1
  let j : Fin row.ports.length :=
    Fin.cast (recoverTrueRow_ports_length code hwell hclosed
      hbipartite position.1).symm (Fin.rev position.2)
  have hmem : row ∈ raw.right :=
    recoverTrueRow_mem code hwell hclosed hbipartite position.1
  have hget : row.ports.get j =
      (code.shape.rightEdgeNumbering hwell (labelledVertexSide code)
        hclosed hbipartite) position := by
    simpa [row, j] using
      (recoverTrueRow_ports_get code hwell hclosed hbipartite
        position.1 (Fin.rev position.2))
  have hnext : row.nextPort j =
      (code.shape.rightEdgeNumbering hwell (labelledVertexSide code)
        hclosed hbipartite)
        ⟨position.1,
          (finRotate (code.shape.arity position.1.val)).symm
            position.2⟩ := by
    simpa [row, j] using
      (recoverTrueRow_nextPort code hwell hclosed hbipartite
        position.1 (Fin.rev position.2))
  have hrot :=
    (canonicalRotation_matches raw
      (recoverClosedRawCode_leftIncidence code hwell hclosed hbipartite)
      (recoverClosedRawCode_rightIncidence code hwell hclosed hbipartite)).2
      row hmem j
  change rotation (row.ports.get j, true) = (row.nextPort j, true)
    at hrot
  rw [hget, hnext] at hrot
  calc
    E (rotation
        ((code.shape.rightEdgeNumbering hwell (labelledVertexSide code)
          hclosed hbipartite) position, true)) =
      E ((code.shape.rightEdgeNumbering hwell
        (labelledVertexSide code) hclosed hbipartite)
        ⟨position.1,
          (finRotate (code.shape.arity position.1.val)).symm
            position.2⟩, true) := congrArg E hrot
    _ = Undec.Core.Holant.Source.canonicalRotation code.shape hwell
        (E ((code.shape.rightEdgeNumbering hwell
          (labelledVertexSide code) hclosed hbipartite)
          position, true)) := by
      exact (shapeDartFlagEquiv_rotateTruePort code.shape hwell
        (labelledVertexSide code) hclosed hbipartite position).symm

/-- The recovered dart equivalence intertwines canonical rotations on
every dart. -/
theorem recoveredDartFlagEquiv_canonicalRotation
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (hclosed : code.shape.boundaryCount = 0)
    (hbipartite : BipartiteEdges code)
    (dart : Dart (recoverClosedRawCode code hwell hclosed hbipartite)) :
    let raw := recoverClosedRawCode code hwell hclosed hbipartite
    let E := recoveredDartFlagEquiv code hwell hclosed hbipartite
    E ((canonicalRotation raw
        (recoverClosedRawCode_leftIncidence code hwell hclosed hbipartite)
        (recoverClosedRawCode_rightIncidence code hwell hclosed hbipartite))
      dart) =
      Undec.Core.Holant.Source.canonicalRotation code.shape hwell
        (E dart) := by
  rcases dart with ⟨edge, side⟩
  cases side with
  | false =>
      obtain ⟨position, rfl⟩ :=
        (code.shape.leftEdgeNumbering (labelledVertexSide code)).surjective edge
      exact recoveredDartFlagEquiv_rotateFalsePort code hwell hclosed
        hbipartite position
  | true =>
      obtain ⟨position, rfl⟩ :=
        (code.shape.rightEdgeNumbering hwell (labelledVertexSide code)
          hclosed hbipartite).surjective edge
      exact recoveredDartFlagEquiv_rotateTruePort code hwell hclosed
        hbipartite position

/-- The recovered statement map and the original closed numeric shape
are isomorphic as finite combinatorial maps. -/
noncomputable def recoveredCanonicalMapIsomorphism
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (hclosed : code.shape.boundaryCount = 0)
    (hbipartite : BipartiteEdges code) :
    let raw := recoverClosedRawCode code hwell hclosed hbipartite
    Undec.Core.Holant.Source.MapCode.Isomorphism
      (toMapCode raw
        (canonicalRotation raw
          (recoverClosedRawCode_leftIncidence code hwell hclosed hbipartite)
          (recoverClosedRawCode_rightIncidence code hwell hclosed hbipartite)))
      (Undec.Core.Holant.Source.canonicalMap code.shape hwell) := by
  dsimp only
  let raw := recoverClosedRawCode code hwell hclosed hbipartite
  let E := recoveredDartFlagEquiv code hwell hclosed hbipartite
  let rotation := canonicalRotation raw
    (recoverClosedRawCode_leftIncidence code hwell hclosed hbipartite)
    (recoverClosedRawCode_rightIncidence code hwell hclosed hbipartite)
  refine {
    dartEquiv := (dartEquiv raw).symm.trans E
    rotation_commutes := ?_
    pairing_commutes := ?_ }
  · intro dart
    change E ((dartEquiv raw).symm
        (dartEquiv raw (rotation ((dartEquiv raw).symm dart)))) =
      Undec.Core.Holant.Source.canonicalRotation code.shape hwell
        (E ((dartEquiv raw).symm dart))
    simpa only [Equiv.symm_apply_apply] using
      recoveredDartFlagEquiv_canonicalRotation code hwell hclosed
        hbipartite
        ((dartEquiv raw).symm dart)
  · intro dart
    change E ((dartEquiv raw).symm
        (dartEquiv raw (flipDart ((dartEquiv raw).symm dart)))) =
      code.shape.pairing (E ((dartEquiv raw).symm dart))
    simpa only [Equiv.symm_apply_apply] using
      recoveredDartFlagEquiv_flipDart code hwell hclosed
        hbipartite ((dartEquiv raw).symm dart)

/-- A closed certified planar palette code recovers a plane statement
code, including empty and disconnected cases. -/
theorem PalettePlaneCode.recoveredRawCode_isPlane
    {K : Type} {d : ℕ} (palette : Palette K d)
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hcode : PalettePlaneCode palette code)
    (hclosed : code.shape.boundaryCount = 0) :
    (recoverClosedRawCode code hcode.wellFormed hclosed
      hcode.colorConsistent.2).IsPlane := by
  let raw := recoverClosedRawCode code hcode.wellFormed hclosed
    hcode.colorConsistent.2
  have hraw := PalettePlaneCode.recoveredRawCode_wellFormed
    palette code hcode hclosed
  have hiso := recoveredCanonicalMapIsomorphism code hcode.wellFormed hclosed
    hcode.colorConsistent.2
  exact (isPlane_iff_canonicalMapIsPlanar_of_wellFormed palette raw hraw).2
    (hiso.isPlanar_iff.2 hcode.planar)

end Undec.Core.Holant.Bridge
