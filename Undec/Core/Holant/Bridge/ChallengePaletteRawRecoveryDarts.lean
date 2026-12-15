module

public import Undec.Core.Holant.Bridge.ChallengePaletteRawRecovery
public import Undec.Core.Holant.Source.CanonicalRotation

/-!
# Recovered statement darts and original shape flags

The recovered statement code has two Boolean darts per edge. Its
deterministic edge numbering gives an explicit equivalence from those
darts to the original numeric shape's flags. This equivalence intertwines
edge crossing with the original shape pairing. The row-order lemmas and
the resulting map isomorphism are in the recovery rows and planarity modules.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Diagram

/-- Identify every recovered statement dart with its original shape flag. -/
noncomputable def recoveredDartFlagEquiv
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (hclosed : code.shape.boundaryCount = 0)
    (hbipartite : BipartiteEdges code) :
    Dart (recoverClosedRawCode code hwell hclosed hbipartite) ≃
      Fin code.shape.flagCount :=
  code.shape.bipartiteDartFlagEquiv hwell
    (labelledVertexSide code) hclosed hbipartite

/-- The recovered dart flip is exactly the original numeric pairing. -/
theorem recoveredDartFlagEquiv_flipDart
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (hclosed : code.shape.boundaryCount = 0)
    (hbipartite : BipartiteEdges code)
    (dart : Dart (recoverClosedRawCode code hwell hclosed hbipartite)) :
    (recoveredDartFlagEquiv code hwell hclosed hbipartite)
        (flipDart dart) =
      code.shape.pairing
        ((recoveredDartFlagEquiv code hwell hclosed hbipartite) dart) :=
  code.shape.bipartiteDartFlagEquiv_pairing hwell
    (labelledVertexSide code) hclosed hbipartite dart

/-- On a false-side physical port, canonical rotation advances to the
preceding physical port of the same vertex under the dart numbering. -/
theorem shapeDartFlagEquiv_rotateFalsePort
    (shape : ShapeCode) (hwell : shape.WellFormed)
    (colour : Fin shape.vertexCount → Bool)
    (hclosed : shape.boundaryCount = 0)
    (hbipartite : shape.IsBipartite colour)
    (position : shape.SidePort colour false) :
    Undec.Core.Holant.Source.canonicalRotation shape hwell
        ((shape.bipartiteDartFlagEquiv hwell colour hclosed hbipartite)
          ((shape.leftEdgeNumbering colour) position, false)) =
      (shape.bipartiteDartFlagEquiv hwell colour hclosed hbipartite)
        ((shape.leftEdgeNumbering colour)
          ⟨position.1,
            (finRotate (shape.arity position.1.val)).symm position.2⟩,
          false) := by
  have hrotation := Undec.Core.Holant.Source.canonicalRotation_port
    shape hwell position.1.val position.2
  have hstart :
      (shape.bipartiteDartFlagEquiv hwell colour hclosed hbipartite)
          ((shape.leftEdgeNumbering colour) position, false) =
        shape.portFlag position.1.val position.2 := by
    rw [shape.bipartiteDartFlagEquiv_false hwell colour hclosed
      hbipartite]
    rw [(shape.leftEdgeNumbering colour).symm_apply_apply position]
    rfl
  have hend :
      (shape.bipartiteDartFlagEquiv hwell colour hclosed hbipartite)
          ((shape.leftEdgeNumbering colour)
            ⟨position.1,
              (finRotate (shape.arity position.1.val)).symm position.2⟩,
            false) =
        shape.portFlag position.1.val
          ((finRotate (shape.arity position.1.val)).symm
            position.2) := by
    rw [shape.bipartiteDartFlagEquiv_false hwell colour hclosed
      hbipartite]
    rw [(shape.leftEdgeNumbering colour).symm_apply_apply
      (⟨position.1,
        (finRotate (shape.arity position.1.val)).symm position.2⟩ :
        shape.SidePort colour false)]
    rfl
  rw [hstart, hend]
  exact hrotation

/-- The same physical-port rotation law holds on the true side. -/
theorem shapeDartFlagEquiv_rotateTruePort
    (shape : ShapeCode) (hwell : shape.WellFormed)
    (colour : Fin shape.vertexCount → Bool)
    (hclosed : shape.boundaryCount = 0)
    (hbipartite : shape.IsBipartite colour)
    (position : shape.SidePort colour true) :
    Undec.Core.Holant.Source.canonicalRotation shape hwell
        ((shape.bipartiteDartFlagEquiv hwell colour hclosed hbipartite)
          ((shape.rightEdgeNumbering hwell colour hclosed hbipartite)
            position, true)) =
      (shape.bipartiteDartFlagEquiv hwell colour hclosed hbipartite)
        ((shape.rightEdgeNumbering hwell colour hclosed hbipartite)
          ⟨position.1,
            (finRotate (shape.arity position.1.val)).symm position.2⟩,
          true) := by
  have hrotation := Undec.Core.Holant.Source.canonicalRotation_port
    shape hwell position.1.val position.2
  have hstart :
      (shape.bipartiteDartFlagEquiv hwell colour hclosed hbipartite)
          ((shape.rightEdgeNumbering hwell colour hclosed hbipartite)
            position, true) =
        shape.portFlag position.1.val position.2 := by
    rw [shape.bipartiteDartFlagEquiv_true hwell colour hclosed
      hbipartite]
    rw [(shape.rightEdgeNumbering hwell colour hclosed
      hbipartite).symm_apply_apply position]
    rfl
  have hend :
      (shape.bipartiteDartFlagEquiv hwell colour hclosed hbipartite)
          ((shape.rightEdgeNumbering hwell colour hclosed hbipartite)
            ⟨position.1,
              (finRotate (shape.arity position.1.val)).symm position.2⟩,
            true) =
        shape.portFlag position.1.val
          ((finRotate (shape.arity position.1.val)).symm
            position.2) := by
    rw [shape.bipartiteDartFlagEquiv_true hwell colour hclosed
      hbipartite]
    rw [(shape.rightEdgeNumbering hwell colour hclosed
      hbipartite).symm_apply_apply
      (⟨position.1,
        (finRotate (shape.arity position.1.val)).symm position.2⟩ :
        shape.SidePort colour true)]
    rfl
  rw [hstart, hend]
  exact hrotation

end Undec.Core.Holant.Bridge
