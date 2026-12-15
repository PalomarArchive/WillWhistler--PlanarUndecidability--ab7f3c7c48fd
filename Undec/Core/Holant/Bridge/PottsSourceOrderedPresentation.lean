module

public import Undec.Core.Holant.Bridge.PottsSourceOrderedPortRowsSemantics
public import Undec.Core.Holant.Source.MapCanonicalOrbitRows

/-!
# The source-paid ordered-port rows present the official map

The TM2 row writer computes the numeric image of a complete ordered
map presentation. Its proof certificate preserves the original public
dart numbering, rotation, and pairing.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Problem
open Undec.Core.Holant.Source
open Undec.Core.Holant.Diagram

theorem pottsSourceVertexRepresentativesProgram_certificate
    (input : PlanarPottsInput) :
    pottsSourceVertexRepresentativesProgram.run input =
      (canonicalOrbitSeeds
        (input.val.rotationPermutation input.property.1)).map Fin.val := by
  rw [pottsSourceVertexRepresentativesProgram_correct]
  have hrotation : input.val.rotation =
      (input.val.rotationPermutation input.property.1 :
        Fin input.val.dartCount → Fin input.val.dartCount) :=
    funext (input.val.rotationPermutation_apply input.property.1)
  simp only [canonicalOrbitSeeds]
  congr 1

/-- A deterministic, proof-carrying ordered incidence presentation of
an official planar three-colouring input. -/
noncomputable def pottsSourceOrderedPresentation
    (input : PlanarPottsInput) : MapOrderedShapePresentation input.val :=
  (input.val.canonicalOrderedRowsCertificate input.property.1).toPresentation

theorem pottsSourceOrderedPresentation_positive
    (input : PlanarPottsInput) :
    ∀ vertex : Fin (pottsSourceOrderedPresentation input).vertexCount,
      0 < (pottsSourceOrderedPresentation input).arity vertex := by
  exact (input.val.canonicalOrderedRowsCertificate input.property.1).toPresentation_positive
    (input.val.canonicalOrderedRowsCertificate_positive input.property.1)

@[simp] theorem pottsSourceOrderedPresentation_toMapCode
    (input : PlanarPottsInput) :
    (pottsSourceOrderedPresentation input).toEmbeddedShapeCode.toMapCode =
      input.val := by
  exact MapOrderedShapePresentation.toEmbeddedShapeCode_toMapCode _

theorem pottsSourceOrderedPresentation_isOuterPlane
    (input : PlanarPottsInput) :
    (pottsSourceOrderedPresentation input).toEmbeddedShapeCode.IsOuterPlane :=
  (pottsSourceOrderedPresentation input).toEmbeddedShapeCode_isOuterPlane
    input.property

theorem pottsSourceOrderedPortRowsProgram_certificate
    (input : PlanarPottsInput) :
    pottsSourceOrderedPortRowsProgram.run input =
      (input.val.canonicalOrderedRowsCertificate input.property.1).rows.map
        (List.map Fin.val) := by
  rw [pottsSourceOrderedPortRowsProgram_correct]
  let rotation := input.val.rotationPermutation input.property.1
  have hrotation : input.val.rotation =
      (rotation : Fin input.val.dartCount → Fin input.val.dartCount) :=
    funext (input.val.rotationPermutation_apply input.property.1)
  simp only [MapCode.canonicalOrderedRowsCertificate, canonicalOrbitRows,
    canonicalOrbitSeeds, List.map_map]
  congr 1

end Undec.Core.Holant.Bridge
