module

public import Undec.Core.Holant.Bridge.PottsSourceOrderedVertexAtProgram
public import Undec.Core.Holant.Source.PermutationCanonicalOrbitNumbering

/-!
# Source-paid canonical orbit-graph vertex lookup

The earlier ordered-presentation machine already computes a vertex
number at any public dart. Its attachment theorem identifies that
number with the list position of the dart's least rotation-orbit
representative. Thus the same standard TM2 supplies the canonical
graph-matrix vertex index.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Problem
open Undec.Core.Holant.Source

/-- The source-paid ordered vertex lookup computes exactly the
canonical orbit index used by the Potts graph-value theorem. -/
theorem pottsSourceOrderedVertexAtProgram_canonicalOrbitIndex
    (input : PlanarPottsInput)
    (dart : Fin input.val.dartCount) :
    pottsSourceOrderedVertexAtProgram.run (input, dart.val) =
      (canonicalOrbitIndex
        (input.val.rotationPermutation input.property.1) dart).val := by
  rw [pottsSourceOrderedVertexAtProgram_correct]
  have hattach := input.val.canonicalOrderedAttachmentCode
    input.property.1 dart
  change 2 *
      ((pottsSourceOrderedPresentation input).flagEquiv.symm dart).1.val =
    2 * (canonicalOrbitSeeds
      (input.val.rotationPermutation input.property.1)).idxOf
        (Undec.Core.Holant.Algorithm.Pfaffian.permutationOrbitId
          (input.val.rotationPermutation input.property.1) dart) at hattach
  change ((pottsSourceOrderedPresentation input).flagEquiv.symm dart).1.val =
    (canonicalOrbitSeeds
      (input.val.rotationPermutation input.property.1)).idxOf
        (Undec.Core.Holant.Algorithm.Pfaffian.permutationOrbitId
          (input.val.rotationPermutation input.property.1) dart)
  omega

end Undec.Core.Holant.Bridge
