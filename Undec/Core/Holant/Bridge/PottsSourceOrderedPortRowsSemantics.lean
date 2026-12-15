module

public import Undec.Core.Holant.Bridge.PottsSourceOrderedPortRowsProgram
public import Undec.Core.Holant.Bridge.PottsNumericOrderedPortRowSemantics

/-!
# Exact ordered rows printed from the public planar-map word

The physical source program emits one canonical seed per rotation
orbit, then walks inverse rotation from that seed. Thus its nested
numeric rows are exactly the ordered port rows required by the
`MapOrderedShapePresentation` convention. Packaging those rows as a
typed equivalence is a subsequent theorem.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Problem
open Undec.Core.Holant.Source
open Undec.Core.Holant.Algorithm.Pfaffian

/-- The source-paid nested-row writer has exact proof-side cyclic
orbit-list semantics, with every row's first dart the canonical
rotation-orbit minimum. -/
theorem pottsSourceOrderedPortRowsProgram_correct
    (input : PlanarPottsInput) :
    pottsSourceOrderedPortRowsProgram.run input =
      (((List.finRange input.val.dartCount).filter
        (fun dart => decide
          (dart.val =
            (permutationOrbitId input.val.rotation dart).val))).map
              (fun seed =>
                (MapCode.orbitPortList
                  (input.val.rotationPermutation input.property.1).symm
                  seed).map Fin.val)) := by
  rw [pottsSourceOrderedPortRowsProgram_run,
    pottsSourceVertexRepresentativesProgram_correct,
    pottsSourceInverseRotationProgram_correct]
  change
    ((((List.finRange input.val.dartCount).filter
      (fun dart => decide
        (dart.val =
          (permutationOrbitId input.val.rotation dart).val))).map
        Fin.val).map
      (fun seed => numericOrderedPortRow.run
        (numericSuccessorTable
          (input.val.rotationPermutation input.property.1).symm,
          seed))) = _
  rw [List.map_map]
  apply List.map_congr_left
  intro seed hseed
  exact numericOrderedPortRow_permutation
    (input.val.rotationPermutation input.property.1).symm seed

end Undec.Core.Holant.Bridge
