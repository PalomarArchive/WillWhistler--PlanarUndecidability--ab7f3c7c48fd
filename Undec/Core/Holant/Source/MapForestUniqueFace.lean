module

public import Undec.Core.Holant.Source.MapForestEulerCriterion
public import Undec.Core.Holant.Source.PermutationComponentFaceEquality

/-!
# The unique face of each finite map forest component

A forest rotation map has one face orbit per connected component.
Consequently, every two darts connected by rotation and pairing lie
on the same face. This applies to a disconnected or empty forest and
does not choose an order for rejoining boundary leaves from different
components.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.MapCode

open Undec.Core.Holant.Source.Permutation
open scoped Classical

/-- The forest equation forces equality of face and graph-component
counts, as well as planarity. -/
theorem faceCount_eq_componentCount_of_forest
    (code : MapCode) (hwell : code.WellFormed)
    (hforest : code.vertexCount =
      code.edgeCount + code.componentCount) :
    code.faceCount = code.componentCount := by
  have hzero :=
    (code.isPlanar_iff_componentEulerMeasure_eq_zero hwell).mp
      (code.isPlanar_of_forestCount hwell hforest)
  unfold componentEulerMeasure eulerCharacteristic at hzero
  omega

/-- Within a forest component, all darts lie on its unique face.
The result concerns the leaf-split map itself, before an outer
boundary vertex is glued back in. -/
theorem faceSameCycle_of_componentConnected_of_forest
    (code : MapCode) (hwell : code.WellFormed)
    (hforest : code.vertexCount =
      code.edgeCount + code.componentCount)
    {first second : Fin code.dartCount}
    (hconnected : Relation.EqvGen code.ComponentStep first second) :
    (code.facePermutation hwell).SameCycle first second := by
  let system := code.componentPermutationSystem hwell
  have hcount : system.componentCount =
      orbitCount (system.left * system.right) := by
    rw [code.componentPermutationSystem_componentCount hwell]
    change code.componentCount =
      orbitCount (code.rotationPermutation hwell *
        code.pairingPermutation hwell)
    rw [← code.facePermutation_eq_rotation_mul_pairing hwell]
    rw [← code.faceCount_eq_orbitCount hwell]
    exact (code.faceCount_eq_componentCount_of_forest
      hwell hforest).symm
  have hsame := system.mul_sameCycle_of_connected_of_card_eq
    hcount hconnected
  change (code.rotationPermutation hwell *
    code.pairingPermutation hwell).SameCycle first second at hsame
  rw [← code.facePermutation_eq_rotation_mul_pairing hwell] at hsame
  exact hsame

end Undec.Core.Holant.Source.MapCode
