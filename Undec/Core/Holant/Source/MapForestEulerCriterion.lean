module

public import Undec.Core.Holant.Source.PermutationComponentFaceLowerBound
public import Undec.Core.Holant.Source.MapEulerBound

/-!
# Euler criterion for a rotation system whose graph is a forest

Every map component contains a face cycle. If the graph's vertex and
edge counts satisfy the forest equation, the map Euler bound forces
exactly one face per component and hence genus zero. The theorem only
uses the count equation; a concrete diagram must prove it separately.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.MapCode

open Undec.Core.Holant.Source.Permutation

/-- Every nonempty generated map component contains at least one
face orbit, independently of any genus assumption. -/
theorem componentCount_le_faceCount
    (code : MapCode) (hwell : code.WellFormed) :
    code.componentCount ≤ code.faceCount := by
  have h := (code.componentPermutationSystem hwell)
    |>.componentCount_le_productOrbitCount
  rw [code.componentPermutationSystem_componentCount hwell] at h
  change code.componentCount ≤
    orbitCount (code.rotationPermutation hwell * code.pairingPermutation hwell) at h
  rw [← code.facePermutation_eq_rotation_mul_pairing hwell] at h
  rw [code.faceCount_eq_orbitCount hwell]
  exact h

/-- The numerical forest equation is enough to force genus zero for
any finite rotation and fixed-point-free edge pairing. -/
theorem isPlanar_of_forestCount
    (code : MapCode) (hwell : code.WellFormed)
    (hforest : code.vertexCount = code.edgeCount + code.componentCount) :
    code.IsPlanar := by
  apply (code.hasTotalGenus_iff_componentEulerMeasure 0).mpr
  refine ⟨hwell, ?_⟩
  have hface := code.componentCount_le_faceCount hwell
  have hnonnegative := code.componentEulerMeasure_nonnegative hwell
  unfold componentEulerMeasure eulerCharacteristic at *
  omega

end Undec.Core.Holant.Source.MapCode
