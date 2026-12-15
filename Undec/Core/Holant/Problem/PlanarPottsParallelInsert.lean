module

public import Undec.Core.Holant.Problem.PlanarPottsParallelEqualCornerConnected

/-!
# One canonical parallel-edge insertion on a public plane map

Append a paired dart pair immediately after one original dart and
immediately before its old partner. The two corners lie on the face
adjacent to that old edge. If they coincide, the old edge is a loop;
the equal-corner connectedness theorem covers that case.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

/-- The old corner immediately preceding the selected partner in
the vertex rotation. This is a proof-side inverse lookup; a numeric
TM2 predecessor program is a separate cost obligation. -/
noncomputable def parallelSecondCorner
    (code : MapCode) (hwell : code.WellFormed)
    (site : Fin code.dartCount) : Fin code.dartCount :=
  (code.rotationPermutation hwell).symm (code.pairing site)

theorem parallelSecondCorner_rotation
    (code : MapCode) (hwell : code.WellFormed)
    (site : Fin code.dartCount) :
    code.rotation (parallelSecondCorner code hwell site) =
      code.pairing site := by
  unfold parallelSecondCorner
  simpa only [← code.rotationPermutation_apply hwell] using
    (code.rotationPermutation hwell).apply_symm_apply (code.pairing site)

/-- The chosen two insertion targets are consecutive along the old
face: the face step at the partner ends at `rotation site`. -/
theorem parallelCorners_sameFace
    (code : MapCode) (hwell : code.WellFormed)
    (site : Fin code.dartCount) :
    (code.facePermutation hwell).SameCycle
      (code.rotation site)
      (code.rotation (parallelSecondCorner code hwell site)) := by
  rw [parallelSecondCorner_rotation]
  have hstep : (code.facePermutation hwell) (code.pairing site) =
      code.rotation site := by
    simp [MapCode.faceRotation, hwell.2.1 site]
  have hcycle : (code.facePermutation hwell).SameCycle
      (code.pairing site) (code.rotation site) := by
    refine ⟨1, ?_⟩
    simpa using hstep
  exact hcycle.symm

/-- The actual public plane map obtained by adding one edge on the
selected edge's face side. Loops and bridges are admitted. -/
noncomputable def parallelInsertPlanarPottsInput
    (input : PlanarPottsInput)
    (site : Fin input.val.dartCount) : PlanarPottsInput := by
  let second := parallelSecondCorner input.val input.property.1 site
  refine ⟨twoCornerEdgeMapCode input.val site second, ?_⟩
  refine ⟨twoCornerEdgeMapCode_wellFormed input.val input.property.1
      site second, ?_, ?_, ?_⟩
  · exact Nat.lt_add_right 2 input.property.2.1
  · by_cases heq : site = second
    · simpa only [← heq] using
        (twoCornerEdgeMapCode_connected_same input.val input.property.1
          input.property.2.2.1 site)
    · exact twoCornerEdgeMapCode_connected input.val input.property.1
        input.property.2.2.1 site second heq
  · rw [twoCornerEdgeMapCode_eulerCharacteristic
      input.val input.property.1 site second
        (parallelCorners_sameFace input.val input.property.1 site)]
    exact input.property.2.2.2

@[simp] theorem parallelInsert_dartCount
    (input : PlanarPottsInput)
    (site : Fin input.val.dartCount) :
    (parallelInsertPlanarPottsInput input site).val.dartCount =
      input.val.dartCount + 2 := rfl

theorem parallelInsert_vertexCount
    (input : PlanarPottsInput)
    (site : Fin input.val.dartCount) :
    (parallelInsertPlanarPottsInput input site).val.vertexCount =
      input.val.vertexCount :=
  twoCornerEdgeMapCode_vertexCount input.val input.property.1 site
    (parallelSecondCorner input.val input.property.1 site)

theorem parallelInsert_edgeCount
    (input : PlanarPottsInput)
    (site : Fin input.val.dartCount) :
    (parallelInsertPlanarPottsInput input site).val.edgeCount =
      input.val.edgeCount + 1 :=
  twoCornerEdgeMapCode_edgeCount input.val input.property.1 site
    (parallelSecondCorner input.val input.property.1 site)

theorem parallelInsert_faceCount
    (input : PlanarPottsInput)
    (site : Fin input.val.dartCount) :
    (parallelInsertPlanarPottsInput input site).val.faceCount =
      input.val.faceCount + 1 :=
  twoCornerEdgeMapCode_faceCount input.val input.property.1 site
    (parallelSecondCorner input.val input.property.1 site)
    (parallelCorners_sameFace input.val input.property.1 site)

theorem parallelInsert_oldPairing
    (input : PlanarPottsInput)
    (site old : Fin input.val.dartCount) :
    (parallelInsertPlanarPottsInput input site).val.pairing
      (pendantOldDart input.val old) =
        pendantOldDart input.val (input.val.pairing old) :=
  appendedPairing_old input.val old

end Undec.Core.Holant.Problem
