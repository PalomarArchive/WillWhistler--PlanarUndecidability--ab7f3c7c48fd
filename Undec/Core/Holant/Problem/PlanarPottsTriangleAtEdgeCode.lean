module

public import Undec.Core.Holant.Problem.PlanarPottsTwoCornerEdgeInput
public import Undec.Core.Holant.Problem.PlanarPottsPendantInput

/-!
# Completing a pendant leaf to a triangle along an old edge

Start with an oriented old edge `site ↔ pairing site`. Insert a pendant
edge after `site`, then join its leaf to the other old endpoint by a
same-face edge. The second insertion site is a supplied predecessor of
`pairing site` in the original rotation. Distinctness from `site` rules
out the immediate loop case. Its costed computation from public tables
is deliberately separate from this map geometry.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

/-- The two-stage numbered map code, adding a new vertex adjacent to
both endpoints of the old oriented edge. -/
def triangleAtEdgeMapCode (code : MapCode)
    (site predecessor : Fin code.dartCount) : MapCode :=
  twoCornerEdgeMapCode (pendantMapCode code site)
    (pendantLeafDart code) (pendantOldDart code predecessor)

private theorem leaf_ne_old (code : MapCode)
    (predecessor : Fin code.dartCount) :
    pendantLeafDart code ≠ pendantOldDart code predecessor := by
  intro heq
  have h := congrArg
    (finSumFinEquiv : Fin code.dartCount ⊕ Fin 2 ≃
      Fin (code.dartCount + 2)).symm heq
  simp [pendantLeafDart, pendantOldDart] at h

/-- The second splice uses two distinct corners: the fresh leaf and an
old dart. -/
theorem triangleAtEdge_distinctCorners (code : MapCode)
    (site predecessor : Fin code.dartCount) :
    (pendantLeafDart code : Fin (pendantMapCode code site).dartCount) ≠
      pendantOldDart code predecessor :=
  leaf_ne_old code predecessor

/-- In the pendant map, the fresh leaf and the corner immediately before
the other old edge endpoint are on the same face. -/
theorem triangleAtEdge_sameFace (code : MapCode)
    (hwell : code.WellFormed)
    (site predecessor : Fin code.dartCount)
    (hpredecessor : code.rotation predecessor = code.pairing site)
    (hother : predecessor ≠ site) :
    ((pendantMapCode code site).facePermutation
      (pendantMapCode_wellFormed code hwell site)).SameCycle
        ((pendantMapCode code site).rotation (pendantLeafDart code))
        ((pendantMapCode code site).rotation
          (pendantOldDart code predecessor)) := by
  let enlarged := pendantMapCode code site
  let hnew := pendantMapCode_wellFormed code hwell site
  have hfirst :
      (enlarged.facePermutation hnew).SameCycle
        (pendantOldDart code (code.pairing site))
        (pendantRootDart code) := by
    refine ⟨1, ?_⟩
    change pendantRotation code site
      (appendedPairing code (pendantOldDart code (code.pairing site))) =
        pendantRootDart code
    simp [hwell.2.1 site]
  have hsecond :
      (enlarged.facePermutation hnew).SameCycle
        (pendantRootDart code) (pendantLeafDart code) := by
    refine ⟨1, ?_⟩
    change pendantRotation code site
      (appendedPairing code (pendantRootDart code)) =
        pendantLeafDart code
    simp
  have hcycle :
      (enlarged.facePermutation hnew).SameCycle
        (pendantLeafDart code)
        (pendantOldDart code (code.pairing site)) :=
    hsecond.symm.trans hfirst.symm
  simpa [enlarged, pendantMapCode,
    pendantRotation_old_other code hwell site predecessor hother,
    hpredecessor] using hcycle

/-- The two-stage insertion is an actual certified connected plane map. -/
def triangleAtEdgePlanarPottsInput (input : PlanarPottsInput)
    (site predecessor : Fin input.val.dartCount)
    (hpredecessor :
      input.val.rotation predecessor = input.val.pairing site)
    (hother : predecessor ≠ site) : PlanarPottsInput :=
  twoCornerPlanarPottsInput (pendantPlanarPottsInput input site)
    (pendantLeafDart input.val)
    (pendantOldDart input.val predecessor)
    (triangleAtEdge_distinctCorners input.val site predecessor)
    (triangleAtEdge_sameFace input.val input.property.1 site predecessor
      hpredecessor hother)

@[simp]
theorem triangleAtEdgePlanarPottsInput_dartCount
    (input : PlanarPottsInput)
    (site predecessor : Fin input.val.dartCount)
    (hpredecessor :
      input.val.rotation predecessor = input.val.pairing site)
    (hother : predecessor ≠ site) :
    (triangleAtEdgePlanarPottsInput input site predecessor
      hpredecessor hother).val.dartCount =
        input.val.dartCount + 4 := rfl

end Undec.Core.Holant.Problem
