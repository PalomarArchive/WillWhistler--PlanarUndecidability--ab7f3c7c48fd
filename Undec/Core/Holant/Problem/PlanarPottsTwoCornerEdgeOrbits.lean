module

public import Undec.Core.Holant.Problem.PlanarPottsTwoCornerEdgeCode
public import Undec.Core.Holant.Problem.PlanarPottsPendantMapOrbits

/-!
# Vertex and face orbits under a second corner splice

The first splice is exactly the existing pendant operation. A second
target swap merges the remaining fresh vertex into an old vertex, so the
vertex count returns to its original value. When both selected face
targets lie on the same old face, the second swap splits that face and
adds one face, balancing the one new edge in Euler's formula.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open Undec.Core.Holant.Source.Permutation

/-- The second rotation target swap applied to the pendant rotation. -/
theorem twoCornerEdgeRotationPermutation_eq (code : MapCode)
    (hwell : code.WellFormed)
    (first second : Fin code.dartCount) :
    (twoCornerEdgeMapCode code first second).rotationPermutation
        (twoCornerEdgeMapCode_wellFormed code hwell first second) =
      Equiv.swap
        (pendantOldDart code (code.rotation second))
        (pendantLeafDart code) *
          (show Equiv.Perm (Fin (code.dartCount + 2)) from
            (pendantMapCode code first).rotationPermutation
              (pendantMapCode_wellFormed code hwell first)) := by
  apply Equiv.ext
  intro dart
  rfl

/-- The same second target swap acts on the face permutation. -/
theorem twoCornerEdgeFacePermutation_eq (code : MapCode)
    (hwell : code.WellFormed)
    (first second : Fin code.dartCount) :
    (twoCornerEdgeMapCode code first second).facePermutation
        (twoCornerEdgeMapCode_wellFormed code hwell first second) =
      Equiv.swap
        (pendantOldDart code (code.rotation second))
        (pendantLeafDart code) *
          (show Equiv.Perm (Fin (code.dartCount + 2)) from
            (pendantMapCode code first).facePermutation
              (pendantMapCode_wellFormed code hwell first)) := by
  apply Equiv.ext
  intro dart
  rfl

private theorem old_ne_leaf (code : MapCode)
    (dart : Fin code.dartCount) :
    pendantOldDart code dart ≠ pendantLeafDart code := by
  intro heq
  have h := congrArg
    (finSumFinEquiv : Fin code.dartCount ⊕ Fin 2 ≃
      Fin (code.dartCount + 2)).symm heq
  simp [pendantOldDart, pendantLeafDart] at h

/-- The second new dart is still a singleton vertex after the first
splice and is therefore separate from every old rotation target. -/
theorem secondVertex_separate_after_pendant (code : MapCode)
    (hwell : code.WellFormed)
    (first second : Fin code.dartCount) :
    ¬ ((pendantMapCode code first).rotationPermutation
        (pendantMapCode_wellFormed code hwell first)).SameCycle
          (pendantOldDart code (code.rotation second))
          (pendantLeafDart code) := by
  intro hsame
  have hfixed :
      (pendantMapCode code first).rotationPermutation
          (pendantMapCode_wellFormed code hwell first)
          (pendantLeafDart code) =
        pendantLeafDart code := by
    change pendantRotation code first (pendantLeafDart code) =
      pendantLeafDart code
    exact pendantRotation_leaf code first
  have heq := sameCycle_eq_of_fixed hsame.symm hfixed
  exact old_ne_leaf code _ heq

/-- The second splice consumes the extra singleton vertex introduced by
the disjoint append, leaving the old number of vertices. -/
theorem orbitCount_twoCornerEdgeRotationPermutation (code : MapCode)
    (hwell : code.WellFormed)
    (first second : Fin code.dartCount) :
    orbitCount
        ((twoCornerEdgeMapCode code first second).rotationPermutation
          (twoCornerEdgeMapCode_wellFormed code hwell first second)) =
      orbitCount (code.rotationPermutation hwell) := by
  rw [twoCornerEdgeRotationPermutation_eq code hwell first second]
  have hmerge := orbitCount_swap_mul_of_not_sameCycle
    (secondVertex_separate_after_pendant code hwell first second)
  rw [orbitCount_pendantRotationPermutation code hwell first] at hmerge
  exact Nat.add_right_cancel hmerge

/-- A common old face is retained after the first merge splice and now
also contains the still-fresh second edge dart. -/
theorem sameFaceTargets_after_pendant (code : MapCode)
    (hwell : code.WellFormed)
    (first second : Fin code.dartCount)
    (hsame : (code.facePermutation hwell).SameCycle
      (code.rotation first) (code.rotation second)) :
    ((pendantMapCode code first).facePermutation
      (pendantMapCode_wellFormed code hwell first)).SameCycle
        (pendantOldDart code (code.rotation second))
        (pendantLeafDart code) := by
  have hsum :
      (Equiv.Perm.sumCongr (code.facePermutation hwell)
        (Equiv.swap (0 : Fin 2) 1)).SameCycle
          (.inl (code.rotation first))
          (.inl (code.rotation second)) :=
    (sameCycle_sumCongr_inl _ _ _ _).mpr hsame
  have htransport := sameCycle_congr
    (finSumFinEquiv : Fin code.dartCount ⊕ Fin 2 ≃
      Fin (code.dartCount + 2))
    (fun dart => (appendedFacePerm_intertwines code hwell dart).symm)
    (.inl (code.rotation first))
    (.inl (code.rotation second))
  have happended :
      (appendedFacePerm code hwell).SameCycle
        (pendantOldDart code (code.rotation first))
        (pendantOldDart code (code.rotation second)) := by
    simpa [pendantOldDart] using htransport.mp hsum
  have hmerged :
      ((pendantMapCode code first).facePermutation
        (pendantMapCode_wellFormed code hwell first)).SameCycle
          (pendantOldDart code (code.rotation first))
          (pendantOldDart code (code.rotation second)) := by
    rw [pendantFacePermutation_eq code hwell first]
    exact sameCycle_swap_mul_of_sameCycle_of_not_sameCycle
      (face_merge_points_separate code hwell first) happended
  have hleafFirst :
      ((pendantMapCode code first).facePermutation
        (pendantMapCode_wellFormed code hwell first)).SameCycle
          (pendantLeafDart code)
          (pendantOldDart code (code.rotation first)) := by
    refine ⟨1, ?_⟩
    change pendantRotation code first
        (appendedPairing code (pendantLeafDart code)) =
      pendantOldDart code (code.rotation first)
    simp
  exact hmerged.symm.trans hleafFirst.symm

/-- A same-face second splice splits the merged face, adding one face
relative to the original map. -/
theorem orbitCount_twoCornerEdgeFacePermutation (code : MapCode)
    (hwell : code.WellFormed)
    (first second : Fin code.dartCount)
    (hsame : (code.facePermutation hwell).SameCycle
      (code.rotation first) (code.rotation second)) :
    orbitCount
        ((twoCornerEdgeMapCode code first second).facePermutation
          (twoCornerEdgeMapCode_wellFormed code hwell first second)) =
      orbitCount (code.facePermutation hwell) + 1 := by
  rw [twoCornerEdgeFacePermutation_eq code hwell first second]
  have hsplit := orbitCount_swap_mul_of_sameCycle
    (old_ne_leaf code _) (sameFaceTargets_after_pendant
      code hwell first second hsame)
  exact hsplit.trans (congrArg (fun count : ℕ => count + 1)
    (orbitCount_pendantFacePermutation code hwell first))

/-- A two-corner edge insertion does not create a graph vertex. -/
theorem twoCornerEdgeMapCode_vertexCount (code : MapCode)
    (hwell : code.WellFormed)
    (first second : Fin code.dartCount) :
    (twoCornerEdgeMapCode code first second).vertexCount =
      code.vertexCount := by
  rw [(twoCornerEdgeMapCode code first second).vertexCount_eq_orbitCount
    (twoCornerEdgeMapCode_wellFormed code hwell first second),
    code.vertexCount_eq_orbitCount hwell]
  exact orbitCount_twoCornerEdgeRotationPermutation code hwell first second

/-- Inserting inside one old face creates exactly one new face. -/
theorem twoCornerEdgeMapCode_faceCount (code : MapCode)
    (hwell : code.WellFormed)
    (first second : Fin code.dartCount)
    (hsame : (code.facePermutation hwell).SameCycle
      (code.rotation first) (code.rotation second)) :
    (twoCornerEdgeMapCode code first second).faceCount =
      code.faceCount + 1 := by
  rw [(twoCornerEdgeMapCode code first second).faceCount_eq_orbitCount
    (twoCornerEdgeMapCode_wellFormed code hwell first second),
    code.faceCount_eq_orbitCount hwell]
  exact orbitCount_twoCornerEdgeFacePermutation
    code hwell first second hsame

/-- The new pair contributes exactly one edge. -/
theorem twoCornerEdgeMapCode_edgeCount (code : MapCode)
    (hwell : code.WellFormed)
    (first second : Fin code.dartCount) :
    (twoCornerEdgeMapCode code first second).edgeCount =
      code.edgeCount + 1 := by
  obtain ⟨half, hcount⟩ := code.dartCount_even hwell
  simp [MapCode.edgeCount, hcount, twoCornerEdgeMapCode]

/-- Insertion into one face preserves the Euler characteristic. -/
theorem twoCornerEdgeMapCode_eulerCharacteristic (code : MapCode)
    (hwell : code.WellFormed)
    (first second : Fin code.dartCount)
    (hsame : (code.facePermutation hwell).SameCycle
      (code.rotation first) (code.rotation second)) :
    (twoCornerEdgeMapCode code first second).eulerCharacteristic =
      code.eulerCharacteristic := by
  rw [MapCode.eulerCharacteristic, MapCode.eulerCharacteristic,
    twoCornerEdgeMapCode_vertexCount code hwell first second,
    twoCornerEdgeMapCode_faceCount code hwell first second hsame,
    twoCornerEdgeMapCode_edgeCount code hwell first second]
  push_cast
  ring

end Undec.Core.Holant.Problem
