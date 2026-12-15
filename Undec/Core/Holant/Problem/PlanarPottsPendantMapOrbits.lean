module

public import Undec.Core.Holant.Problem.PlanarPottsPendantColouring
public import Undec.Core.Holant.Source.PermutationOrbitSum
public import Undec.Core.Holant.Source.PermutationSwapOrbit
public import Undec.Core.Holant.Source.MapPermutations
public import Undec.Core.Holant.Source.PairingParity
public import Mathlib.Tactic

/-!
# Vertex and face orbit changes under a pendant insertion

The appended edge starts as a disjoint two-dart map. Swapping one old
rotation target with the new root dart merges one old vertex orbit with
the root singleton. In the face permutation the same swap merges one
old face with the new edge's face. Consequently vertices and edges each
increase by one, faces stay fixed, and Euler characteristic is preserved.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open Undec.Core.Holant.Source.Permutation

/-- Number the original darts followed by the two appended darts. -/
def dartSumEquiv (code : MapCode) :
    Fin code.dartCount ⊕ Fin 2 ≃ Fin (code.dartCount + 2) :=
  finSumFinEquiv

/-- Proof-side appended rotation, before the splice. -/
noncomputable def appendedRotationPerm (code : MapCode)
    (hwell : code.WellFormed) :
    Equiv.Perm (Fin (code.dartCount + 2)) :=
  (dartSumEquiv code).symm.trans
    ((Equiv.Perm.sumCongr (code.rotationPermutation hwell) 1).trans
      (dartSumEquiv code))

@[simp]
theorem appendedRotationPerm_apply (code : MapCode)
    (hwell : code.WellFormed) (dart : Fin (code.dartCount + 2)) :
    appendedRotationPerm code hwell dart = appendedRotation code dart := by
  rfl

/-- Proof-side appended pairing of the old edges and new edge. -/
noncomputable def appendedPairingPerm (code : MapCode)
    (hwell : code.WellFormed) :
    Equiv.Perm (Fin (code.dartCount + 2)) :=
  (dartSumEquiv code).symm.trans
    ((Equiv.Perm.sumCongr (code.pairingPermutation hwell)
      (Equiv.swap (0 : Fin 2) 1)).trans (dartSumEquiv code))

@[simp]
theorem appendedPairingPerm_apply (code : MapCode)
    (hwell : code.WellFormed) (dart : Fin (code.dartCount + 2)) :
    appendedPairingPerm code hwell dart = appendedPairing code dart := by
  rfl

/-- The face permutation before the splice. -/
noncomputable def appendedFacePerm (code : MapCode)
    (hwell : code.WellFormed) :
    Equiv.Perm (Fin (code.dartCount + 2)) :=
  appendedPairingPerm code hwell |>.trans (appendedRotationPerm code hwell)

@[simp]
theorem appendedFacePerm_apply (code : MapCode)
    (hwell : code.WellFormed) (dart : Fin (code.dartCount + 2)) :
    appendedFacePerm code hwell dart =
      appendedRotation code (appendedPairing code dart) := by
  rfl

/-- The old face permutation acts on the old summand, and the new edge
pairing is the unique two-cycle on the fresh summand. -/
theorem appendedFacePerm_intertwines (code : MapCode)
    (hwell : code.WellFormed)
    (dart : Fin code.dartCount ⊕ Fin 2) :
    appendedFacePerm code hwell ((dartSumEquiv code) dart) =
      (dartSumEquiv code)
        ((Equiv.Perm.sumCongr (code.facePermutation hwell)
          (Equiv.swap (0 : Fin 2) 1)) dart) := by
  cases dart with
  | inl old =>
      change appendedRotation code
        (appendedPairing code (pendantOldDart code old)) =
        pendantOldDart code (code.faceRotation old)
      simp [MapCode.faceRotation]
  | inr fresh =>
      fin_cases fresh
      · change appendedRotation code
          (appendedPairing code (pendantRootDart code)) =
          pendantLeafDart code
        simp
      · change appendedRotation code
          (appendedPairing code (pendantLeafDart code)) =
          pendantRootDart code
        simp

/-- The appended rotation is the disjoint sum of the old rotation and
two fresh fixed points, up to numeric relabelling. -/
theorem appendedRotationPerm_intertwines (code : MapCode)
    (hwell : code.WellFormed)
    (dart : Fin code.dartCount ⊕ Fin 2) :
    appendedRotationPerm code hwell ((dartSumEquiv code) dart) =
      (dartSumEquiv code)
        ((Equiv.Perm.sumCongr (code.rotationPermutation hwell) 1) dart) := by
  cases dart <;> simp [appendedRotationPerm, dartSumEquiv]

private theorem orbitCount_finTwo_swap :
    orbitCount (Equiv.swap (0 : Fin 2) 1) = 1 := by
  have hseparate : ¬ (1 : Equiv.Perm (Fin 2)).SameCycle 0 1 := by
    intro hsame
    have heq := sameCycle_eq_of_fixed hsame (by simp)
    exact Fin.zero_ne_one heq.symm
  have h := orbitCount_swap_mul_of_not_sameCycle
    (permutation := (1 : Equiv.Perm (Fin 2))) hseparate
  simpa [orbitCount_one] using h

/-- Appending a disjoint two-dart edge adds two vertex cycles. -/
theorem orbitCount_appendedRotationPerm (code : MapCode)
    (hwell : code.WellFormed) :
    orbitCount (appendedRotationPerm code hwell) =
      orbitCount (code.rotationPermutation hwell) + 2 := by
  have hconj := orbitCount_conj_equiv
    (dartSumEquiv code)
    (fun dart => (appendedRotationPerm_intertwines code hwell dart).symm)
  rw [orbitCount_sumCongr, orbitCount_one] at hconj
  simpa using hconj.symm

/-- Appending a disjoint two-dart edge adds one face cycle. -/
theorem orbitCount_appendedFacePerm (code : MapCode)
    (hwell : code.WellFormed) :
    orbitCount (appendedFacePerm code hwell) =
      orbitCount (code.facePermutation hwell) + 1 := by
  have hconj := orbitCount_conj_equiv
    (dartSumEquiv code)
    (fun dart => (appendedFacePerm_intertwines code hwell dart).symm)
  rw [orbitCount_sumCongr, orbitCount_finTwo_swap] at hconj
  exact hconj.symm

private theorem rotation_merge_points_separate (code : MapCode)
    (hwell : code.WellFormed) (site : Fin code.dartCount) :
    ¬ (appendedRotationPerm code hwell).SameCycle
      (pendantOldDart code (code.rotation site))
      (pendantRootDart code) := by
  have hsum := not_sameCycle_sumCongr_inl_inr
    (code.rotationPermutation hwell) (1 : Equiv.Perm (Fin 2))
    (code.rotation site) 0
  have htransport := sameCycle_congr (dartSumEquiv code)
    (fun dart => (appendedRotationPerm_intertwines code hwell dart).symm)
    (.inl (code.rotation site)) (.inr (0 : Fin 2))
  intro hsame
  exact hsum (htransport.mpr (by simpa [dartSumEquiv,
    pendantOldDart, pendantRootDart] using hsame))

/-- Before pendant splicing, the old face target and the fresh edge face
belong to distinct cycles. Reused by a second, same-face edge splice. -/
theorem face_merge_points_separate (code : MapCode)
    (hwell : code.WellFormed) (site : Fin code.dartCount) :
    ¬ (appendedFacePerm code hwell).SameCycle
      (pendantOldDart code (code.rotation site))
      (pendantRootDart code) := by
  have hsum := not_sameCycle_sumCongr_inl_inr
    (code.facePermutation hwell) (Equiv.swap (0 : Fin 2) 1)
    (code.rotation site) 0
  have htransport := sameCycle_congr (dartSumEquiv code)
    (fun dart => (appendedFacePerm_intertwines code hwell dart).symm)
    (.inl (code.rotation site)) (.inr (0 : Fin 2))
  intro hsame
  exact hsum (htransport.mpr (by simpa [dartSumEquiv,
    pendantOldDart, pendantRootDart] using hsame))

/-- Proof-side new rotation is a target swap after the disjoint append. -/
theorem pendantRotationPermutation_eq (code : MapCode)
    (hwell : code.WellFormed) (site : Fin code.dartCount) :
    (pendantMapCode code site).rotationPermutation
        (pendantMapCode_wellFormed code hwell site) =
      Equiv.swap
        (pendantOldDart code (code.rotation site))
        (pendantRootDart code) *
          appendedRotationPerm code hwell := by
  apply Equiv.ext
  intro dart
  change pendantRotation code site dart =
    Equiv.swap
      (pendantOldDart code (code.rotation site))
      (pendantRootDart code) (appendedRotation code dart)
  rfl

/-- Proof-side new face permutation is the same target swap after the
disjoint append's face permutation. -/
theorem pendantFacePermutation_eq (code : MapCode)
    (hwell : code.WellFormed) (site : Fin code.dartCount) :
    (pendantMapCode code site).facePermutation
        (pendantMapCode_wellFormed code hwell site) =
      Equiv.swap
        (pendantOldDart code (code.rotation site))
        (pendantRootDart code) *
          appendedFacePerm code hwell := by
  apply Equiv.ext
  intro dart
  change pendantRotation code site (appendedPairing code dart) =
    Equiv.swap
      (pendantOldDart code (code.rotation site))
      (pendantRootDart code)
      (appendedRotation code (appendedPairing code dart))
  rfl

/-- The splice merges the root singleton into one old vertex cycle. -/
theorem orbitCount_pendantRotationPermutation (code : MapCode)
    (hwell : code.WellFormed) (site : Fin code.dartCount) :
    orbitCount
        ((pendantMapCode code site).rotationPermutation
          (pendantMapCode_wellFormed code hwell site)) =
      orbitCount (code.rotationPermutation hwell) + 1 := by
  rw [pendantRotationPermutation_eq code hwell site]
  have hmerge := orbitCount_swap_mul_of_not_sameCycle
    (permutation := appendedRotationPerm code hwell)
    (rotation_merge_points_separate code hwell site)
  rw [orbitCount_appendedRotationPerm] at hmerge
  exact Nat.add_right_cancel
    (show orbitCount
        (Equiv.swap
          (pendantOldDart code (code.rotation site))
          (pendantRootDart code) * appendedRotationPerm code hwell) + 1 =
        (orbitCount (code.rotationPermutation hwell) + 1) + 1 by
      simpa [Nat.add_assoc] using hmerge)

/-- The splice merges the new edge face into one old face. -/
theorem orbitCount_pendantFacePermutation (code : MapCode)
    (hwell : code.WellFormed) (site : Fin code.dartCount) :
    orbitCount
        ((pendantMapCode code site).facePermutation
          (pendantMapCode_wellFormed code hwell site)) =
      orbitCount (code.facePermutation hwell) := by
  rw [pendantFacePermutation_eq code hwell site]
  have hmerge := orbitCount_swap_mul_of_not_sameCycle
    (permutation := appendedFacePerm code hwell)
    (face_merge_points_separate code hwell site)
  rw [orbitCount_appendedFacePerm] at hmerge
  exact Nat.add_right_cancel hmerge

/-- Inserting a pendant edge adds exactly one vertex. -/
theorem pendantMapCode_vertexCount (code : MapCode)
    (hwell : code.WellFormed) (site : Fin code.dartCount) :
    (pendantMapCode code site).vertexCount = code.vertexCount + 1 := by
  rw [(pendantMapCode code site).vertexCount_eq_orbitCount
    (pendantMapCode_wellFormed code hwell site),
    code.vertexCount_eq_orbitCount hwell]
  exact orbitCount_pendantRotationPermutation code hwell site

/-- Inserting a pendant edge leaves the number of faces unchanged. -/
theorem pendantMapCode_faceCount (code : MapCode)
    (hwell : code.WellFormed) (site : Fin code.dartCount) :
    (pendantMapCode code site).faceCount = code.faceCount := by
  rw [(pendantMapCode code site).faceCount_eq_orbitCount
    (pendantMapCode_wellFormed code hwell site),
    code.faceCount_eq_orbitCount hwell]
  exact orbitCount_pendantFacePermutation code hwell site

/-- The added pair contributes exactly one edge. -/
theorem pendantMapCode_edgeCount (code : MapCode)
    (hwell : code.WellFormed) (site : Fin code.dartCount) :
    (pendantMapCode code site).edgeCount = code.edgeCount + 1 := by
  obtain ⟨half, hcount⟩ := code.dartCount_even hwell
  simp [MapCode.edgeCount, hcount, pendantMapCode]

/-- Pendant insertion preserves the Euler characteristic of the map. -/
theorem pendantMapCode_eulerCharacteristic (code : MapCode)
    (hwell : code.WellFormed) (site : Fin code.dartCount) :
    (pendantMapCode code site).eulerCharacteristic =
      code.eulerCharacteristic := by
  rw [MapCode.eulerCharacteristic, MapCode.eulerCharacteristic,
    pendantMapCode_vertexCount code hwell site,
    pendantMapCode_faceCount code hwell site,
    pendantMapCode_edgeCount code hwell site]
  push_cast
  ring

end Undec.Core.Holant.Problem
