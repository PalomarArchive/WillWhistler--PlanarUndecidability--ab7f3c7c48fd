module

public import Undec.Core.Holant.Problem.PlanarPottsSeriesSubdivideConnected
public import Undec.Core.Holant.Problem.PlanarPottsPendantMapOrbits
public import Undec.Core.Holant.Source.PermutationSwapOrbit

/-!
# Orbit counts for one numbered series subdivision

On faces, subdivision inserts one fresh point in each of the two
directed face steps through the old paired edge. The two insertions
preserve face-orbit count even when both old steps lie in one face.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open Undec.Core.Holant.Source.Permutation

/-- Old face permutation with two newly appended fixed points. -/
noncomputable def seriesBaseFacePerm (code : MapCode)
    (hwell : code.WellFormed) :
    Equiv.Perm (Fin (code.dartCount + 2)) :=
  finSumFinEquiv.symm.trans
    ((Equiv.Perm.sumCongr (code.facePermutation hwell) 1).trans
      finSumFinEquiv)

@[simp] theorem seriesBaseFacePerm_old (code : MapCode)
    (hwell : code.WellFormed) (dart : Fin code.dartCount) :
    seriesBaseFacePerm code hwell (pendantOldDart code dart) =
      pendantOldDart code (code.faceRotation dart) := by
  simp [seriesBaseFacePerm, pendantOldDart, MapCode.faceRotation]

@[simp] theorem seriesBaseFacePerm_root (code : MapCode)
    (hwell : code.WellFormed) :
    seriesBaseFacePerm code hwell (pendantRootDart code) =
      pendantRootDart code := by
  simp [seriesBaseFacePerm, pendantRootDart]

@[simp] theorem seriesBaseFacePerm_leaf (code : MapCode)
    (hwell : code.WellFormed) :
    seriesBaseFacePerm code hwell (pendantLeafDart code) =
      pendantLeafDart code := by
  simp [seriesBaseFacePerm, pendantLeafDart]

private theorem old_ne_root (code : MapCode)
    (dart : Fin code.dartCount) :
    pendantOldDart code dart ≠ pendantRootDart code := by
  intro heq
  have h := congrArg Fin.val heq
  simp [pendantOldDart, pendantRootDart] at h
  omega

private theorem old_ne_leaf (code : MapCode)
    (dart : Fin code.dartCount) :
    pendantOldDart code dart ≠ pendantLeafDart code := by
  intro heq
  have h := congrArg Fin.val heq
  simp [pendantOldDart, pendantLeafDart] at h
  omega

private theorem root_ne_leaf (code : MapCode) :
    pendantRootDart code ≠ pendantLeafDart code := by
  intro heq
  have h := congrArg Fin.val heq
  simp [pendantRootDart, pendantLeafDart] at h

private theorem faceRotation_injective (code : MapCode)
    (hwell : code.WellFormed) : Function.Injective code.faceRotation := by
  exact (code.facePermutation hwell).injective

/-- First splice the high new dart into the face step at `site`. -/
noncomputable def seriesFirstFacePerm (code : MapCode)
    (hwell : code.WellFormed) (site : Fin code.dartCount) :
    Equiv.Perm (Fin (code.dartCount + 2)) :=
  Equiv.swap
    (pendantOldDart code (code.faceRotation site))
    (pendantLeafDart code) *
      seriesBaseFacePerm code hwell

private theorem seriesFirstFacePerm_old_site (code : MapCode)
    (hwell : code.WellFormed) (site : Fin code.dartCount) :
    seriesFirstFacePerm code hwell site (pendantOldDart code site) =
      pendantLeafDart code := by
  simp [seriesFirstFacePerm, Equiv.Perm.mul_apply]

private theorem seriesFirstFacePerm_old_other (code : MapCode)
    (hwell : code.WellFormed)
    (site other : Fin code.dartCount) (hother : other ≠ site) :
    seriesFirstFacePerm code hwell site (pendantOldDart code other) =
      pendantOldDart code (code.faceRotation other) := by
  rw [seriesFirstFacePerm, Equiv.Perm.mul_apply, seriesBaseFacePerm_old]
  apply Equiv.swap_apply_of_ne_of_ne
  · intro heq
    have h := congrArg Fin.val heq
    simp [pendantOldDart] at h
    exact hother ((faceRotation_injective code hwell)
      (Fin.ext h))
  · exact old_ne_leaf code _

private theorem seriesFirstFacePerm_root (code : MapCode)
    (hwell : code.WellFormed) (site : Fin code.dartCount) :
    seriesFirstFacePerm code hwell site (pendantRootDart code) =
      pendantRootDart code := by
  rw [seriesFirstFacePerm, Equiv.Perm.mul_apply, seriesBaseFacePerm_root]
  exact Equiv.swap_apply_of_ne_of_ne
    (old_ne_root code _).symm (root_ne_leaf code)

private theorem seriesFirstFacePerm_leaf (code : MapCode)
    (hwell : code.WellFormed) (site : Fin code.dartCount) :
    seriesFirstFacePerm code hwell site (pendantLeafDart code) =
      pendantOldDart code (code.faceRotation site) := by
  simp [seriesFirstFacePerm, Equiv.Perm.mul_apply]

/-- Then splice the low new dart into the step at the old partner. -/
noncomputable def seriesSecondFacePerm (code : MapCode)
    (hwell : code.WellFormed) (site : Fin code.dartCount) :
    Equiv.Perm (Fin (code.dartCount + 2)) :=
  Equiv.swap
    (pendantOldDart code (code.faceRotation (code.pairing site)))
    (pendantRootDart code) *
      seriesFirstFacePerm code hwell site

private theorem seriesSecondFacePerm_old_site (code : MapCode)
    (hwell : code.WellFormed) (site : Fin code.dartCount) :
    seriesSecondFacePerm code hwell site
      (pendantOldDart code site) = pendantLeafDart code := by
  rw [seriesSecondFacePerm, Equiv.Perm.mul_apply,
    seriesFirstFacePerm_old_site]
  exact Equiv.swap_apply_of_ne_of_ne
    (old_ne_leaf code _).symm (root_ne_leaf code).symm

private theorem seriesSecondFacePerm_old_partner (code : MapCode)
    (hwell : code.WellFormed) (site : Fin code.dartCount) :
    seriesSecondFacePerm code hwell site
      (pendantOldDart code (code.pairing site)) =
      pendantRootDart code := by
  rw [seriesSecondFacePerm, Equiv.Perm.mul_apply,
    seriesFirstFacePerm_old_other code hwell site _
      (hwell.2.2 site)]
  exact Equiv.swap_apply_left _ _

private theorem seriesSecondFacePerm_old_other (code : MapCode)
    (hwell : code.WellFormed) (site other : Fin code.dartCount)
    (hsite : other ≠ site) (hpartner : other ≠ code.pairing site) :
    seriesSecondFacePerm code hwell site
      (pendantOldDart code other) =
      pendantOldDart code (code.faceRotation other) := by
  rw [seriesSecondFacePerm, Equiv.Perm.mul_apply,
    seriesFirstFacePerm_old_other code hwell site other hsite]
  apply Equiv.swap_apply_of_ne_of_ne
  · intro heq
    have h := congrArg Fin.val heq
    simp [pendantOldDart] at h
    exact hpartner ((faceRotation_injective code hwell) (Fin.ext h))
  · exact old_ne_root code _

private theorem seriesSecondFacePerm_root (code : MapCode)
    (hwell : code.WellFormed) (site : Fin code.dartCount) :
    seriesSecondFacePerm code hwell site (pendantRootDart code) =
      pendantOldDart code (code.faceRotation (code.pairing site)) := by
  rw [seriesSecondFacePerm, Equiv.Perm.mul_apply,
    seriesFirstFacePerm_root]
  exact Equiv.swap_apply_right _ _

private theorem seriesSecondFacePerm_leaf (code : MapCode)
    (hwell : code.WellFormed) (site : Fin code.dartCount) :
    seriesSecondFacePerm code hwell site (pendantLeafDart code) =
      pendantOldDart code (code.faceRotation site) := by
  rw [seriesSecondFacePerm, Equiv.Perm.mul_apply,
    seriesFirstFacePerm_leaf]
  apply Equiv.swap_apply_of_ne_of_ne
  · intro heq
    have h := congrArg Fin.val heq
    simp [pendantOldDart] at h
    exact (hwell.2.2 site) ((faceRotation_injective code hwell)
      (Fin.ext h.symm))
  · exact old_ne_root code _

/-- The two fresh singleton-face splices give the actual enlarged face
permutation, including when both old darts lie in one face orbit. -/
theorem seriesSubdivide_facePermutation_eq (code : MapCode)
    (hwell : code.WellFormed) (site : Fin code.dartCount) :
    (seriesSubdivideMapCode code site).facePermutation
      (seriesSubdivideMapCode_wellFormed code hwell site) =
        seriesSecondFacePerm code hwell site := by
  apply Equiv.ext
  intro dart
  change (seriesSubdivideMapCode code site).faceRotation dart =
    seriesSecondFacePerm code hwell site dart
  rcases pendantDart_cases code dart with ⟨old, rfl⟩ | rfl | rfl
  · by_cases hsite : old = site
    · subst old
      rw [seriesSubdivide_face_site code hwell site,
        seriesSecondFacePerm_old_site]
    · by_cases hpartner : old = code.pairing site
      · subst old
        rw [seriesSubdivide_face_partner,
          seriesSecondFacePerm_old_partner code hwell site]
      · rw [seriesSubdivide_face_old_other code hwell site old
          hsite hpartner,
          seriesSecondFacePerm_old_other code hwell site old
            hsite hpartner]
  · rw [seriesSubdivide_face_root code hwell site,
      seriesSecondFacePerm_root]
    simp [MapCode.faceRotation, hwell.2.1 site]
  · rw [seriesSubdivide_face_leaf,
      seriesSecondFacePerm_leaf]
    rfl

/-- Before the two face splices, the fresh darts are singleton orbits. -/
theorem orbitCount_seriesBaseFacePerm (code : MapCode)
    (hwell : code.WellFormed) :
    orbitCount (seriesBaseFacePerm code hwell) =
      orbitCount (code.facePermutation hwell) + 2 := by
  have hintertwine (dart : Fin code.dartCount ⊕ Fin 2) :
      seriesBaseFacePerm code hwell (finSumFinEquiv dart) =
        finSumFinEquiv
          ((Equiv.Perm.sumCongr (code.facePermutation hwell) 1) dart) := by
    cases dart with
    | inl old => simpa [pendantOldDart] using
        seriesBaseFacePerm_old code hwell old
    | inr fresh =>
        fin_cases fresh
        · simpa [pendantRootDart] using
            seriesBaseFacePerm_root code hwell
        · simpa [pendantLeafDart] using
            seriesBaseFacePerm_leaf code hwell
  have hconj := orbitCount_conj_equiv finSumFinEquiv
    (fun dart => (hintertwine dart).symm)
  rw [orbitCount_sumCongr, orbitCount_one] at hconj
  simpa using hconj.symm

private theorem not_sameCycle_of_fixed_second
    {α : Type*} (permutation : Equiv.Perm α)
    (first second : α)
    (hfixed : permutation second = second)
    (hne : first ≠ second) :
    ¬ permutation.SameCycle first second := by
  intro hsame
  exact hne (sameCycle_eq_of_fixed hsame.symm hfixed)

private theorem orbitCount_seriesFirstFacePerm (code : MapCode)
    (hwell : code.WellFormed) (site : Fin code.dartCount) :
    orbitCount (seriesFirstFacePerm code hwell site) + 1 =
      orbitCount (seriesBaseFacePerm code hwell) := by
  have hseparate :
      ¬ (seriesBaseFacePerm code hwell).SameCycle
          (pendantOldDart code (code.faceRotation site))
          (pendantLeafDart code) :=
    not_sameCycle_of_fixed_second _ _ _
      (seriesBaseFacePerm_leaf code hwell)
      (old_ne_leaf code _)
  exact orbitCount_swap_mul_of_not_sameCycle hseparate

private theorem orbitCount_seriesSecondFacePerm (code : MapCode)
    (hwell : code.WellFormed) (site : Fin code.dartCount) :
    orbitCount (seriesSecondFacePerm code hwell site) + 1 =
      orbitCount (seriesFirstFacePerm code hwell site) := by
  have hseparate :
      ¬ (seriesFirstFacePerm code hwell site).SameCycle
          (pendantOldDart code
            (code.faceRotation (code.pairing site)))
          (pendantRootDart code) :=
    not_sameCycle_of_fixed_second _ _ _
      (seriesFirstFacePerm_root code hwell site)
      (old_ne_root code _)
  exact orbitCount_swap_mul_of_not_sameCycle hseparate

/-- Inserting the two face darts preserves the number of face orbits. -/
theorem seriesSubdivideMapCode_faceCount (code : MapCode)
    (hwell : code.WellFormed) (site : Fin code.dartCount) :
    (seriesSubdivideMapCode code site).faceCount = code.faceCount := by
  let enlarged := seriesSubdivideMapCode code site
  have hnew := seriesSubdivideMapCode_wellFormed code hwell site
  rw [enlarged.faceCount_eq_orbitCount hnew,
    code.faceCount_eq_orbitCount hwell,
    seriesSubdivide_facePermutation_eq code hwell site]
  have hbase := orbitCount_seriesBaseFacePerm code hwell
  have hfirst := orbitCount_seriesFirstFacePerm code hwell site
  have hsecond := orbitCount_seriesSecondFacePerm code hwell site
  have hsum :
      orbitCount (seriesSecondFacePerm code hwell site) + 2 =
        orbitCount (code.facePermutation hwell) + 2 := by
    calc
      orbitCount (seriesSecondFacePerm code hwell site) + 2 =
          (orbitCount (seriesSecondFacePerm code hwell site) + 1) + 1 := by
            omega
      _ = orbitCount (seriesFirstFacePerm code hwell site) + 1 := by
        rw [hsecond]
      _ = orbitCount (seriesBaseFacePerm code hwell) := hfirst
      _ = orbitCount (code.facePermutation hwell) + 2 := hbase
  exact Nat.add_right_cancel hsum

/-- The new vertex rotation is one swap of the two freshly appended
fixed points, leaving the old rotation unchanged. -/
theorem seriesSubdivide_rotationPermutation_eq (code : MapCode)
    (hwell : code.WellFormed) (site : Fin code.dartCount) :
    (seriesSubdivideMapCode code site).rotationPermutation
      (seriesSubdivideMapCode_wellFormed code hwell site) =
        Equiv.swap (pendantRootDart code) (pendantLeafDart code) *
          appendedRotationPerm code hwell := by
  apply Equiv.ext
  intro dart
  change seriesSubdivideRotation code dart =
    (Equiv.swap (pendantRootDart code) (pendantLeafDart code) *
      appendedRotationPerm code hwell) dart
  change seriesSubdivideRotation code dart =
    Equiv.swap (pendantRootDart code) (pendantLeafDart code)
      (appendedRotationPerm code hwell dart)
  change Equiv.swap (pendantRootDart code) (pendantLeafDart code)
      (appendedRotation code dart) =
    Equiv.swap (pendantRootDart code) (pendantLeafDart code)
      (appendedRotationPerm code hwell dart)
  exact congrArg _ (appendedRotationPerm_apply code hwell dart).symm

/-- One new two-dart vertex contributes exactly one vertex orbit. -/
theorem seriesSubdivideMapCode_vertexCount (code : MapCode)
    (hwell : code.WellFormed) (site : Fin code.dartCount) :
    (seriesSubdivideMapCode code site).vertexCount =
      code.vertexCount + 1 := by
  let enlarged := seriesSubdivideMapCode code site
  have hnew := seriesSubdivideMapCode_wellFormed code hwell site
  rw [enlarged.vertexCount_eq_orbitCount hnew,
    code.vertexCount_eq_orbitCount hwell,
    seriesSubdivide_rotationPermutation_eq code hwell site]
  have hfixed :
      appendedRotationPerm code hwell (pendantLeafDart code) =
        pendantLeafDart code := by
    rw [appendedRotationPerm_apply]
    exact appendedRotation_leaf code
  have hseparate :
      ¬ (appendedRotationPerm code hwell).SameCycle
          (pendantRootDart code) (pendantLeafDart code) :=
    not_sameCycle_of_fixed_second _ _ _ hfixed (root_ne_leaf code)
  have hmerge := orbitCount_swap_mul_of_not_sameCycle hseparate
  have hbase := orbitCount_appendedRotationPerm code hwell
  rw [hbase] at hmerge
  have hsum :
      orbitCount (Equiv.swap (pendantRootDart code)
        (pendantLeafDart code) * appendedRotationPerm code hwell) + 1 =
      (orbitCount (code.rotationPermutation hwell) + 1) + 1 := by
    simpa only [show 2 = 1 + 1 by omega, Nat.add_assoc] using hmerge
  exact Nat.add_right_cancel hsum

theorem seriesSubdivideMapCode_edgeCount (code : MapCode)
    (site : Fin code.dartCount) :
    (seriesSubdivideMapCode code site).edgeCount =
      code.edgeCount + 1 := by
  simp only [MapCode.edgeCount, seriesSubdivideMapCode_dartCount]
  omega

/-- One edge and one vertex are added, while the faces are unchanged. -/
theorem seriesSubdivideMapCode_eulerCharacteristic (code : MapCode)
    (hwell : code.WellFormed) (site : Fin code.dartCount) :
    (seriesSubdivideMapCode code site).eulerCharacteristic =
      code.eulerCharacteristic := by
  unfold MapCode.eulerCharacteristic
  rw [seriesSubdivideMapCode_vertexCount code hwell site,
    seriesSubdivideMapCode_faceCount code hwell site,
    seriesSubdivideMapCode_edgeCount code site]
  push_cast
  ring

/-- A single series subdivision preserves the official combinatorial
plane certificate, with no nonloop or simplicity assumption. -/
def seriesSubdividePlanarPottsInput (input : PlanarPottsInput)
    (site : Fin input.val.dartCount) : PlanarPottsInput :=
  ⟨seriesSubdivideMapCode input.val site, by
    obtain ⟨hwell, hnonempty, hconnected, heuler⟩ := input.property
    refine ⟨seriesSubdivideMapCode_wellFormed input.val hwell site,
      ?_, seriesSubdivideMapCode_connected input.val hwell hconnected site,
      ?_⟩
    · simp
    · rw [seriesSubdivideMapCode_eulerCharacteristic input.val hwell site]
      exact heuler⟩

end Undec.Core.Holant.Problem
