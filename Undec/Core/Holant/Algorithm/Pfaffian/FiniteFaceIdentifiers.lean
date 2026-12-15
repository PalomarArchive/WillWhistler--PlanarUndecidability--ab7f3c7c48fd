module

public import Undec.Core.Holant.Algorithm.Pfaffian.FaceDualParity
public import Undec.Core.Holant.Source.OrbitCountBridge

/-!
# Numeric identifiers for permutation faces

`MapCode.orbitMinAux` computes the least numbered dart visited during
a bounded orbit scan. For a permutation table, this dart is the unique
numeric identifier of its orbit. Applying the construction to a
well-formed map's face rotation gives an executable identifier whose
equality agrees exactly with equality in the proof-side face quotient.
-/

@[expose] public section

namespace Undec.Core.Holant.Algorithm.Pfaffian

open Undec.Core.Holant.Source

/-- Least numbered dart visited during a full finite orbit scan. -/
def permutationOrbitId {count : ℕ}
    (step : Fin count → Fin count) (dart : Fin count) : Fin count :=
  ⟨MapCode.orbitMinAux step count dart dart.val,
    lt_of_le_of_lt (MapCode.orbitMinAux_le_seed step count dart dart.val)
      dart.isLt⟩

theorem permutationOrbitId_le {count : ℕ}
    (step : Fin count → Fin count) (dart : Fin count) :
    permutationOrbitId step dart ≤ dart := by
  exact Fin.le_def.mpr
    (MapCode.orbitMinAux_le_seed step count dart dart.val)

/-- The computed identifier is itself in the original permutation
orbit. -/
theorem permutationOrbitId_sameCycle {count : ℕ}
    (permutation : Equiv.Perm (Fin count))
    (dart : Fin count) :
    permutation.SameCycle dart
      (permutationOrbitId permutation dart) := by
  rcases MapCode.orbitMinAux_attains
      (permutation : Fin count → Fin count)
      count dart dart.val with hseed | ⟨iterate, _, _, hiterate⟩
  · have hid : permutationOrbitId permutation dart = dart :=
      Fin.ext hseed
    rw [hid]
  · refine ⟨iterate, ?_⟩
    rw [zpow_natCast]
    apply Fin.ext
    rw [Equiv.Perm.iterate_eq_pow] at hiterate
    exact hiterate.symm

/-- The computed identifier is no larger than every dart in its
permutation orbit. -/
theorem permutationOrbitId_le_of_sameCycle {count : ℕ}
    (permutation : Equiv.Perm (Fin count))
    (dart other : Fin count)
    (hsame : permutation.SameCycle dart other) :
    permutationOrbitId permutation dart ≤ other := by
  obtain ⟨iterate, hbound, hiterate⟩ :=
    Undec.Core.Holant.Source.Permutation.sameCycle_exists_pow_le
      permutation dart other hsame
  cases iterate with
  | zero =>
      simpa only [pow_zero, one_apply] using
        (permutationOrbitId_le permutation dart).trans
          (le_of_eq hiterate)
  | succ previous =>
      have hmin := MapCode.orbitMinAux_le_iterate
        (permutation : Fin count → Fin count)
        count dart dart.val (previous + 1)
          (by omega) hbound
      rw [Equiv.Perm.iterate_eq_pow, hiterate] at hmin
      exact Fin.le_def.mpr hmin

/-- The numeric identifiers coincide precisely on the same orbit. -/
theorem permutationOrbitId_eq_iff_sameCycle {count : ℕ}
    (permutation : Equiv.Perm (Fin count))
    (first last : Fin count) :
    permutationOrbitId permutation first =
        permutationOrbitId permutation last ↔
      permutation.SameCycle first last := by
  constructor
  · intro hid
    have hfirst := permutationOrbitId_sameCycle permutation first
    have hlast := permutationOrbitId_sameCycle permutation last
    rw [hid] at hfirst
    exact Equiv.Perm.SameCycle.trans hfirst hlast.symm
  · intro hsame
    have hfirst : permutationOrbitId permutation first ≤
        permutationOrbitId permutation last := by
      apply permutationOrbitId_le_of_sameCycle permutation first
      exact Equiv.Perm.SameCycle.trans hsame
        (permutationOrbitId_sameCycle permutation last)
    have hlast : permutationOrbitId permutation last ≤
        permutationOrbitId permutation first := by
      apply permutationOrbitId_le_of_sameCycle permutation last
      exact Equiv.Perm.SameCycle.trans hsame.symm
        (permutationOrbitId_sameCycle permutation first)
    exact le_antisymm hfirst hlast

/-- Scanning an orbit from its canonical identifier returns that same
identifier. -/
theorem permutationOrbitId_idempotent {count : ℕ}
    (permutation : Equiv.Perm (Fin count))
    (dart : Fin count) :
    permutationOrbitId permutation
        (permutationOrbitId permutation dart) =
      permutationOrbitId permutation dart := by
  exact ((permutationOrbitId_eq_iff_sameCycle permutation dart
    (permutationOrbitId permutation dart)).mpr
      (permutationOrbitId_sameCycle permutation dart)).symm

/-- Executable numeric identifier of a face in a combinatorial map. -/
def mapFaceId (code : MapCode)
    (dart : Fin code.dartCount) : Fin code.dartCount :=
  permutationOrbitId code.faceRotation dart

/-- Numeric face-identifier equality matches equality of proof-side
face orbits. -/
theorem mapFaceId_eq_iff_faceOrbit_eq
    (code : MapCode) (hwell : code.WellFormed)
    (first last : Fin code.dartCount) :
    mapFaceId code first = mapFaceId code last ↔
      (⟦first⟧ : FaceOrbit
        (code.componentPermutationSystem hwell)) = ⟦last⟧ := by
  have htable : code.faceRotation =
      (code.facePermutation hwell : Fin code.dartCount → Fin code.dartCount) :=
    funext (code.facePermutation_apply hwell)
  rw [show mapFaceId code first =
      permutationOrbitId (code.facePermutation hwell) first by
        simp [mapFaceId, htable],
    show mapFaceId code last =
      permutationOrbitId (code.facePermutation hwell) last by
        simp [mapFaceId, htable],
    permutationOrbitId_eq_iff_sameCycle]
  constructor
  · intro hsame
    exact Quotient.sound hsame
  · intro hquot
    exact Quotient.exact hquot

/-- A numeric face is a dart number fixed by the canonical face-ID
operation. These form an executable finite subtype. -/
abbrev NumericFace (code : MapCode) :=
  {identifier : Fin code.dartCount //
    mapFaceId code identifier = identifier}

/-- Every dart determines a numeric face identifier. -/
def numericFaceOfDart (code : MapCode) (hwell : code.WellFormed)
    (dart : Fin code.dartCount) : NumericFace code :=
  ⟨mapFaceId code dart, by
    have htable : code.faceRotation =
        (code.facePermutation hwell :
          Fin code.dartCount → Fin code.dartCount) :=
      funext (code.facePermutation_apply hwell)
    simpa only [mapFaceId, htable] using
      permutationOrbitId_idempotent
        (code.facePermutation hwell) dart⟩

/-- Numeric fixed-point face identifiers are in bijection with the
mathematical face-orbit quotient. -/
noncomputable def numericFaceEquiv
    (code : MapCode) (hwell : code.WellFormed) :
    NumericFace code ≃
      FaceOrbit (code.componentPermutationSystem hwell) where
  toFun := fun face => ⟦face.val⟧
  invFun := Quotient.lift
    (numericFaceOfDart code hwell)
    (by
      intro first last hsame
      apply Subtype.ext
      exact (mapFaceId_eq_iff_faceOrbit_eq
        code hwell first last).mpr (Quotient.sound hsame))
  left_inv := by
    intro face
    apply Subtype.ext
    exact face.property
  right_inv := by
    intro face
    refine Quotient.inductionOn face ?_
    intro dart
    change (⟦mapFaceId code dart⟧ :
      FaceOrbit (code.componentPermutationSystem hwell)) = ⟦dart⟧
    exact (mapFaceId_eq_iff_faceOrbit_eq code hwell
      (mapFaceId code dart) dart).mp
        (numericFaceOfDart code hwell dart).property

/-- The numeric face of a dart maps back to that dart's orbit. -/
theorem numericFaceEquiv_numericFaceOfDart
    (code : MapCode) (hwell : code.WellFormed)
    (dart : Fin code.dartCount) :
    numericFaceEquiv code hwell
        (numericFaceOfDart code hwell dart) =
      (⟦dart⟧ : FaceOrbit
        (code.componentPermutationSystem hwell)) := by
  exact (numericFaceEquiv code hwell).right_inv ⟦dart⟧

end Undec.Core.Holant.Algorithm.Pfaffian
