module

public import Undec.Core.Holant.Problem.PlanarPottsRadialE5RedPathEndpoints
public import Undec.Core.Holant.Problem.PlanarPottsRadialRedSubdivisionBlue
public import Undec.Core.Holant.Source.PermutationCanonicalOrbitNumbering

/-!
# Old vertices in the red-subdivided E5 map

Red subdivision preserves the rotation on the old darts. Consequently,
the entire final rotation orbit of an old dart consists of old darts.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

private theorem radialE5OldDart_rotation_for_coverage
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (dart : Fin (radialSourceJoinedMap source.val source.property.1
      k hk).dartCount) :
    (radialSourceE5Input source k hk).val.rotation
        (radialE5OldDart source k hk dart) =
      radialE5OldDart source k hk
        ((radialSourceJoinedMap source.val source.property.1
          k hk).rotation dart) := by
  let hplane := radialSourceJoinedMap_isPlane_of_source
    source.val source.property k hk
  let extra := pottsE5RedPathLength k source.val.edgeCount - 1
  change (radialSourceJoinedRedSubdivisionState source.val
      source.property.1 k hk hplane extra).input.val.rotation
        ((radialSourceJoinedRedSubdivisionState source.val
          source.property.1 k hk hplane extra).oldDart dart) =
      (radialSourceJoinedRedSubdivisionState source.val
        source.property.1 k hk hplane extra).oldDart
          ((radialSourceJoinedMap source.val source.property.1
            k hk).rotation dart)
  exact radialSourceJoinedRedSubdivision_rotation_old
    source.val source.property.1 k hk hplane extra dart

/-- Every final dart in an old vertex's rotation orbit is an old dart. -/
theorem radialE5OldDart_sameCycle_coverage
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (base : Fin (radialSourceJoinedMap source.val source.property.1
      k hk).dartCount)
    (dart : Fin (radialSourceE5Input source k hk).val.dartCount)
    (hsame : ((radialSourceE5Input source k hk).val.rotationPermutation
      (radialSourceE5Input source k hk).property.1).SameCycle
        (radialE5OldDart source k hk base) dart) :
    ∃ old, dart = radialE5OldDart source k hk old := by
  let compactRotation :=
    (radialSourceJoinedMap source.val source.property.1 k hk).rotationPermutation
      (radialSourceJoinedMap_wellFormed source.val source.property.1 k hk)
  let outputRotation :=
    (radialSourceE5Input source k hk).val.rotationPermutation
      (radialSourceE5Input source k hk).property.1
  obtain ⟨power, hpower⟩ := hsame.exists_nat_pow_eq
  have hcommute (old : Fin (radialSourceJoinedMap source.val
      source.property.1 k hk).dartCount) :
      outputRotation (radialE5OldDart source k hk old) =
        radialE5OldDart source k hk (compactRotation old) := by
    simpa only [compactRotation, outputRotation,
      MapCode.rotationPermutation_apply] using
      radialE5OldDart_rotation_for_coverage source k hk old
  have hpow (n : ℕ) (old : Fin (radialSourceJoinedMap source.val
      source.property.1 k hk).dartCount) :
      (outputRotation ^ n) (radialE5OldDart source k hk old) =
        radialE5OldDart source k hk ((compactRotation ^ n) old) := by
    induction n with
    | zero => simp only [pow_zero, Equiv.Perm.one_apply]
    | succ n ih =>
        calc
          (outputRotation ^ (n + 1))
              (radialE5OldDart source k hk old) =
            outputRotation ((outputRotation ^ n)
              (radialE5OldDart source k hk old)) := by
                rw [pow_succ', Equiv.Perm.mul_apply]
          _ = outputRotation
              (radialE5OldDart source k hk ((compactRotation ^ n) old)) :=
                congrArg outputRotation ih
          _ = radialE5OldDart source k hk
              (compactRotation ((compactRotation ^ n) old)) :=
                hcommute _
          _ = radialE5OldDart source k hk
              ((compactRotation ^ (n + 1)) old) := by
                rw [pow_succ', Equiv.Perm.mul_apply]
  exact ⟨(compactRotation ^ power) base, hpower.symm.trans (hpow power base)⟩

/-- Numeric-orbit form of old-dart coverage. -/
theorem radialE5OldDart_orbit_coverage
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (base : Fin (radialSourceJoinedMap source.val source.property.1
      k hk).dartCount)
    (dart : Fin (radialSourceE5Input source k hk).val.dartCount)
    (horbit : canonicalOrbitIndex
      ((radialSourceE5Input source k hk).val.rotationPermutation
        (radialSourceE5Input source k hk).property.1) dart =
      canonicalOrbitIndex
        ((radialSourceE5Input source k hk).val.rotationPermutation
          (radialSourceE5Input source k hk).property.1)
        (radialE5OldDart source k hk base)) :
    ∃ old, dart = radialE5OldDart source k hk old := by
  apply radialE5OldDart_sameCycle_coverage source k hk base dart
  exact (canonicalOrbitIndex_eq_iff_sameCycle _ _ _).mp horbit.symm

end Undec.Core.Holant.Problem
