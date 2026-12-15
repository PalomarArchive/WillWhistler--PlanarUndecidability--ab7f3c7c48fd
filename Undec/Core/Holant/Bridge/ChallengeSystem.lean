module

public import Undec.Core.Holant.Bridge.ChallengeVertex
public import Undec.Core.Holant.Source.MapGeneratedComponents

/-!
# Raw-code components as a two-permutation system

The statement's rotation and edge flip generate precisely the components
counted by the integrated combinatorial map. This adapter makes the neutral
permutation-system sum and surgery lemmas available to concrete input codes.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Source

def rawPermutationSystem (code : RawCode)
    (rotation : Equiv.Perm (Dart code)) :
    PermutationSystem (Dart code) where
  left := rotation
  right := flipPerm code

/-- The statement's rank-minimum orbit count is the usual finite
permutation-orbit count. -/
theorem rawOrbitCount_eq (code : RawCode)
    (permutation : Equiv.Perm (Dart code)) :
    orbitCount code permutation =
      Permutation.orbitCount permutation := by
  calc
    orbitCount code permutation =
        MapCode.countOrbits
          (transportPerm (dartEquiv code) permutation) :=
      (countOrbits_dartEquiv code permutation).symm
    _ = Permutation.orbitCount
          (transportPerm (dartEquiv code) permutation) := by
      apply Permutation.countOrbits_eq_orbitCount
      intro dart
      rfl
    _ = Permutation.orbitCount permutation := by
      symm
      apply Permutation.orbitCount_conj_equiv (dartEquiv code)
      intro dart
      simp [transportPerm]

/-- The dart numbering of the integrated map simultaneously conjugates its
two component generators to the raw input's rotation and edge flip. -/
noncomputable def rawSystemMapIsomorphism (code : RawCode)
    (rotation : Equiv.Perm (Dart code)) :
    PermutationSystem.Isomorphism
      (rawPermutationSystem code rotation)
      ((toMapCode code rotation).componentPermutationSystem
        (toMapCode_wellFormed code rotation)) where
  pointEquiv := dartEquiv code
  left_commutes := by
    intro dart
    change dartEquiv code (rotation dart) =
      (toMapCode code rotation).rotation (dartEquiv code dart)
    exact (toMapCode_rotation_dart code rotation dart).symm
  right_commutes := by
    intro dart
    change dartEquiv code (flipDart dart) =
      (toMapCode code rotation).pairing (dartEquiv code dart)
    exact (toMapCode_pairing_dart code rotation dart).symm

/-- The statement's rank-minimum component count is the cardinality of the
neutral two-generator component quotient. -/
theorem rawPermutationSystem_componentCount (code : RawCode)
    (rotation : Equiv.Perm (Dart code)) :
    (rawPermutationSystem code rotation).componentCount =
      componentCount code rotation := by
  calc
    (rawPermutationSystem code rotation).componentCount =
        ((toMapCode code rotation).componentPermutationSystem
          (toMapCode_wellFormed code rotation)).componentCount :=
      (rawSystemMapIsomorphism code rotation).componentCount_eq
    _ = (toMapCode code rotation).componentCount :=
      MapCode.componentPermutationSystem_componentCount _ _
    _ = componentCount code rotation := toMapCode_componentCount code rotation

end Undec.Core.Holant.Bridge
