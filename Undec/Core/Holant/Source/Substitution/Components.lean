module

public import Undec.Core.Holant.Source.CanonicalComponentSystem
public import Undec.Core.Holant.Source.Substitution.FaceSplice
public import Undec.Core.Holant.Source.Substitution.GeneratedComponentExtension

/-!
# Component-count comparison for boundary-pair gluing

Boundary-pair gluing changes both component generators:

1. the two selected boundary flags are transposed in the edge pairing;
2. both flags are deleted from that pairing;
3. both flags are deleted from the canonical rotation.

This module presents those operations as a five-entry tagged swap trace on
the old flag carrier.  Each entry is classified at its actual intermediate
two-permutation system as a component merge, no change, or a component
split.  The deleted flags are then recognised as the two singleton
components of the full-carrier fixed extension.

The resulting exact equation is

```text
componentCount (canonicalMap glued) + 2
  = componentCount (canonicalMap input)
      + componentSpliceDelta
```

over the integers.  No connectedness or nonemptiness hypothesis is hidden:
closed-edge deletion, component erasure, component splitting, and
component merging are all represented by the trace.

This module proves no face, Euler-characteristic, genus, or planarity
conclusion.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

open Undec.Core.Holant.Diagram

namespace ShapeCode

/-- The two component generators exposed on surviving old flags after
boundary-pair gluing. -/
noncomputable def splicedComponentSystem
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (first second : Fin code.boundaryCount)
    (hdistinct : first ≠ second) :
    PermutationSystem
      (Permutation.PairSurvivor
        (code.boundaryFlag first)
        (code.boundaryFlag second)) where
  left :=
    Permutation.erasePair
      (canonicalRotation code hwellFormed)
      (code.boundaryFlag first)
      (code.boundaryFlag second)
      (code.selectedBoundaryFlags_ne
        hwellFormed first second hdistinct)
  right :=
    Permutation.splicePairing
      (HalfEdge.pairingPermutation
        (code.structuralDiagram hwellFormed))
      (code.boundaryFlag first)
      (code.boundaryFlag second)
      (code.selectedBoundaryFlags_ne
        hwellFormed first second hdistinct)

/-- The component system of the glued canonical map. -/
noncomputable def gluedComponentSystem
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (first second : Fin code.boundaryCount)
    (hdistinct : first ≠ second) :
    PermutationSystem
      (Fin
        (code.gluePair hwellFormed
          first second hdistinct).flagCount) :=
  MapCode.componentPermutationSystem
    (canonicalMap
      (code.gluePair hwellFormed
        first second hdistinct)
      (code.gluePair_wellFormed
        hwellFormed first second hdistinct))
      (canonicalMap_wellFormed
        (code.gluePair hwellFormed
          first second hdistinct)
        (code.gluePair_wellFormed
          hwellFormed first second hdistinct))

/-- Canonical survivor compression simultaneously intertwines the exposed
rotation and pairing with the two generators of the glued canonical map. -/
noncomputable def splicedComponentSystemIsomorphism
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (first second : Fin code.boundaryCount)
    (hdistinct : first ≠ second) :
    PermutationSystem.Isomorphism
      (splicedComponentSystem
        code hwellFormed first second hdistinct)
      (gluedComponentSystem
        code hwellFormed first second hdistinct) where
  pointEquiv :=
    code.survivingFlagEquiv
      hwellFormed first second hdistinct
  left_commutes := by
    intro survivor
    change
      code.survivingFlagEquiv
          hwellFormed first second hdistinct
          (Permutation.erasePair
            (canonicalRotation code hwellFormed)
            (code.boundaryFlag first)
            (code.boundaryFlag second)
            (code.selectedBoundaryFlags_ne
              hwellFormed first second hdistinct)
            survivor) =
        canonicalRotation
          (code.gluePair hwellFormed
            first second hdistinct)
          (code.gluePair_wellFormed
            hwellFormed first second hdistinct)
          (code.survivingFlagEquiv
            hwellFormed first second hdistinct
            survivor)
    exact
      (gluePair_rotation_intertwines_erasePair
        code hwellFormed first second
          hdistinct survivor).symm
  right_commutes := by
    intro survivor
    change
      code.survivingFlagEquiv
          hwellFormed first second hdistinct
          (Permutation.splicePairing
            (HalfEdge.pairingPermutation
              (code.structuralDiagram hwellFormed))
            (code.boundaryFlag first)
            (code.boundaryFlag second)
            (code.selectedBoundaryFlags_ne
              hwellFormed first second hdistinct)
            survivor) =
        (code.gluePair hwellFormed
          first second hdistinct).pairing
          (code.survivingFlagEquiv
            hwellFormed first second hdistinct
            survivor)
    exact
      (gluePair_pairing_intertwines_splice
        code hwellFormed first second
          hdistinct survivor).symm

/-- The exposed survivor system has exactly the glued map's executable
component count. -/
theorem splicedComponentSystem_componentCount
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (first second : Fin code.boundaryCount)
    (hdistinct : first ≠ second) :
    (splicedComponentSystem
      code hwellFormed first second
        hdistinct).componentCount =
      ((canonicalMap
        (code.gluePair hwellFormed
          first second hdistinct)
        (code.gluePair_wellFormed
          hwellFormed first second hdistinct)).componentCount) := by
  calc
    (splicedComponentSystem
        code hwellFormed first second
          hdistinct).componentCount =
        (gluedComponentSystem
          code hwellFormed first second
            hdistinct).componentCount :=
      (splicedComponentSystemIsomorphism
        code hwellFormed first second
          hdistinct).componentCount_eq
    _ =
        ((canonicalMap
          (code.gluePair hwellFormed
            first second hdistinct)
          (code.gluePair_wellFormed
            hwellFormed first second hdistinct)).componentCount) := by
      exact
        MapCode.componentPermutationSystem_componentCount
          (canonicalMap
            (code.gluePair hwellFormed
              first second hdistinct)
            (code.gluePair_wellFormed
              hwellFormed first second hdistinct))
          (canonicalMap_wellFormed
            (code.gluePair hwellFormed
              first second hdistinct)
            (code.gluePair_wellFormed
              hwellFormed first second hdistinct))

/-- Five tagged swaps in the order in which component surgery acts:

1. transpose the two selected flags in the pairing;
2. isolate the first flag from the transposed pairing;
3. isolate the second flag from that pairing;
4. isolate the first flag from canonical rotation;
5. isolate the second flag from that rotation.

Each entry is evaluated against the system produced by its predecessors. -/
noncomputable def componentSpliceSwapSchedule
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (first second : Fin code.boundaryCount) :
    List
      (PermutationSystem.SwapInstruction
        (Fin code.flagCount)) :=
  let rotation :=
    canonicalRotation code hwellFormed
  let pairing :=
    HalfEdge.pairingPermutation
      (code.structuralDiagram hwellFormed)
  let firstFlag :=
    code.boundaryFlag first
  let secondFlag :=
    code.boundaryFlag second
  let twistedPairing :=
    Equiv.swap firstFlag secondFlag * pairing
  [
    { side := .right
      first := firstFlag
      second := secondFlag },
    { side := .right
      first := firstFlag
      second := twistedPairing firstFlag },
    { side := .right
      first := secondFlag
      second :=
        Permutation.isolatePoint
          twistedPairing firstFlag secondFlag },
    { side := .left
      first := firstFlag
      second := rotation firstFlag },
    { side := .left
      first := secondFlag
      second :=
        Permutation.isolatePoint
          rotation firstFlag secondFlag }
  ]

/-- Applying the five component instructions gives the full-old-carrier
fixed extension of the exposed survivor system. -/
theorem applySwapTrace_componentSpliceSwapSchedule
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (first second : Fin code.boundaryCount)
    (hdistinct : first ≠ second) :
    PermutationSystem.applySwapTrace
        (componentSpliceSwapSchedule
          code hwellFormed first second)
        (canonicalComponentSystem
          code hwellFormed) =
      PermutationSystem.extendPairFixed
        (code.boundaryFlag first)
        (code.boundaryFlag second)
        (splicedComponentSystem
          code hwellFormed first second hdistinct) := by
  apply PermutationSystem.ext
  · simp only [componentSpliceSwapSchedule,
      PermutationSystem.applySwapTrace,
      PermutationSystem.applySwapInstruction,
      PermutationSystem.swapLeft,
      PermutationSystem.swapRight,
      canonicalComponentSystem_left,
      splicedComponentSystem,
      PermutationSystem.extendPairFixed_left]
    rw [Permutation.extendPairFixed_erasePair]
    rfl
  · simp only [componentSpliceSwapSchedule,
      PermutationSystem.applySwapTrace,
      PermutationSystem.applySwapInstruction,
      PermutationSystem.swapLeft,
      PermutationSystem.swapRight,
      canonicalComponentSystem_right,
      splicedComponentSystem,
      PermutationSystem.extendPairFixed_right,
      Permutation.splicePairing]
    rw [Permutation.extendPairFixed_erasePair]
    rfl

/-- Signed component change contributed by the five actual intermediate
systems. -/
noncomputable def componentSpliceDelta
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (first second : Fin code.boundaryCount) :
    ℤ :=
  PermutationSystem.swapTraceDelta
    (componentSpliceSwapSchedule
      code hwellFormed first second)
    (canonicalComponentSystem
      code hwellFormed)

/-- Exact proof-side count comparison on the old flag carrier. -/
theorem extendedSplicedComponentSystem_componentCount
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (first second : Fin code.boundaryCount)
    (hdistinct : first ≠ second) :
    ((PermutationSystem.extendPairFixed
      (code.boundaryFlag first)
      (code.boundaryFlag second)
      (splicedComponentSystem
        code hwellFormed first second
          hdistinct)).componentCount : ℤ) =
      ((canonicalComponentSystem
        code hwellFormed).componentCount : ℤ) +
        componentSpliceDelta
          code hwellFormed first second := by
  rw [←
    applySwapTrace_componentSpliceSwapSchedule
      code hwellFormed first second hdistinct]
  exact
    PermutationSystem.componentCount_applySwapTrace
      (componentSpliceSwapSchedule
        code hwellFormed first second)
      (canonicalComponentSystem
        code hwellFormed)

/-- Exact executable component-count equation for boundary-pair gluing.

The added `2` is the pair of fixed singleton components used only by the
full-old-carrier comparison.  The signed correction is a sum of five
explicit merge/unchanged/split decisions. -/
theorem gluePair_componentCount_add_two
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (first second : Fin code.boundaryCount)
    (hdistinct : first ≠ second) :
    ((canonicalMap
      (code.gluePair hwellFormed
        first second hdistinct)
      (code.gluePair_wellFormed
        hwellFormed first second hdistinct)).componentCount : ℤ) + 2 =
      ((canonicalMap
        code hwellFormed).componentCount : ℤ) +
        componentSpliceDelta
          code hwellFormed first second := by
  have hextension :=
    PermutationSystem.componentCount_extendPairFixed
      (code.boundaryFlag first)
      (code.boundaryFlag second)
      (code.selectedBoundaryFlags_ne
        hwellFormed first second hdistinct)
      (splicedComponentSystem
        code hwellFormed first second hdistinct)
  have hspliced :=
    splicedComponentSystem_componentCount
      code hwellFormed first second hdistinct
  have hinput :=
    canonicalComponentSystem_componentCount
      code hwellFormed
  have hfull :=
    extendedSplicedComponentSystem_componentCount
      code hwellFormed first second hdistinct
  have hextensionInt :
      ((PermutationSystem.extendPairFixed
        (code.boundaryFlag first)
        (code.boundaryFlag second)
        (splicedComponentSystem
          code hwellFormed first second
            hdistinct)).componentCount : ℤ) =
        ((splicedComponentSystem
          code hwellFormed first second
            hdistinct).componentCount : ℤ) + 2 := by
    exact_mod_cast hextension
  have hsplicedInt :
      ((splicedComponentSystem
        code hwellFormed first second
          hdistinct).componentCount : ℤ) =
        ((canonicalMap
          (code.gluePair hwellFormed
            first second hdistinct)
          (code.gluePair_wellFormed
            hwellFormed first second hdistinct)).componentCount : ℤ) := by
    exact_mod_cast hspliced
  have hinputInt :
      ((canonicalComponentSystem
        code hwellFormed).componentCount : ℤ) =
        ((canonicalMap
          code hwellFormed).componentCount : ℤ) := by
    exact_mod_cast hinput
  omega

end ShapeCode

end Undec.Core.Holant.Source
