module

public import Undec.Core.Holant.Source.PairGlueEulerCounts
public import Undec.Core.Holant.Source.TwoDartVertexSuppressionEuler
public import Undec.Core.Holant.Source.GeneratedComponentEulerIsomorphism
public import Undec.Core.Holant.Source.MapEulerSurgery

/-!
# Pair gluing at a two-dart boundary vertex

When the selected boundary flags form a complete two-cycle of the canonical
boundary rotation, gluing them is exactly the neutral suppression of a
two-dart vertex. The existing suppression theorem then preserves the full
component-Euler measure, including its closed-edge and open-edge branches.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.ShapeCode

open Undec.Core.Holant.Diagram

/-- The survivor component system of a pair glue is the neutral two-dart
suppression of the original canonical component system. -/
theorem splicedComponentSystem_eq_suppressTwoDartVertex
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (first second : Fin code.boundaryCount)
    (hdistinct : first ≠ second) :
    splicedComponentSystem code hwellFormed first second hdistinct =
      PermutationSystem.suppressTwoDartVertex
        (canonicalComponentSystem code hwellFormed)
        (code.boundaryFlag first) (code.boundaryFlag second)
        (code.selectedBoundaryFlags_ne
          hwellFormed first second hdistinct) := by
  apply PermutationSystem.ext
  · simp [splicedComponentSystem,
      PermutationSystem.suppressTwoDartVertex,
      canonicalComponentSystem_left]
  · simp [splicedComponentSystem,
      PermutationSystem.suppressTwoDartVertex,
      canonicalComponentSystem_right]

/-- Suppressing a complete two-dart boundary rotation preserves the
component-Euler measure of the canonical map exactly. -/
theorem gluePair_componentEulerMeasure_eq_of_twoCycle
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (first second : Fin code.boundaryCount)
    (hdistinct : first ≠ second)
    (hcycle :
      Permutation.IsDisplayedTwoCycle
        (canonicalRotation code hwellFormed)
        (code.boundaryFlag first) (code.boundaryFlag second)) :
    (canonicalMap
      (code.gluePair hwellFormed first second hdistinct)
      (code.gluePair_wellFormed
        hwellFormed first second hdistinct)).componentEulerMeasure =
      (canonicalMap code hwellFormed).componentEulerMeasure := by
  let original := canonicalMap code hwellFormed
  let gluedShape := code.gluePair hwellFormed first second hdistinct
  let glued := canonicalMap gluedShape
    (code.gluePair_wellFormed hwellFormed first second hdistinct)
  let oldSystem := canonicalComponentSystem code hwellFormed
  let survivorSystem :=
    splicedComponentSystem code hwellFormed first second hdistinct
  have horiginalWellFormed : original.WellFormed :=
    canonicalMap_wellFormed code hwellFormed
  have hgluedWellFormed : glued.WellFormed :=
    canonicalMap_wellFormed gluedShape
      (code.gluePair_wellFormed hwellFormed first second hdistinct)
  have hcycleSystem :
      Permutation.IsDisplayedTwoCycle oldSystem.left
        (code.boundaryFlag first) (code.boundaryFlag second) := by
    simpa only [oldSystem, canonicalComponentSystem_left] using hcycle
  have hinvolutive : Function.Involutive oldSystem.right := by
    intro flag
    change original.pairing (original.pairing flag) = flag
    exact horiginalWellFormed.2.1 flag
  have hfixedPointFree :
      ∀ flag, oldSystem.right flag ≠ flag := by
    intro flag
    exact horiginalWellFormed.2.2 flag
  have hsurvivor :
      survivorSystem =
        PermutationSystem.suppressTwoDartVertex oldSystem
          (code.boundaryFlag first) (code.boundaryFlag second)
          (code.selectedBoundaryFlags_ne
            hwellFormed first second hdistinct) :=
    splicedComponentSystem_eq_suppressTwoDartVertex
      code hwellFormed first second hdistinct
  have htransport :
      survivorSystem.eulerPotential =
        (glued.componentPermutationSystem
          hgluedWellFormed).eulerPotential :=
    (splicedComponentSystemIsomorphism
      code hwellFormed first second hdistinct).eulerPotential_eq
  have hedge : glued.edgeCount + 1 = original.edgeCount :=
    gluePair_edgeCount_add_one
      code hwellFormed first second hdistinct
  have hsuppression :
      survivorSystem.eulerPotential + glued.edgeCount =
        oldSystem.eulerPotential + original.edgeCount := by
    rw [hsurvivor]
    exact PermutationSystem.suppressTwoDartVertex_eulerPotential_add_edgeCount
      oldSystem (code.boundaryFlag first) (code.boundaryFlag second)
      hcycleSystem hinvolutive hfixedPointFree
      original.edgeCount glued.edgeCount hedge
  calc
    glued.componentEulerMeasure =
        (glued.componentPermutationSystem
          hgluedWellFormed).eulerPotential +
          glued.edgeCount :=
      glued.componentEulerMeasure_eq_eulerPotential_add_edgeCount
        hgluedWellFormed
    _ = survivorSystem.eulerPotential + glued.edgeCount := by
      rw [htransport]
    _ = oldSystem.eulerPotential + original.edgeCount :=
      hsuppression
    _ = original.componentEulerMeasure := by
      rw [original.componentEulerMeasure_eq_eulerPotential_add_edgeCount
        horiginalWellFormed]
      rfl

/-- Pair gluing at a complete two-dart boundary cycle preserves
componentwise planarity. -/
theorem gluePair_isPlanar_of_twoCycle
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (first second : Fin code.boundaryCount)
    (hdistinct : first ≠ second)
    (hcycle :
      Permutation.IsDisplayedTwoCycle
        (canonicalRotation code hwellFormed)
        (code.boundaryFlag first) (code.boundaryFlag second))
    (hplanar : (canonicalMap code hwellFormed).HasTotalGenus 0) :
    (canonicalMap
      (code.gluePair hwellFormed first second hdistinct)
      (code.gluePair_wellFormed
        hwellFormed first second hdistinct)).HasTotalGenus 0 := by
  apply (MapCode.hasTotalGenus_iff_componentEulerMeasure _ 0).mpr
  constructor
  · exact canonicalMap_wellFormed _ _
  · rw [gluePair_componentEulerMeasure_eq_of_twoCycle
      code hwellFormed first second hdistinct hcycle]
    exact (MapCode.hasTotalGenus_iff_componentEulerMeasure _ 0).mp hplanar |>.2

/-- Every valid shape with exactly two boundary positions has a complete
two-cycle at its canonical boundary vertex. -/
theorem boundaryTwo_isDisplayedTwoCycle
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (hcount : code.boundaryCount = 2) :
    Permutation.IsDisplayedTwoCycle
      (canonicalRotation code hwellFormed)
      (code.boundaryFlag (Fin.cast hcount.symm 0))
      (code.boundaryFlag (Fin.cast hcount.symm 1)) := by
  rcases code with
    ⟨flagCount, vertexCount, boundaryCount, attach, pairing,
      arity, portFlag, boundaryFlag, circles⟩
  dsimp only at hcount
  cases hcount
  let code : ShapeCode :=
    ⟨flagCount, vertexCount, 2, attach, pairing,
      arity, portFlag, boundaryFlag, circles⟩
  refine ⟨?_, ?_, ?_⟩
  · change code.boundaryFlag (0 : Fin 2) ≠
      code.boundaryFlag (1 : Fin 2)
    exact code.selectedBoundaryFlags_ne
      hwellFormed 0 1 (show (0 : Fin 2) ≠ 1 by decide)
  · have h := canonicalRotation_boundary code hwellFormed (0 : Fin 2)
    have hrotate :
        (finRotate code.boundaryCount).symm
          (0 : Fin code.boundaryCount) = 1 := by
      change (finRotate 2).symm (0 : Fin 2) = 1
      decide
    rw [hrotate] at h
    change canonicalRotation code hwellFormed
      (code.boundaryFlag 0) = code.boundaryFlag 1
    exact h
  · have h := canonicalRotation_boundary code hwellFormed (1 : Fin 2)
    have hrotate :
        (finRotate code.boundaryCount).symm
          (1 : Fin code.boundaryCount) = 0 := by
      change (finRotate 2).symm (1 : Fin 2) = 0
      decide
    rw [hrotate] at h
    change canonicalRotation code hwellFormed
      (code.boundaryFlag 1) = code.boundaryFlag 0
    exact h

end Undec.Core.Holant.Source.ShapeCode
