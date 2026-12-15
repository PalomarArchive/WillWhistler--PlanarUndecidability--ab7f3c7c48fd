module

public import Undec.Core.Holant.Source.TwoDartVertexSuppressionComponentCount
public import Undec.Core.Holant.Source.TwoDartVertexSuppressionFaceCount

/-!
# Euler preservation for suppressing one displayed two-dart vertex

This file is the arithmetic join point for three independently audited
count statements:

* one rotation orbit is removed;
* either two face orbits and one component are removed (closed branch), or
  neither count changes (open branch);
* one edge is removed.

In both branches the neutral Euler potential increases by exactly one.
Consequently `eulerPotential + edgeCount` is preserved when the edge count
drops by one.

No shape, interface ordering, substitution output, surface, or planarity
statement appears here.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.PermutationSystem

open Permutation

variable {α : Type*}

/-- In the closed branch, two-dart suppression increases the neutral Euler
potential by exactly one. -/
theorem suppressTwoDartVertex_eulerPotential_of_closed
    [Fintype α] [DecidableEq α]
    (system : PermutationSystem α)
    (first second : α)
    (hcycle :
      IsDisplayedTwoCycle
        system.left first second)
    (hinvolutive :
      Function.Involutive system.right)
    (hfixedPointFree :
      ∀ point, system.right point ≠ point)
    (hclosed :
      system.right first = second) :
    (suppressTwoDartVertex
      system first second
      hcycle.distinct).eulerPotential =
        system.eulerPotential + 1 := by
  let suppressed :=
    suppressTwoDartVertex
      system first second hcycle.distinct
  have hrotation :=
    suppressTwoDartVertex_left_orbitCount_add_one
      system first second hcycle
  have hface :=
    suppressTwoDartVertex_faceOrbitCount_add_two_of_closed
      system first second hcycle
      hinvolutive hfixedPointFree hclosed
  have hcomponent :=
    suppressTwoDartVertex_componentCount_add_one_of_closed
      system first second hcycle
      hinvolutive hfixedPointFree hclosed
  have hrotationInt :
      (orbitCount suppressed.left : ℤ) + 1 =
        (orbitCount system.left : ℤ) := by
    exact_mod_cast hrotation
  have hfaceInt :
      (orbitCount
          (suppressed.left * suppressed.right) : ℤ) +
          2 =
        (orbitCount
          (system.left * system.right) : ℤ) := by
    exact_mod_cast hface
  have hcomponentInt :
      (suppressed.componentCount : ℤ) + 1 =
        (system.componentCount : ℤ) := by
    exact_mod_cast hcomponent
  unfold eulerPotential
  omega

/-- In the open branch, two-dart suppression also increases the neutral
Euler potential by exactly one. -/
theorem suppressTwoDartVertex_eulerPotential_of_open
    [Fintype α] [DecidableEq α]
    (system : PermutationSystem α)
    (first second : α)
    (hcycle :
      IsDisplayedTwoCycle
        system.left first second)
    (hinvolutive :
      Function.Involutive system.right)
    (hfixedPointFree :
      ∀ point, system.right point ≠ point)
    (hopen :
      system.right first ≠ second) :
    (suppressTwoDartVertex
      system first second
      hcycle.distinct).eulerPotential =
        system.eulerPotential + 1 := by
  let suppressed :=
    suppressTwoDartVertex
      system first second hcycle.distinct
  have hrotation :=
    suppressTwoDartVertex_left_orbitCount_add_one
      system first second hcycle
  have hface :=
    suppressTwoDartVertex_faceOrbitCount_of_open
      system first second hcycle
      hinvolutive hfixedPointFree hopen
  have hcomponent :=
    suppressTwoDartVertex_componentCount_of_open
      system first second hcycle
      hinvolutive hfixedPointFree hopen
  have hrotationInt :
      (orbitCount suppressed.left : ℤ) + 1 =
        (orbitCount system.left : ℤ) := by
    exact_mod_cast hrotation
  have hfaceInt :
      (orbitCount
          (suppressed.left * suppressed.right) : ℤ) =
        (orbitCount
          (system.left * system.right) : ℤ) := by
    exact_mod_cast hface
  have hcomponentInt :
      (suppressed.componentCount : ℤ) =
        (system.componentCount : ℤ) := by
    exact_mod_cast hcomponent
  unfold eulerPotential
  omega

/-- Uniform one-vertex theorem: suppression increases the neutral Euler
potential by one, independently of whether the displayed edge is closed
or open. -/
theorem suppressTwoDartVertex_eulerPotential
    [Fintype α] [DecidableEq α]
    (system : PermutationSystem α)
    (first second : α)
    (hcycle :
      IsDisplayedTwoCycle
        system.left first second)
    (hinvolutive :
      Function.Involutive system.right)
    (hfixedPointFree :
      ∀ point, system.right point ≠ point) :
    (suppressTwoDartVertex
      system first second
      hcycle.distinct).eulerPotential =
        system.eulerPotential + 1 := by
  by_cases hclosed :
      system.right first = second
  · exact
      suppressTwoDartVertex_eulerPotential_of_closed
        system first second hcycle
        hinvolutive hfixedPointFree hclosed
  · exact
      suppressTwoDartVertex_eulerPotential_of_open
        system first second hcycle
        hinvolutive hfixedPointFree hclosed

/-- If suppression removes one edge, the complete Euler measure
`eulerPotential + edgeCount` is preserved exactly. -/
theorem suppressTwoDartVertex_eulerPotential_add_edgeCount
    [Fintype α] [DecidableEq α]
    (system : PermutationSystem α)
    (first second : α)
    (hcycle :
      IsDisplayedTwoCycle
        system.left first second)
    (hinvolutive :
      Function.Involutive system.right)
    (hfixedPointFree :
      ∀ point, system.right point ≠ point)
    (oldEdgeCount newEdgeCount : ℕ)
    (hedge :
      newEdgeCount + 1 = oldEdgeCount) :
    (suppressTwoDartVertex
        system first second
        hcycle.distinct).eulerPotential +
          newEdgeCount =
      system.eulerPotential +
        oldEdgeCount := by
  have hpotential :=
    suppressTwoDartVertex_eulerPotential
      system first second hcycle
      hinvolutive hfixedPointFree
  have hedgeInt :
      (newEdgeCount : ℤ) + 1 =
        (oldEdgeCount : ℤ) := by
    exact_mod_cast hedge
  omega

end Undec.Core.Holant.Source.PermutationSystem
