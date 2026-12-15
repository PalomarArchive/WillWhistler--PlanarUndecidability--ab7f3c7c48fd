module

public import Undec.Core.Holant.Problem.PlanarThreeColouringHuntWeakCrossoverFibre

/-!
# Physical colour fibre of the 64-dart Hunt crossover

The preceding SAT certificate counts colourings of the printed 17-vertex
edge table. Here we identify that fibre with `ProperThreeColouring` of the
literal planar `MapCode`. Four representative darts are chosen at the
actual exterior ports, so the boundary colours transfer without a change
of coordinates.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open Undec.Core.Holant.Source.Permutation
open scoped Classical

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

/-- One actual dart at each of the seventeen printed vertices. The first
four choices are the exterior ports `x,y,x',y'`. -/
def huntWeakCrossoverVertexDart : Fin 17 → Fin 64 := ![
  0,10,18,22,1,3,5,9,35,25,41,13,55,15,17,19,11]

theorem huntWeakCrossoverVertexDart_label (vertex : Fin 17) :
    huntWeakCrossoverDartVertex
      (huntWeakCrossoverVertexDart vertex) = vertex := by
  fin_cases vertex <;> rfl

def huntWeakVertexToDartColour
    (colour : Fin 17 → Fin 3) : Fin 64 → Fin 3 :=
  fun dart => colour (huntWeakCrossoverDartVertex dart)

def huntWeakDartToVertexColour
    (colour : Fin 64 → Fin 3) : Fin 17 → Fin 3 :=
  fun vertex => colour (huntWeakCrossoverVertexDart vertex)

theorem huntWeakVertexToDartColour_proper_iff
    (colour : Fin 17 → Fin 3) :
    ProperThreeColouring huntWeakCrossoverCode
      (huntWeakVertexToDartColour colour) ↔
      huntWeakVertexProper colour := by
  constructor
  · intro hproper edge
    have he := hproper.2 (⟨2 * edge.val, by omega⟩ : Fin 64)
    fin_cases edge <;> exact he.symm
  · intro hproper
    constructor
    · intro dart
      exact congrArg colour
        (huntWeakCrossoverDartVertex_rotation dart)
    · intro dart
      have he := hproper (⟨dart.val / 2, by
        have hlt := dart.isLt
        change dart.val < 64 at hlt
        omega⟩ : Fin 32)
      fin_cases dart <;> first | exact he.symm | exact he

theorem huntWeakDartVertex_roundTrip
    (colour : Fin 64 → Fin 3)
    (hinvariant : ∀ dart,
      colour (huntWeakCrossoverCode.rotation dart) = colour dart) :
    huntWeakVertexToDartColour
      (huntWeakDartToVertexColour colour) = colour := by
  funext dart
  have hsame :
      (huntWeakCrossoverCode.rotationPermutation
        huntWeakCrossoverCode_isPlane.1).SameCycle
        (huntWeakCrossoverVertexDart
          (huntWeakCrossoverDartVertex dart)) dart := by
    apply (huntWeakCrossover_sameVertex_iff _ _).2
    exact huntWeakCrossoverVertexDart_label _
  exact colouring_eq_of_sameCycle
    (huntWeakCrossoverCode.rotationPermutation
      huntWeakCrossoverCode_isPlane.1) colour hinvariant hsame

theorem huntWeakVertexDart_roundTrip
    (colour : Fin 17 → Fin 3) :
    huntWeakDartToVertexColour
      (huntWeakVertexToDartColour colour) = colour := by
  funext vertex
  exact congrArg colour (huntWeakCrossoverVertexDart_label vertex)

/-- Official proper dart colourings with four fixed exterior signals. -/
def HuntWeakPhysicalBoundaryFibre (x y xp yp : Fin 3) :=
  {colour : Fin 64 → Fin 3 //
    ProperThreeColouring huntWeakCrossoverCode colour ∧
      colour 0 = x ∧ colour 10 = y ∧
      colour 18 = xp ∧ colour 22 = yp}

/-- Proper vertex colourings of the audited printed edge table. -/
def HuntWeakVertexBoundaryFibre (x y xp yp : Fin 3) :=
  {colour : Fin 17 → Fin 3 //
    huntWeakVertexProper colour ∧
      colour 0 = x ∧ colour 1 = y ∧
      colour 2 = xp ∧ colour 3 = yp}

noncomputable instance (x y xp yp : Fin 3) :
    Fintype (HuntWeakPhysicalBoundaryFibre x y xp yp) := by
  classical exact Subtype.fintype _

noncomputable instance (x y xp yp : Fin 3) :
    Fintype (HuntWeakVertexBoundaryFibre x y xp yp) := by
  classical exact Subtype.fintype _

/-- The audited rotation orbits give a boundary-preserving bijection. -/
def huntWeakPhysicalBoundaryFibreEquiv (x y xp yp : Fin 3) :
    HuntWeakPhysicalBoundaryFibre x y xp yp ≃
      HuntWeakVertexBoundaryFibre x y xp yp where
  toFun c := by
    obtain ⟨colour, hproper, hx, hy, hxp, hyp⟩ := c
    refine ⟨huntWeakDartToVertexColour colour, ?_⟩
    have hround := huntWeakDartVertex_roundTrip colour hproper.1
    have hvertex : huntWeakVertexProper
        (huntWeakDartToVertexColour colour) := by
      apply (huntWeakVertexToDartColour_proper_iff _).mp
      rwa [hround]
    exact ⟨hvertex, hx, hy, hxp, hyp⟩
  invFun c := by
    obtain ⟨colour, hproper, hx, hy, hxp, hyp⟩ := c
    exact ⟨huntWeakVertexToDartColour colour,
      (huntWeakVertexToDartColour_proper_iff colour).mpr hproper,
      hx, hy, hxp, hyp⟩
  left_inv := by
    rintro ⟨colour, hproper, hx, hy, hxp, hyp⟩
    apply Subtype.ext
    exact huntWeakDartVertex_roundTrip colour hproper.1
  right_inv := by
    rintro ⟨colour, hproper, hx, hy, hxp, hyp⟩
    apply Subtype.ext
    exact huntWeakVertexDart_roundTrip colour

/-- The literal 64-dart plane map has exactly two proper extensions of
each consistent four-terminal assignment, and none otherwise. -/
theorem huntWeakPhysicalBoundaryFibre_card (x y xp yp : Fin 3) :
    Fintype.card (HuntWeakPhysicalBoundaryFibre x y xp yp) =
      if xp = x ∧ yp = y then 2 else 0 := by
  classical
  rw [Fintype.card_congr
    (huntWeakPhysicalBoundaryFibreEquiv x y xp yp)]
  change Fintype.card {colour : Fin 17 → Fin 3 //
    huntWeakVertexProper colour ∧
      colour 0 = x ∧ colour 1 = y ∧
      colour 2 = xp ∧ colour 3 = yp} = _
  rw [Fintype.card_subtype]
  exact huntWeakVertexBoundaryFibre_card x y xp yp

end Undec.Core.Holant.Problem
