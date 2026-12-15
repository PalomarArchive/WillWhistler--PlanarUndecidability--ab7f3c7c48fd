module

public import Undec.Core.Holant.Source.PermutationAdjacentPairSplit
public import Undec.Core.Holant.Source.CanonicalMapEulerBound

/-!
# Adjacent pair gluing in a boundary cycle

For a displayed adjacent triple `c → b → a`, gluing the flags `b,c` factors
through two operations. Swapping the rotation outputs `a,c` splits one old
rotation orbit and cannot increase the Euler measure. The selected `b,c`
then form a complete two-dart vertex, whose suppression preserves the
measure exactly. The pairing splice is unchanged, and the surviving
rotation equals direct pair gluing.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.ShapeCode

open Undec.Core.Holant.Diagram

/-- Gluing a displayed adjacent pair `c → b → a` cannot increase the
canonical map's component-Euler measure. -/
theorem gluePair_componentEulerMeasure_le_of_adjacentTriple
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (first second : Fin code.boundaryCount)
    (hdistinct : first ≠ second)
    (a : Fin code.flagCount)
    (hab : a ≠ code.boundaryFlag first)
    (hac : a ≠ code.boundaryFlag second)
    (hrb : canonicalRotation code hwellFormed
      (code.boundaryFlag first) = a)
    (hrc : canonicalRotation code hwellFormed
      (code.boundaryFlag second) = code.boundaryFlag first) :
    (canonicalMap
      (code.gluePair hwellFormed first second hdistinct)
      (code.gluePair_wellFormed
        hwellFormed first second hdistinct)).componentEulerMeasure ≤
      (canonicalMap code hwellFormed).componentEulerMeasure := by
  let b := code.boundaryFlag first
  let c := code.boundaryFlag second
  have hbc : b ≠ c :=
    code.selectedBoundaryFlags_ne hwellFormed first second hdistinct
  let original := canonicalMap code hwellFormed
  let gluedShape := code.gluePair hwellFormed first second hdistinct
  let glued := canonicalMap gluedShape
    (code.gluePair_wellFormed hwellFormed first second hdistinct)
  let oldSystem := canonicalComponentSystem code hwellFormed
  let splitSystem := oldSystem.swapLeft a c
  let survivorSystem :=
    splicedComponentSystem code hwellFormed first second hdistinct
  have horiginalWellFormed : original.WellFormed :=
    canonicalMap_wellFormed code hwellFormed
  have hgluedWellFormed : glued.WellFormed :=
    canonicalMap_wellFormed gluedShape
      (code.gluePair_wellFormed hwellFormed first second hdistinct)
  have hrotation : oldSystem.left = canonicalRotation code hwellFormed :=
    canonicalComponentSystem_left code hwellFormed
  have hsame : oldSystem.left.SameCycle a c := by
    rw [hrotation]
    exact Permutation.adjacentTriple_swapEndpoints_sameCycle
      (canonicalRotation code hwellFormed) a b c hrb hrc
  have hsplitLE : splitSystem.eulerPotential ≤ oldSystem.eulerPotential :=
    oldSystem.eulerPotential_swapLeft_le_of_left_sameCycle hsame
  have hcycle :
      Permutation.IsDisplayedTwoCycle splitSystem.left b c := by
    change Permutation.IsDisplayedTwoCycle
      (Equiv.swap a c * oldSystem.left) b c
    rw [hrotation]
    exact Permutation.swap_fourCycle_twoCycle
      (canonicalRotation code hwellFormed) a b c hab hbc hrb hrc
  have hsurvivor :
      survivorSystem =
        PermutationSystem.suppressTwoDartVertex
          splitSystem b c hbc := by
    apply PermutationSystem.ext
    · change Permutation.erasePair
          (canonicalRotation code hwellFormed) b c hbc =
        Permutation.erasePair
          (Equiv.swap a c * oldSystem.left) b c hbc
      rw [hrotation]
      exact (Permutation.erasePair_swap_of_adjacentTriple
        (canonicalRotation code hwellFormed) a b c
        hab hac hbc hrb hrc).symm
    · change Permutation.splicePairing
          (HalfEdge.pairingPermutation
            (code.structuralDiagram hwellFormed)) b c hbc =
        Permutation.splicePairing oldSystem.right b c hbc
      simp only [oldSystem, canonicalComponentSystem_right]
  have hinvolutive : Function.Involutive splitSystem.right := by
    intro flag
    change original.pairing (original.pairing flag) = flag
    exact horiginalWellFormed.2.1 flag
  have hfixedPointFree : ∀ flag, splitSystem.right flag ≠ flag := by
    intro flag
    exact horiginalWellFormed.2.2 flag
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
        splitSystem.eulerPotential + original.edgeCount := by
    rw [hsurvivor]
    exact PermutationSystem.suppressTwoDartVertex_eulerPotential_add_edgeCount
      splitSystem b c hcycle hinvolutive hfixedPointFree
      original.edgeCount glued.edgeCount hedge
  calc
    glued.componentEulerMeasure =
        (glued.componentPermutationSystem
          hgluedWellFormed).eulerPotential + glued.edgeCount :=
      glued.componentEulerMeasure_eq_eulerPotential_add_edgeCount
        hgluedWellFormed
    _ = survivorSystem.eulerPotential + glued.edgeCount := by
      rw [htransport]
    _ = splitSystem.eulerPotential + original.edgeCount := hsuppression
    _ ≤ oldSystem.eulerPotential + original.edgeCount := by
      simpa only [add_comm] using
        add_le_add_right hsplitLE (original.edgeCount : ℤ)
    _ = original.componentEulerMeasure := by
      rw [original.componentEulerMeasure_eq_eulerPotential_add_edgeCount
        horiginalWellFormed]
      rfl

/-- The displayed four-cycle is a useful concrete instance of the
adjacent-triple criterion. -/
theorem gluePair_componentEulerMeasure_le_of_fourCycle
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (first second : Fin code.boundaryCount)
    (hdistinct : first ≠ second)
    (a d : Fin code.flagCount)
    (hab : a ≠ code.boundaryFlag first)
    (hac : a ≠ code.boundaryFlag second)
    (_had : a ≠ d)
    (_hbd : code.boundaryFlag first ≠ d)
    (_hcd : code.boundaryFlag second ≠ d)
    (_hra : canonicalRotation code hwellFormed a = d)
    (hrb : canonicalRotation code hwellFormed
      (code.boundaryFlag first) = a)
    (hrc : canonicalRotation code hwellFormed
      (code.boundaryFlag second) = code.boundaryFlag first)
    (_hrd : canonicalRotation code hwellFormed d =
      code.boundaryFlag second) :
    (canonicalMap
      (code.gluePair hwellFormed first second hdistinct)
      (code.gluePair_wellFormed
        hwellFormed first second hdistinct)).componentEulerMeasure ≤
      (canonicalMap code hwellFormed).componentEulerMeasure :=
  gluePair_componentEulerMeasure_le_of_adjacentTriple
    code hwellFormed first second hdistinct a hab hac hrb hrc

/-- A displayed adjacent pair can be glued without destroying planarity. -/
theorem gluePair_isPlanar_of_adjacentTriple
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (first second : Fin code.boundaryCount)
    (hdistinct : first ≠ second)
    (a : Fin code.flagCount)
    (hab : a ≠ code.boundaryFlag first)
    (hac : a ≠ code.boundaryFlag second)
    (hrb : canonicalRotation code hwellFormed
      (code.boundaryFlag first) = a)
    (hrc : canonicalRotation code hwellFormed
      (code.boundaryFlag second) = code.boundaryFlag first)
    (hplanar : (canonicalMap code hwellFormed).HasTotalGenus 0) :
    (canonicalMap
      (code.gluePair hwellFormed first second hdistinct)
      (code.gluePair_wellFormed
        hwellFormed first second hdistinct)).HasTotalGenus 0 := by
  apply (MapCode.hasTotalGenus_iff_componentEulerMeasure _ 0).mpr
  constructor
  · exact canonicalMap_wellFormed _ _
  · have hle := gluePair_componentEulerMeasure_le_of_adjacentTriple
      code hwellFormed first second hdistinct a hab hac hrb hrc
    have hnonneg := canonicalMap_componentEulerMeasure_nonnegative
      (code.gluePair hwellFormed first second hdistinct)
      (code.gluePair_wellFormed
        hwellFormed first second hdistinct)
    have hzero := (MapCode.hasTotalGenus_iff_componentEulerMeasure _ 0).mp
      hplanar |>.2
    rw [hzero] at hle
    omega

/-- The four-cycle criterion specializes adjacent-triple planarity. -/
theorem gluePair_isPlanar_of_fourCycle
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (first second : Fin code.boundaryCount)
    (hdistinct : first ≠ second)
    (a d : Fin code.flagCount)
    (hab : a ≠ code.boundaryFlag first)
    (hac : a ≠ code.boundaryFlag second)
    (_had : a ≠ d)
    (_hbd : code.boundaryFlag first ≠ d)
    (_hcd : code.boundaryFlag second ≠ d)
    (_hra : canonicalRotation code hwellFormed a = d)
    (hrb : canonicalRotation code hwellFormed
      (code.boundaryFlag first) = a)
    (hrc : canonicalRotation code hwellFormed
      (code.boundaryFlag second) = code.boundaryFlag first)
    (_hrd : canonicalRotation code hwellFormed d =
      code.boundaryFlag second)
    (hplanar : (canonicalMap code hwellFormed).HasTotalGenus 0) :
    (canonicalMap
      (code.gluePair hwellFormed first second hdistinct)
      (code.gluePair_wellFormed
        hwellFormed first second hdistinct)).HasTotalGenus 0 :=
  gluePair_isPlanar_of_adjacentTriple
    code hwellFormed first second hdistinct a hab hac hrb hrc hplanar

/-- Three distinct consecutive boundary positions provide the displayed
adjacent triple needed for safe pair gluing, at any boundary size. -/
theorem gluePair_isPlanar_of_adjacentBoundary
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (first second third : Fin code.boundaryCount)
    (hdistinct : first ≠ second)
    (hthirdFirst : third ≠ first)
    (hthirdSecond : third ≠ second)
    (hfirst : (finRotate code.boundaryCount).symm first = third)
    (hsecond : (finRotate code.boundaryCount).symm second = first)
    (hplanar : (canonicalMap code hwellFormed).HasTotalGenus 0) :
    (canonicalMap
      (code.gluePair hwellFormed first second hdistinct)
      (code.gluePair_wellFormed
        hwellFormed first second hdistinct)).HasTotalGenus 0 := by
  have hrb : canonicalRotation code hwellFormed
      (code.boundaryFlag first) = code.boundaryFlag third := by
    rw [canonicalRotation_boundary, hfirst]
  have hrc : canonicalRotation code hwellFormed
      (code.boundaryFlag second) = code.boundaryFlag first := by
    rw [canonicalRotation_boundary, hsecond]
  exact gluePair_isPlanar_of_adjacentTriple
    code hwellFormed first second hdistinct
    (code.boundaryFlag third)
    (code.selectedBoundaryFlags_ne hwellFormed third first hthirdFirst)
    (code.selectedBoundaryFlags_ne hwellFormed third second hthirdSecond)
    hrb hrc hplanar

/-- In a four-port canonical boundary, gluing positions one and two
preserves componentwise planarity. -/
theorem gluePair_isPlanar_of_boundaryFour
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (hcount : code.boundaryCount = 4)
    (first second : Fin code.boundaryCount)
    (hfirst : first.val = 1)
    (hsecond : second.val = 2)
    (hdistinct : first ≠ second)
    (hplanar : (canonicalMap code hwellFormed).HasTotalGenus 0) :
    (canonicalMap
      (code.gluePair hwellFormed first second hdistinct)
      (code.gluePair_wellFormed
        hwellFormed first second hdistinct)).HasTotalGenus 0 := by
  rcases code with
    ⟨flagCount, vertexCount, boundaryCount, attach, pairing,
      arity, portFlag, boundaryFlag, circles⟩
  dsimp only at hcount
  cases hcount
  let code : ShapeCode :=
    ⟨flagCount, vertexCount, 4, attach, pairing,
      arity, portFlag, boundaryFlag, circles⟩
  have hfirst' : first = (1 : Fin 4) := Fin.ext hfirst
  have hsecond' : second = (2 : Fin 4) := Fin.ext hsecond
  subst first
  subst second
  have hne (i j : Fin 4) (hij : i ≠ j) :
      code.boundaryFlag i ≠ code.boundaryFlag j :=
    code.selectedBoundaryFlags_ne hwellFormed i j hij
  have hrot (i j : Fin 4)
      (hij : (finRotate 4).symm i = j) :
      canonicalRotation code hwellFormed
        (code.boundaryFlag i) = code.boundaryFlag j := by
    have h := canonicalRotation_boundary code hwellFormed i
    change canonicalRotation code hwellFormed
      (code.boundaryFlag i) =
        code.boundaryFlag ((finRotate 4).symm i) at h
    rw [hij] at h
    exact h
  exact gluePair_isPlanar_of_fourCycle
    code hwellFormed 1 2 hdistinct
    (code.boundaryFlag 0) (code.boundaryFlag 3)
    (hne 0 1 (by decide))
    (hne 0 2 (by decide))
    (hne 0 3 (by decide))
    (hne 1 3 (by decide))
    (hne 2 3 (by decide))
    (hrot 0 3 (by decide))
    (hrot 1 0 (by decide))
    (hrot 2 1 (by decide))
    (hrot 3 2 (by decide))
    hplanar

end Undec.Core.Holant.Source.ShapeCode
