module

public import Undec.Core.Holant.Source.DisplayedTwoCycleSuppressionCarrier
public import Undec.Core.Holant.Source.PermutationPairDeletionNaturality
public import Undec.Core.Holant.Source.Substitution.RotationSplice
public import Undec.Core.Holant.Diagram.CodeGlueFold

/-!
# Carrier correspondence with a canonical interface fold

This module compares two recursions which both remove the last member of
two equally sized interface blocks:

* `DisplayedTwoCycleFamily.suppressAll`, whose carrier is a nested subtype;
* `ShapeCode.InterfaceCode.close`, whose carrier is canonically compressed
  to a new `Fin` range after every pair glue.

An `InterfaceCarrierCorrespondence` records only an initial point
equivalence and the images of the two displayed blocks.  One step restricts
that equivalence to the two survivor subtypes and then applies the
code-level canonical flag compression.  Iteration yields an equivalence
between the final suppression carrier and the final folded-code carrier.

This is carrier bookkeeping only.  It proves no commutation with rotation
or pairing and no component, Euler, genus, source, or planarity theorem.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

open Undec.Core.Holant.Diagram

namespace PermutationSystem.DisplayedTwoCycleFamily

universe u

variable {α : Type u}
variable {system : PermutationSystem α}
variable {outerBoundaryCount pairCount : ℕ}
variable
  {family :
    DisplayedTwoCycleFamily
      system pairCount}
variable
  {input :
    ShapeCode.InterfaceCode
      outerBoundaryCount pairCount}

/-- The boundary position occupied by one member of the left interface
block. -/
def leftInterfacePosition
    (input :
      ShapeCode.InterfaceCode
        outerBoundaryCount pairCount)
    (index : Fin pairCount) :
    Fin input.code.boundaryCount :=
  Fin.cast input.boundaryCount_eq.symm
    (ShapeCode.leftInterfaceIndex
      (outerBoundaryCount :=
        outerBoundaryCount)
      index)

/-- The boundary position occupied by one member of the right interface
block. -/
def rightInterfacePosition
    (input :
      ShapeCode.InterfaceCode
        outerBoundaryCount pairCount)
    (index : Fin pairCount) :
    Fin input.code.boundaryCount :=
  Fin.cast input.boundaryCount_eq.symm
    (ShapeCode.rightInterfaceIndex
      (outerBoundaryCount :=
        outerBoundaryCount)
      index)

/-- Initial carrier data sufficient to align displayed-pair suppression
with canonical dependent interface closure. -/
structure InterfaceCarrierCorrespondence
    (family :
      DisplayedTwoCycleFamily
        system pairCount)
    (input :
      ShapeCode.InterfaceCode
        outerBoundaryCount pairCount) where
  pointEquiv :
    α ≃ Fin input.code.flagCount
  first_eq :
    ∀ index,
      pointEquiv (family.first index) =
        input.code.boundaryFlag
          (leftInterfacePosition input
            index)
  second_eq :
    ∀ index,
      pointEquiv (family.second index) =
        input.code.boundaryFlag
          (rightInterfacePosition input
            index)

namespace InterfaceCarrierCorrespondence

/-- At positive arity, the generic left-interface position of the final
index is the named position selected by `InterfaceCode.step`. -/
theorem leftInterfacePosition_last
    {n : ℕ}
    (input :
      ShapeCode.InterfaceCode
        outerBoundaryCount (n + 1)) :
    leftInterfacePosition input
        (Fin.last n) =
      input.leftLastIndex :=
  rfl

/-- At positive arity, the generic right-interface position of the final
index is the named position selected by `InterfaceCode.step`. -/
theorem rightInterfacePosition_last
    {n : ℕ}
    (input :
      ShapeCode.InterfaceCode
        outerBoundaryCount (n + 1)) :
    rightInterfacePosition input
        (Fin.last n) =
      input.rightLastIndex :=
  rfl

/-- The initial point equivalence restricted to the two survivor
subtypes selected by the last displayed pair and the last code-level
interface pair. -/
noncomputable def lastSurvivorEquiv
    {n : ℕ}
    {family :
      DisplayedTwoCycleFamily
        system (n + 1)}
    {input :
      ShapeCode.InterfaceCode
        outerBoundaryCount (n + 1)}
    (correspondence :
      InterfaceCarrierCorrespondence
        family input) :
    Permutation.PairSurvivor
        (family.first (Fin.last n))
        (family.second (Fin.last n)) ≃
      Permutation.PairSurvivor
        (input.code.boundaryFlag
          input.leftLastIndex)
        (input.code.boundaryFlag
          input.rightLastIndex) :=
  let first := family.first (Fin.last n)
  let second := family.second (Fin.last n)
  let firstFlag :=
    input.code.boundaryFlag
      input.leftLastIndex
  let secondFlag :=
    input.code.boundaryFlag
      input.rightLastIndex
  let hfirst :
      correspondence.pointEquiv first =
        firstFlag := by
    simpa only [
      first,
      firstFlag,
      leftInterfacePosition_last
    ] using
      correspondence.first_eq
        (Fin.last n)
  let hsecond :
      correspondence.pointEquiv second =
        secondFlag := by
    simpa only [
      second,
      secondFlag,
      rightInterfacePosition_last
    ] using
      correspondence.second_eq
        (Fin.last n)
  Permutation.pairSurvivorEquivOfImages
    correspondence.pointEquiv
    first second
    firstFlag secondFlag
    hfirst hsecond

/-- The initial point equivalence restricts to the survivor carrier of the
last displayed pair and then applies the code's canonical flag
compression. -/
noncomputable def stepPointEquiv
    {n : ℕ}
    {family :
      DisplayedTwoCycleFamily
        system (n + 1)}
    {input :
      ShapeCode.InterfaceCode
        outerBoundaryCount (n + 1)}
    (correspondence :
      InterfaceCarrierCorrespondence
        family input) :
    Permutation.PairSurvivor
        (family.first (Fin.last n))
        (family.second (Fin.last n)) ≃
      Fin input.step.code.flagCount :=
  correspondence.lastSurvivorEquiv.trans
    (input.code.survivingFlagEquiv
      input.wellFormed
      input.leftLastIndex
      input.rightLastIndex
      input.leftLastIndex_ne_rightLastIndex)

/-- The carrier correspondence advances through one matched pair
deletion. -/
noncomputable def step
    {n : ℕ}
    {family :
      DisplayedTwoCycleFamily
        system (n + 1)}
    {input :
      ShapeCode.InterfaceCode
        outerBoundaryCount (n + 1)}
    (correspondence :
      InterfaceCarrierCorrespondence
        family input)
    [Fintype α] [DecidableEq α] :
    InterfaceCarrierCorrespondence
      family.dropLast input.step where
  pointEquiv :=
    correspondence.stepPointEquiv
  first_eq := by
    intro index
    let oldBoundary :
        Permutation.PairSurvivor
          input.leftLastIndex
          input.rightLastIndex :=
      input.leftStepSurvivor index
    let oldFlag :
        Permutation.PairSurvivor
          (input.code.boundaryFlag
            input.leftLastIndex)
          (input.code.boundaryFlag
            input.rightLastIndex) :=
      Undec.Core.Holant.Source.ShapeCode.boundaryFlagPairSurvivor
        input.code input.wellFormed
        input.leftLastIndex
        input.rightLastIndex
        oldBoundary
    have hpoint :
        (correspondence.stepPointEquiv
          (family.dropLast.first index)) =
          input.code.survivingFlagEquiv
            input.wellFormed
            input.leftLastIndex
            input.rightLastIndex
            input.leftLastIndex_ne_rightLastIndex
            oldFlag := by
      apply congrArg
        (input.code.survivingFlagEquiv
          input.wellFormed
          input.leftLastIndex
          input.rightLastIndex
          input.leftLastIndex_ne_rightLastIndex)
      apply Subtype.ext
      simp only [
        lastSurvivorEquiv,
        Permutation.pairSurvivorEquivOfImages_val
      ]
      exact correspondence.first_eq
        index.castSucc
    rw [hpoint]
    rw [
      Undec.Core.Holant.Source.ShapeCode.survivingFlagEquiv_boundaryFlagPairSurvivor
    ]
    exact congrArg input.step.code.boundaryFlag
      (input.removeStep_left index)
  second_eq := by
    intro index
    let oldBoundary :
        Permutation.PairSurvivor
          input.leftLastIndex
          input.rightLastIndex :=
      input.rightStepSurvivor index
    let oldFlag :
        Permutation.PairSurvivor
          (input.code.boundaryFlag
            input.leftLastIndex)
          (input.code.boundaryFlag
            input.rightLastIndex) :=
      Undec.Core.Holant.Source.ShapeCode.boundaryFlagPairSurvivor
        input.code input.wellFormed
        input.leftLastIndex
        input.rightLastIndex
        oldBoundary
    have hpoint :
        (correspondence.stepPointEquiv
          (family.dropLast.second index)) =
          input.code.survivingFlagEquiv
            input.wellFormed
            input.leftLastIndex
            input.rightLastIndex
            input.leftLastIndex_ne_rightLastIndex
            oldFlag := by
      apply congrArg
        (input.code.survivingFlagEquiv
          input.wellFormed
          input.leftLastIndex
          input.rightLastIndex
          input.leftLastIndex_ne_rightLastIndex)
      apply Subtype.ext
      simp only [
        lastSurvivorEquiv,
        Permutation.pairSurvivorEquivOfImages_val
      ]
      exact correspondence.second_eq
        index.castSucc
    rw [hpoint]
    rw [
      Undec.Core.Holant.Source.ShapeCode.survivingFlagEquiv_boundaryFlagPairSurvivor
    ]
    exact congrArg input.step.code.boundaryFlag
      (input.removeStep_right index)

/-- Iterating the one-step carrier correspondence identifies the complete
suppression carrier with the final folded code's canonical flag range. -/
noncomputable def closePointEquiv :
    (pairCount : ℕ) →
    {α : Type u} →
    {system : PermutationSystem α} →
    [Fintype α] →
    [DecidableEq α] →
    {family :
      DisplayedTwoCycleFamily
        system pairCount} →
    {input :
      ShapeCode.InterfaceCode
        outerBoundaryCount pairCount} →
    InterfaceCarrierCorrespondence
      family input →
    (family.suppressAll
        pairCount).Carrier ≃
      Fin (input.close
        pairCount).code.flagCount
  | 0, _α, _system, _, _, _family,
      _input, correspondence =>
      correspondence.pointEquiv
  | n + 1, _α, _system, _, _, _family,
      _input, correspondence =>
      closePointEquiv n
        correspondence.step

end InterfaceCarrierCorrespondence

end PermutationSystem.DisplayedTwoCycleFamily

end Undec.Core.Holant.Source
