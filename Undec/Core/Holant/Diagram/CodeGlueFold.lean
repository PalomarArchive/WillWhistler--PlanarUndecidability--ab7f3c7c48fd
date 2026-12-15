module

public import Undec.Core.Holant.Diagram.CodeGlue
public import Undec.Core.Holant.Diagram.GlueFold

/-!
# Canonical iterated interface gluing on dependent shape codes

This module is the dependent finite-code counterpart of semantic
`HalfEdge.glueInterface`.  Its input wrapper records, in the type, that the
boundary table has the canonical order

`outer boundaries, left interface, right interface`.

One step glues the last position of each interface block using the already
audited dependent pair-gluing operation.  Canonical two-position deletion
therefore leaves exactly the same order with both interface blocks shortened
by one.  Recursion closes the complete interface.

The wrapper deliberately bundles well-formedness and the boundary-count
equation.  This keeps every recursive call proof-carrying while leaving the
underlying `ShapeCode` unchanged apart from the actual pair glues.  Raw
correspondence, semantic denotation, effectivity, encoded size, source
preservation, and bit-machine time are separate modules and audit roots.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.ShapeCode

open Undec.Core.Holant.Diagram.HalfEdge
open Undec.Core.Holant.Encoding.FinRemoval
open Undec.Core.Holant.Encoding.IndexRemoval

/-- Number of boundary positions in a code with an outer block followed by
two equally sized interface blocks.  The association matches dependent
disjoint union: `(outer + left) + right`. -/
def interfaceBoundaryCount
    (outerBoundaryCount interfaceArity : ℕ) : ℕ :=
  outerBoundaryCount + interfaceArity + interfaceArity

/-- Canonical interpretation of the flat finite boundary range as the
semantic outer/left/right sum. -/
def interfaceBoundaryFinEquiv
    (outerBoundaryCount interfaceArity : ℕ) :
    Fin (interfaceBoundaryCount
      outerBoundaryCount interfaceArity) ≃
      InterfaceBoundary
        (Fin outerBoundaryCount) interfaceArity :=
  (@finSumFinEquiv
      (outerBoundaryCount + interfaceArity)
      interfaceArity).symm |>.trans
    (Equiv.sumCongr
      (@finSumFinEquiv
        outerBoundaryCount interfaceArity).symm
      (Equiv.refl (Fin interfaceArity))) |>.trans
    (Equiv.sumAssoc
      (Fin outerBoundaryCount)
      (Fin interfaceArity)
      (Fin interfaceArity))

/-- Flat position of one outer boundary. -/
def outerBoundaryIndex
    {outerBoundaryCount interfaceArity : ℕ}
    (boundary : Fin outerBoundaryCount) :
    Fin (interfaceBoundaryCount
      outerBoundaryCount interfaceArity) :=
  Fin.castAdd interfaceArity
    (Fin.castAdd interfaceArity boundary)

/-- Flat position of one left-interface port. -/
def leftInterfaceIndex
    {outerBoundaryCount interfaceArity : ℕ}
    (port : Fin interfaceArity) :
    Fin (interfaceBoundaryCount
      outerBoundaryCount interfaceArity) :=
  Fin.castAdd interfaceArity
    (Fin.natAdd outerBoundaryCount port)

/-- Flat position of one right-interface port. -/
def rightInterfaceIndex
    {outerBoundaryCount interfaceArity : ℕ}
    (port : Fin interfaceArity) :
    Fin (interfaceBoundaryCount
      outerBoundaryCount interfaceArity) :=
  Fin.natAdd
    (outerBoundaryCount + interfaceArity) port

@[simp]
theorem interfaceBoundaryFinEquiv_outer
    {outerBoundaryCount interfaceArity : ℕ}
    (boundary : Fin outerBoundaryCount) :
    interfaceBoundaryFinEquiv
        outerBoundaryCount interfaceArity
        (outerBoundaryIndex
          (interfaceArity := interfaceArity) boundary) =
      Sum.inl boundary := by
  change
    (Equiv.sumAssoc
      (Fin outerBoundaryCount)
      (Fin interfaceArity)
      (Fin interfaceArity))
      ((Equiv.sumCongr
        (@finSumFinEquiv
          outerBoundaryCount interfaceArity).symm
        (Equiv.refl (Fin interfaceArity)))
        ((@finSumFinEquiv
          (outerBoundaryCount + interfaceArity)
          interfaceArity).symm
          (Fin.castAdd interfaceArity
            (Fin.castAdd interfaceArity boundary)))) =
      Sum.inl boundary
  simp

@[simp]
theorem interfaceBoundaryFinEquiv_left
    {outerBoundaryCount interfaceArity : ℕ}
    (port : Fin interfaceArity) :
    interfaceBoundaryFinEquiv
        outerBoundaryCount interfaceArity
        (leftInterfaceIndex
          (outerBoundaryCount := outerBoundaryCount) port) =
      leftInterfaceBoundary
        (OuterBoundary := Fin outerBoundaryCount) port := by
  change
    (Equiv.sumAssoc
      (Fin outerBoundaryCount)
      (Fin interfaceArity)
      (Fin interfaceArity))
      ((Equiv.sumCongr
        (@finSumFinEquiv
          outerBoundaryCount interfaceArity).symm
        (Equiv.refl (Fin interfaceArity)))
        ((@finSumFinEquiv
          (outerBoundaryCount + interfaceArity)
          interfaceArity).symm
          (Fin.castAdd interfaceArity
            (Fin.natAdd outerBoundaryCount port)))) =
      Sum.inr (Sum.inl port)
  simp

@[simp]
theorem interfaceBoundaryFinEquiv_right
    {outerBoundaryCount interfaceArity : ℕ}
    (port : Fin interfaceArity) :
    interfaceBoundaryFinEquiv
        outerBoundaryCount interfaceArity
        (rightInterfaceIndex
          (outerBoundaryCount := outerBoundaryCount) port) =
      rightInterfaceBoundary
        (OuterBoundary := Fin outerBoundaryCount) port := by
  change
    (Equiv.sumAssoc
      (Fin outerBoundaryCount)
      (Fin interfaceArity)
      (Fin interfaceArity))
      ((Equiv.sumCongr
        (@finSumFinEquiv
          outerBoundaryCount interfaceArity).symm
        (Equiv.refl (Fin interfaceArity)))
        ((@finSumFinEquiv
          (outerBoundaryCount + interfaceArity)
          interfaceArity).symm
          (Fin.natAdd
            (outerBoundaryCount + interfaceArity) port))) =
      Sum.inr (Sum.inr port)
  simp

/-- A well-formed dependent shape whose boundary table has the canonical
outer/left/right interface layout. -/
structure InterfaceCode
    (outerBoundaryCount interfaceArity : ℕ) where
  /-- Underlying dependent finite shape. -/
  code : ShapeCode
  /-- Complete shape invariant. -/
  wellFormed : code.WellFormed
  /-- Exact flat boundary-table dimension and layout witness. -/
  boundaryCount_eq :
    code.boundaryCount =
      interfaceBoundaryCount
        outerBoundaryCount interfaceArity

namespace InterfaceCode

/-- Last position of the left block before one interface step. -/
def leftLastIndex
    {outerBoundaryCount n : ℕ}
    (input : InterfaceCode outerBoundaryCount (n + 1)) :
    Fin input.code.boundaryCount :=
  Fin.cast input.boundaryCount_eq.symm
    (leftInterfaceIndex
      (outerBoundaryCount := outerBoundaryCount)
      (Fin.last n))

/-- Last position of the right block before one interface step. -/
def rightLastIndex
    {outerBoundaryCount n : ℕ}
    (input : InterfaceCode outerBoundaryCount (n + 1)) :
    Fin input.code.boundaryCount :=
  Fin.cast input.boundaryCount_eq.symm
    (rightInterfaceIndex
      (outerBoundaryCount := outerBoundaryCount)
      (Fin.last n))

@[simp]
theorem leftLastIndex_val
    {outerBoundaryCount n : ℕ}
    (input : InterfaceCode outerBoundaryCount (n + 1)) :
    (input.leftLastIndex).val =
      outerBoundaryCount + n :=
  rfl

@[simp]
theorem rightLastIndex_val
    {outerBoundaryCount n : ℕ}
    (input : InterfaceCode outerBoundaryCount (n + 1)) :
    (input.rightLastIndex).val =
      outerBoundaryCount + (n + 1) + n :=
  rfl

/-- Under the canonical flat-to-sum interpretation, the selected numeric
left position is exactly the final left-interface port. -/
@[simp]
theorem interfaceBoundaryFinEquiv_leftLastIndex
    {outerBoundaryCount n : ℕ}
    (input : InterfaceCode outerBoundaryCount (n + 1)) :
    interfaceBoundaryFinEquiv
        outerBoundaryCount (n + 1)
        ((finCongr input.boundaryCount_eq)
          input.leftLastIndex) =
      leftInterfaceBoundary
        (OuterBoundary := Fin outerBoundaryCount)
        (Fin.last n) := by
  simp [leftLastIndex]

/-- Under the canonical flat-to-sum interpretation, the selected numeric
right position is exactly the final right-interface port. -/
@[simp]
theorem interfaceBoundaryFinEquiv_rightLastIndex
    {outerBoundaryCount n : ℕ}
    (input : InterfaceCode outerBoundaryCount (n + 1)) :
    interfaceBoundaryFinEquiv
        outerBoundaryCount (n + 1)
        ((finCongr input.boundaryCount_eq)
          input.rightLastIndex) =
      rightInterfaceBoundary
        (OuterBoundary := Fin outerBoundaryCount)
        (Fin.last n) := by
  simp [rightLastIndex]

/-- The selected left and right positions are definitionally in different
interface blocks. -/
theorem leftLastIndex_ne_rightLastIndex
    {outerBoundaryCount n : ℕ}
    (input : InterfaceCode outerBoundaryCount (n + 1)) :
    input.leftLastIndex ≠ input.rightLastIndex := by
  intro heq
  have hval := congrArg Fin.val heq
  simp only [leftLastIndex_val, rightLastIndex_val] at hval
  omega

/-- An outer boundary, viewed as a survivor of one interface step. -/
def outerStepSurvivor
    {outerBoundaryCount n : ℕ}
    (input : InterfaceCode outerBoundaryCount (n + 1))
    (boundary : Fin outerBoundaryCount) :
    {index : Fin input.code.boundaryCount //
      index ≠ input.leftLastIndex ∧
        index ≠ input.rightLastIndex} :=
  ⟨Fin.cast input.boundaryCount_eq.symm
      (outerBoundaryIndex
        (interfaceArity := n + 1) boundary),
    by
      constructor <;> intro heq
      · have hval := congrArg Fin.val heq
        change boundary.val = outerBoundaryCount + n at hval
        omega
      · have hval := congrArg Fin.val heq
        change
          boundary.val =
            outerBoundaryCount + (n + 1) + n at hval
        omega⟩

/-- A non-final left-interface port, viewed as a survivor of one step. -/
def leftStepSurvivor
    {outerBoundaryCount n : ℕ}
    (input : InterfaceCode outerBoundaryCount (n + 1))
    (port : Fin n) :
    {index : Fin input.code.boundaryCount //
      index ≠ input.leftLastIndex ∧
        index ≠ input.rightLastIndex} :=
  ⟨Fin.cast input.boundaryCount_eq.symm
      (leftInterfaceIndex
        (outerBoundaryCount := outerBoundaryCount)
        port.castSucc),
    by
      constructor <;> intro heq
      · have hval := congrArg Fin.val heq
        change
          outerBoundaryCount + port.val =
            outerBoundaryCount + n at hval
        omega
      · have hval := congrArg Fin.val heq
        change
          outerBoundaryCount + port.val =
            outerBoundaryCount + (n + 1) + n at hval
        omega⟩

/-- A non-final right-interface port, viewed as a survivor of one step. -/
def rightStepSurvivor
    {outerBoundaryCount n : ℕ}
    (input : InterfaceCode outerBoundaryCount (n + 1))
    (port : Fin n) :
    {index : Fin input.code.boundaryCount //
      index ≠ input.leftLastIndex ∧
        index ≠ input.rightLastIndex} :=
  ⟨Fin.cast input.boundaryCount_eq.symm
      (rightInterfaceIndex
        (outerBoundaryCount := outerBoundaryCount)
        port.castSucc),
    by
      constructor <;> intro heq
      · have hval := congrArg Fin.val heq
        change
          outerBoundaryCount + (n + 1) + port.val =
            outerBoundaryCount + n at hval
        omega
      · have hval := congrArg Fin.val heq
        change
          outerBoundaryCount + (n + 1) + port.val =
            outerBoundaryCount + (n + 1) + n at hval
        omega⟩

/-- Removing one left/right pair changes the exact flat boundary dimension
from arity `n + 1` to arity `n`. -/
theorem boundaryCount_sub_two_eq
    {outerBoundaryCount n : ℕ}
    (input : InterfaceCode outerBoundaryCount (n + 1)) :
    input.code.boundaryCount - 2 =
      interfaceBoundaryCount outerBoundaryCount n := by
  rw [input.boundaryCount_eq]
  unfold interfaceBoundaryCount
  omega

/-- Canonical deletion leaves every outer boundary at the same flat
position. -/
theorem removeStep_outer
    {outerBoundaryCount n : ℕ}
    (input : InterfaceCode outerBoundaryCount (n + 1))
    (boundary : Fin outerBoundaryCount) :
    removeTwoEquivOfDistinct
        input.leftLastIndex input.rightLastIndex
        input.leftLastIndex_ne_rightLastIndex
        (input.outerStepSurvivor boundary) =
      Fin.cast input.boundaryCount_sub_two_eq.symm
        (outerBoundaryIndex
          (interfaceArity := n) boundary) := by
  apply Fin.ext
  rw [Undec.Core.Holant.Encoding.IndexRemoval.removeTwoEquivOfDistinct_val]
  change
    compressTwo
        (outerBoundaryCount + n)
        (outerBoundaryCount + (n + 1) + n)
        boundary.val =
      boundary.val
  unfold compressTwo removedBelow
  split <;> split <;> omega

/-- Canonical deletion leaves each surviving left-interface port at its
old flat position. -/
theorem removeStep_left
    {outerBoundaryCount n : ℕ}
    (input : InterfaceCode outerBoundaryCount (n + 1))
    (port : Fin n) :
    removeTwoEquivOfDistinct
        input.leftLastIndex input.rightLastIndex
        input.leftLastIndex_ne_rightLastIndex
        (input.leftStepSurvivor port) =
      Fin.cast input.boundaryCount_sub_two_eq.symm
        (leftInterfaceIndex
          (outerBoundaryCount := outerBoundaryCount) port) := by
  apply Fin.ext
  rw [Undec.Core.Holant.Encoding.IndexRemoval.removeTwoEquivOfDistinct_val]
  change
    compressTwo
        (outerBoundaryCount + n)
        (outerBoundaryCount + (n + 1) + n)
        (outerBoundaryCount + port.val) =
      outerBoundaryCount + port.val
  unfold compressTwo removedBelow
  split <;> split <;> omega

/-- Canonical deletion shifts each surviving right-interface port left by
exactly the removed final left position. -/
theorem removeStep_right
    {outerBoundaryCount n : ℕ}
    (input : InterfaceCode outerBoundaryCount (n + 1))
    (port : Fin n) :
    removeTwoEquivOfDistinct
        input.leftLastIndex input.rightLastIndex
        input.leftLastIndex_ne_rightLastIndex
        (input.rightStepSurvivor port) =
      Fin.cast input.boundaryCount_sub_two_eq.symm
        (rightInterfaceIndex
          (outerBoundaryCount := outerBoundaryCount) port) := by
  apply Fin.ext
  rw [Undec.Core.Holant.Encoding.IndexRemoval.removeTwoEquivOfDistinct_val]
  change
    compressTwo
        (outerBoundaryCount + n)
        (outerBoundaryCount + (n + 1) + n)
        (outerBoundaryCount + (n + 1) + port.val) =
      outerBoundaryCount + n + port.val
  unfold compressTwo removedBelow
  split <;> split <;> omega

/-- One canonical dependent interface step.  The result has the same outer
block and both interface blocks shortened by one. -/
def step
    {outerBoundaryCount n : ℕ}
    (input : InterfaceCode outerBoundaryCount (n + 1)) :
    InterfaceCode outerBoundaryCount n :=
  let hdistinct :=
    input.leftLastIndex_ne_rightLastIndex
  let glued :=
    input.code.gluePair input.wellFormed
      input.leftLastIndex input.rightLastIndex hdistinct
  { code := glued
    wellFormed :=
      input.code.gluePair_wellFormed input.wellFormed
        input.leftLastIndex input.rightLastIndex hdistinct
    boundaryCount_eq :=
      input.boundaryCount_sub_two_eq }

@[simp]
theorem step_boundaryCount
    {outerBoundaryCount n : ℕ}
    (input : InterfaceCode outerBoundaryCount (n + 1)) :
    input.step.code.boundaryCount =
      interfaceBoundaryCount outerBoundaryCount n :=
  input.step.boundaryCount_eq

@[simp]
theorem step_vertexCount
    {outerBoundaryCount n : ℕ}
    (input : InterfaceCode outerBoundaryCount (n + 1)) :
    input.step.code.vertexCount =
      input.code.vertexCount := by
  unfold step
  simp

/-- One interface-gluing step leaves every vertex arity unchanged. -/
theorem step_arity_cast
    {outerBoundaryCount n : ℕ}
    (input : InterfaceCode outerBoundaryCount (n + 1))
    (vertex : Fin input.step.code.vertexCount) :
    input.step.code.arity vertex =
      input.code.arity (Fin.cast input.step_vertexCount vertex) := by
  rfl

@[simp]
theorem step_flagCount
    {outerBoundaryCount n : ℕ}
    (input : InterfaceCode outerBoundaryCount (n + 1)) :
    input.step.code.flagCount =
      input.code.flagCount - 2 := by
  unfold step
  simp

/-- Recursively close both complete interface blocks.  The result remains an
`InterfaceCode` at arity zero, so the exact outer-boundary equation and
well-formedness proof stay bundled with the final code. -/
def close
    {outerBoundaryCount : ℕ} :
    (interfaceArity : ℕ) →
      InterfaceCode outerBoundaryCount interfaceArity →
      InterfaceCode outerBoundaryCount 0
  | 0, input => input
  | n + 1, input => close n input.step

@[simp]
theorem close_zero
    {outerBoundaryCount : ℕ}
    (input : InterfaceCode outerBoundaryCount 0) :
    close 0 input = input :=
  rfl

@[simp]
theorem close_succ
    {outerBoundaryCount n : ℕ}
    (input : InterfaceCode outerBoundaryCount (n + 1)) :
    close (n + 1) input =
      close n input.step :=
  rfl

/-- Closing an interface leaves the vertex count unchanged. -/
theorem close_vertexCount
    {outerBoundaryCount : ℕ}
    (interfaceArity : ℕ)
    (input : InterfaceCode
      outerBoundaryCount interfaceArity) :
    (close interfaceArity input).code.vertexCount =
      input.code.vertexCount := by
  induction interfaceArity with
  | zero =>
      rfl
  | succ n induction =>
      rw [close_succ, induction, step_vertexCount]

/-- Closing an interface preserves the arity of every vertex in order. -/
theorem close_arity
    {outerBoundaryCount : ℕ}
    (interfaceArity : ℕ)
    (input : InterfaceCode outerBoundaryCount interfaceArity)
    (vertex : Fin (close interfaceArity input).code.vertexCount) :
    (close interfaceArity input).code.arity vertex =
      input.code.arity
        (Fin.cast (close_vertexCount interfaceArity input) vertex) := by
  induction interfaceArity with
  | zero => rfl
  | succ n induction =>
      change
        (close n input.step).code.arity vertex =
          input.code.arity
            (Fin.cast (close_vertexCount (n + 1) input) vertex)
      calc
        (close n input.step).code.arity vertex =
            input.step.code.arity
              (Fin.cast (close_vertexCount n input.step) vertex) :=
          induction input.step vertex
        _ = input.code.arity
              (Fin.cast (close_vertexCount (n + 1) input) vertex) := by
          rw [step_arity_cast]
          congr 1

/-- Closing an interface removes exactly two flags per glued pair. -/
theorem close_flagCount
    {outerBoundaryCount : ℕ}
    (interfaceArity : ℕ)
    (input : InterfaceCode
      outerBoundaryCount interfaceArity) :
    (close interfaceArity input).code.flagCount =
      input.code.flagCount - 2 * interfaceArity := by
  induction interfaceArity with
  | zero =>
      simp
  | succ n induction =>
      rw [close_succ, induction, step_flagCount]
      omega

/-- The final boundary count is exactly the declared outer count. -/
theorem close_boundaryCount
    {outerBoundaryCount : ℕ}
    (interfaceArity : ℕ)
    (input : InterfaceCode
      outerBoundaryCount interfaceArity) :
    (close interfaceArity input).code.boundaryCount =
      outerBoundaryCount := by
  simpa [interfaceBoundaryCount] using
    (close interfaceArity input).boundaryCount_eq

/-- Public underlying dependent shape after closing the interface. -/
def glueInterface
    {outerBoundaryCount interfaceArity : ℕ}
    (input : InterfaceCode
      outerBoundaryCount interfaceArity) :
    ShapeCode :=
  (close interfaceArity input).code

/-- The public folded code is well formed by construction. -/
theorem glueInterface_wellFormed
    {outerBoundaryCount interfaceArity : ℕ}
    (input : InterfaceCode
      outerBoundaryCount interfaceArity) :
    input.glueInterface.WellFormed :=
  (close interfaceArity input).wellFormed

@[simp]
theorem glueInterface_boundaryCount
    {outerBoundaryCount interfaceArity : ℕ}
    (input : InterfaceCode
      outerBoundaryCount interfaceArity) :
    input.glueInterface.boundaryCount =
      outerBoundaryCount :=
  close_boundaryCount interfaceArity input

@[simp]
theorem glueInterface_vertexCount
    {outerBoundaryCount interfaceArity : ℕ}
    (input : InterfaceCode
      outerBoundaryCount interfaceArity) :
    input.glueInterface.vertexCount =
      input.code.vertexCount :=
  close_vertexCount interfaceArity input

/-- Complete interface gluing retains each original vertex arity. -/
theorem glueInterface_arity
    {outerBoundaryCount interfaceArity : ℕ}
    (input : InterfaceCode outerBoundaryCount interfaceArity)
    (vertex : Fin input.glueInterface.vertexCount) :
    input.glueInterface.arity vertex =
      input.code.arity
        (Fin.cast input.glueInterface_vertexCount vertex) :=
  close_arity interfaceArity input vertex

@[simp]
theorem glueInterface_flagCount
    {outerBoundaryCount interfaceArity : ℕ}
    (input : InterfaceCode
      outerBoundaryCount interfaceArity) :
    input.glueInterface.flagCount =
      input.code.flagCount - 2 * interfaceArity :=
  close_flagCount interfaceArity input

end InterfaceCode

end Undec.Core.Holant.Diagram.ShapeCode
