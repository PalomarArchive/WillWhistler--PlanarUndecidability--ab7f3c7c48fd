module

public import Undec.Core.Holant.Diagram.CodeGlueFoldFlagEmbedding
public import Undec.Core.Holant.Source.PermutationCycleJoin
public import Undec.Core.Holant.Source.Substitution.RotationSplice

/-!
# Named flag origins through a dependent interface fold

Canonical pair gluing repeatedly compresses the surviving flag carrier.
This module records where the two classes of flags retained by a complete
interface fold came from:

* an internal port keeps the same vertex and port origin;
* an outer boundary flag keeps the same outer-boundary origin.

The recursive vertex and port transports below follow the actual dependent
fold, rather than hiding its casts behind a cardinality argument.  These
lemmas are the audit interface for later rotation calculations.

No pairing, component, Euler, genus, substitution, planarity, or dichotomy
statement is made here.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

open Undec.Core.Holant.Diagram

namespace ShapeCode.InterfaceCode

/-- Position of a declared outer boundary in any current interface state. -/
def outerBoundaryPosition
    {outerBoundaryCount interfaceArity : ℕ}
    (input :
      Undec.Core.Holant.Diagram.ShapeCode.InterfaceCode
        outerBoundaryCount interfaceArity)
    (boundary : Fin outerBoundaryCount) :
    Fin input.code.boundaryCount :=
  Fin.cast input.boundaryCount_eq.symm
    (Undec.Core.Holant.Diagram.ShapeCode.outerBoundaryIndex
      (interfaceArity := interfaceArity)
      boundary)

/-- The same vertex followed through every carrier-preserving interface
glue. -/
def closeVertex
    {outerBoundaryCount : ℕ} :
    (interfaceArity : ℕ) →
    (input :
      Undec.Core.Holant.Diagram.ShapeCode.InterfaceCode
        outerBoundaryCount interfaceArity) →
    Fin input.code.vertexCount →
      Fin (input.close
        interfaceArity).code.vertexCount
  | 0, _input, vertex =>
      vertex
  | n + 1, input, vertex =>
      closeVertex n input.step vertex

/-- The same port followed through every carrier-preserving interface
glue. -/
def closePort
    {outerBoundaryCount : ℕ} :
    (interfaceArity : ℕ) →
    (input :
      Undec.Core.Holant.Diagram.ShapeCode.InterfaceCode
        outerBoundaryCount interfaceArity) →
    (vertex : Fin input.code.vertexCount) →
    Fin (input.code.arity vertex) →
      Fin
        ((input.close interfaceArity).code.arity
          (closeVertex
            interfaceArity input vertex))
  | 0, _input, _vertex, port =>
      port
  | n + 1, input, vertex, port =>
      closePort n input.step vertex port

/-- One canonical compression sends a new internal port flag back to the
same old internal port flag. -/
@[simp]
theorem stepFlagEmbedding_portFlag
    {outerBoundaryCount n : ℕ}
    (input :
      Undec.Core.Holant.Diagram.ShapeCode.InterfaceCode
        outerBoundaryCount (n + 1))
    (vertex : Fin input.code.vertexCount)
    (port : Fin (input.code.arity vertex)) :
    input.stepFlagEmbedding
        (input.step.code.portFlag vertex port) =
      input.code.portFlag vertex port := by
  let survivor :=
    Undec.Core.Holant.Source.ShapeCode.portFlagPairSurvivor
      input.code input.wellFormed
      input.leftLastIndex
      input.rightLastIndex
      vertex port
  have hcompressed :=
    Undec.Core.Holant.Source.ShapeCode.survivingFlagEquiv_portFlagPairSurvivor
      input.code input.wellFormed
      input.leftLastIndex
      input.rightLastIndex
      input.leftLastIndex_ne_rightLastIndex
      vertex port
  change
    input.code.survivingFlagEquiv
        input.wellFormed
        input.leftLastIndex
        input.rightLastIndex
        input.leftLastIndex_ne_rightLastIndex
        survivor =
      input.step.code.portFlag vertex port
    at hcompressed
  have hinverse :
      (input.code.survivingFlagEquiv
        input.wellFormed
        input.leftLastIndex
        input.rightLastIndex
        input.leftLastIndex_ne_rightLastIndex).symm
          (input.step.code.portFlag
            vertex port) =
        survivor := by
    exact
      (input.code.survivingFlagEquiv
        input.wellFormed
        input.leftLastIndex
        input.rightLastIndex
        input.leftLastIndex_ne_rightLastIndex).symm_apply_eq.mpr
          hcompressed.symm
  rw [
    Undec.Core.Holant.Diagram.ShapeCode.InterfaceCode.stepFlagEmbedding_apply,
    hinverse
  ]
  rfl

/-- One canonical compression sends a new outer boundary flag back to the
same old outer boundary flag. -/
@[simp]
theorem stepFlagEmbedding_outerBoundaryFlag
    {outerBoundaryCount n : ℕ}
    (input :
      Undec.Core.Holant.Diagram.ShapeCode.InterfaceCode
        outerBoundaryCount (n + 1))
    (boundary : Fin outerBoundaryCount) :
    input.stepFlagEmbedding
        (input.step.code.boundaryFlag
          (outerBoundaryPosition input.step
            boundary)) =
      input.code.boundaryFlag
        (outerBoundaryPosition input
          boundary) := by
  let oldBoundary :=
    input.outerStepSurvivor boundary
  let oldFlag :=
    Undec.Core.Holant.Source.ShapeCode.boundaryFlagPairSurvivor
      input.code input.wellFormed
      input.leftLastIndex
      input.rightLastIndex
      oldBoundary
  have hposition :
      Undec.Core.Holant.Encoding.FinRemoval.removeTwoEquivOfDistinct
          input.leftLastIndex
          input.rightLastIndex
          input.leftLastIndex_ne_rightLastIndex
          oldBoundary =
        outerBoundaryPosition input.step
          boundary := by
    exact input.removeStep_outer boundary
  have hcompressed :=
    Undec.Core.Holant.Source.ShapeCode.survivingFlagEquiv_boundaryFlagPairSurvivor
      input.code input.wellFormed
      input.leftLastIndex
      input.rightLastIndex
      input.leftLastIndex_ne_rightLastIndex
      oldBoundary
  rw [hposition] at hcompressed
  change
    input.code.survivingFlagEquiv
        input.wellFormed
        input.leftLastIndex
        input.rightLastIndex
        input.leftLastIndex_ne_rightLastIndex
        oldFlag =
      input.step.code.boundaryFlag
        (outerBoundaryPosition input.step
          boundary)
    at hcompressed
  have hinverse :
      (input.code.survivingFlagEquiv
        input.wellFormed
        input.leftLastIndex
        input.rightLastIndex
        input.leftLastIndex_ne_rightLastIndex).symm
          (input.step.code.boundaryFlag
            (outerBoundaryPosition input.step
              boundary)) =
        oldFlag := by
    exact
      (input.code.survivingFlagEquiv
        input.wellFormed
        input.leftLastIndex
        input.rightLastIndex
        input.leftLastIndex_ne_rightLastIndex).symm_apply_eq.mpr
          hcompressed.symm
  rw [
    Undec.Core.Holant.Diagram.ShapeCode.InterfaceCode.stepFlagEmbedding_apply,
    hinverse
  ]
  rfl

/-- Complete interface closure preserves the initial origin of every
internal port flag. -/
@[simp]
theorem closeFlagEmbedding_portFlag :
    (interfaceArity : ℕ) →
    {outerBoundaryCount : ℕ} →
    (input :
      Undec.Core.Holant.Diagram.ShapeCode.InterfaceCode
        outerBoundaryCount interfaceArity) →
    (vertex : Fin input.code.vertexCount) →
    (port : Fin (input.code.arity vertex)) →
    input.closeFlagEmbedding interfaceArity
        ((input.close interfaceArity).code.portFlag
          (closeVertex
            interfaceArity input vertex)
          (closePort
            interfaceArity input vertex port)) =
      input.code.portFlag vertex port
  | 0, _outerBoundaryCount, _input,
      _vertex, _port =>
      rfl
  | n + 1, _outerBoundaryCount, input,
      vertex, port => by
      rw [
        Undec.Core.Holant.Diagram.ShapeCode.InterfaceCode.closeFlagEmbedding_succ
      ]
      change
        input.stepFlagEmbedding
          (input.step.closeFlagEmbedding n
            ((input.step.close n).code.portFlag
              (closeVertex n input.step vertex)
              (closePort
                n input.step vertex port))) =
          input.code.portFlag vertex port
      rw [
        closeFlagEmbedding_portFlag
          n input.step vertex port,
        stepFlagEmbedding_portFlag
      ]

/-- Complete interface closure preserves the initial origin of every
declared outer boundary flag. -/
@[simp]
theorem closeFlagEmbedding_outerBoundaryFlag :
    (interfaceArity : ℕ) →
    {outerBoundaryCount : ℕ} →
    (input :
      Undec.Core.Holant.Diagram.ShapeCode.InterfaceCode
        outerBoundaryCount interfaceArity) →
    (boundary : Fin outerBoundaryCount) →
    input.closeFlagEmbedding interfaceArity
        ((input.close interfaceArity).code.boundaryFlag
          (outerBoundaryPosition
            (input.close interfaceArity)
            boundary)) =
      input.code.boundaryFlag
        (outerBoundaryPosition input
          boundary)
  | 0, _outerBoundaryCount, _input,
      _boundary =>
      rfl
  | n + 1, _outerBoundaryCount, input,
      boundary => by
      rw [
        Undec.Core.Holant.Diagram.ShapeCode.InterfaceCode.closeFlagEmbedding_succ
      ]
      change
        input.stepFlagEmbedding
          (input.step.closeFlagEmbedding n
            ((input.step.close n).code.boundaryFlag
              (outerBoundaryPosition
                (input.step.close n)
                boundary))) =
          input.code.boundaryFlag
            (outerBoundaryPosition input
              boundary)
      rw [
        closeFlagEmbedding_outerBoundaryFlag
          n input.step boundary,
        stepFlagEmbedding_outerBoundaryFlag
      ]

/-- Following a port through the complete fold commutes with cyclic
predecessor on its unchanged local port order. -/
theorem closePort_finRotate :
    (interfaceArity : ℕ) →
    {outerBoundaryCount : ℕ} →
    (input :
      Undec.Core.Holant.Diagram.ShapeCode.InterfaceCode
        outerBoundaryCount interfaceArity) →
    (vertex : Fin input.code.vertexCount) →
    (port : Fin (input.code.arity vertex)) →
    closePort interfaceArity input vertex
        ((finRotate
          (input.code.arity vertex)).symm port) =
      (finRotate
        ((input.close interfaceArity).code.arity
          (closeVertex
            interfaceArity input vertex))).symm
        (closePort
          interfaceArity input vertex port)
  | 0, _outerBoundaryCount, _input,
      _vertex, _port =>
      rfl
  | n + 1, _outerBoundaryCount, input,
      vertex, port =>
      closePort_finRotate
        n input.step vertex port

/-- At interface arity zero, the declared outer-position transport
commutes with cyclic predecessor. -/
theorem outerBoundaryPosition_finRotate_zero
    {outerBoundaryCount : ℕ}
    (input :
      Undec.Core.Holant.Diagram.ShapeCode.InterfaceCode
        outerBoundaryCount 0)
    (boundary : Fin outerBoundaryCount) :
    (finRotate input.code.boundaryCount).symm
        (outerBoundaryPosition input boundary) =
      outerBoundaryPosition input
        ((finRotate outerBoundaryCount).symm
          boundary) := by
  have hcount :
      outerBoundaryCount =
        input.code.boundaryCount := by
    simpa [
      Undec.Core.Holant.Diagram.ShapeCode.interfaceBoundaryCount
    ] using input.boundaryCount_eq.symm
  have hposition :
      outerBoundaryPosition input boundary =
        Fin.cast hcount boundary := by
    apply Fin.ext
    rfl
  rw [
    hposition,
    Undec.Core.Holant.Source.Permutation.finRotate_symm_cast
      hcount boundary
  ]
  apply Fin.ext
  rfl

/-- The initial origin of a final internal-port rotation step is the same
initial port's cyclic predecessor. -/
theorem closeFlagEmbedding_rotation_port
    (interfaceArity : ℕ)
    {outerBoundaryCount : ℕ}
    (input :
      Undec.Core.Holant.Diagram.ShapeCode.InterfaceCode
        outerBoundaryCount interfaceArity)
    (vertex : Fin input.code.vertexCount)
    (port : Fin (input.code.arity vertex)) :
    input.closeFlagEmbedding interfaceArity
        (canonicalRotation
          (input.close interfaceArity).code
          (input.close interfaceArity).wellFormed
          ((input.close interfaceArity).code.portFlag
            (closeVertex
              interfaceArity input vertex)
            (closePort
              interfaceArity input vertex port))) =
      input.code.portFlag vertex
        ((finRotate
          (input.code.arity vertex)).symm port) := by
  rw [
    canonicalRotation_port,
    ← closePort_finRotate
      interfaceArity input vertex port,
    closeFlagEmbedding_portFlag
  ]

/-- The initial origin of a final outer-boundary rotation step is the
cyclic predecessor within the retained outer block. -/
theorem closeFlagEmbedding_rotation_outerBoundary
    (interfaceArity : ℕ)
    {outerBoundaryCount : ℕ}
    (input :
      Undec.Core.Holant.Diagram.ShapeCode.InterfaceCode
        outerBoundaryCount interfaceArity)
    (boundary : Fin outerBoundaryCount) :
    input.closeFlagEmbedding interfaceArity
        (canonicalRotation
          (input.close interfaceArity).code
          (input.close interfaceArity).wellFormed
          ((input.close interfaceArity).code.boundaryFlag
            (outerBoundaryPosition
              (input.close interfaceArity)
              boundary))) =
      input.code.boundaryFlag
        (outerBoundaryPosition input
          ((finRotate outerBoundaryCount).symm
            boundary)) := by
  rw [canonicalRotation_boundary]
  rw [
    outerBoundaryPosition_finRotate_zero
      (input.close interfaceArity)
      boundary
  ]
  exact
    closeFlagEmbedding_outerBoundaryFlag
      interfaceArity input
      ((finRotate outerBoundaryCount).symm
        boundary)

end ShapeCode.InterfaceCode

end Undec.Core.Holant.Source
