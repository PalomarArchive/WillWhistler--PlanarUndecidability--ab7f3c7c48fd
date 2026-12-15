module

public import Undec.Core.Holant.Diagram.OrderedGadgetOperator

/-!
# Rectangular operator reading of ordered gadgets

The first `inputWidth` ports are the column assignment. The last
`outputWidth` ports are the row assignment in reverse order. Unlike the
square reading, the two widths can differ, including when either is zero.
The assignment equivalence proves that this matrix reading retains the
entire boundary tensor.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.OrderedGadget

universe u

variable {R : Type u} {domainCardinality : ℕ}

/-- Flatten a rectangular operator entry into its ordered boundary ports. -/
def rectangularOperatorAssignment (inputWidth outputWidth : ℕ)
    (row : Fin outputWidth → Domain domainCardinality)
    (column : Fin inputWidth → Domain domainCardinality) :
    Fin (inputWidth + outputWidth) → Domain domainCardinality :=
  Fin.append column (row ∘ Fin.revPerm)

@[simp]
theorem rectangularOperatorAssignment_column (inputWidth outputWidth : ℕ)
    (row : Fin outputWidth → Domain domainCardinality)
    (column : Fin inputWidth → Domain domainCardinality)
    (index : Fin inputWidth) :
    rectangularOperatorAssignment inputWidth outputWidth row column
      (Fin.castAdd outputWidth index) = column index := by
  simp [rectangularOperatorAssignment]

@[simp]
theorem rectangularOperatorAssignment_row (inputWidth outputWidth : ℕ)
    (row : Fin outputWidth → Domain domainCardinality)
    (column : Fin inputWidth → Domain domainCardinality)
    (index : Fin outputWidth) :
    rectangularOperatorAssignment inputWidth outputWidth row column
      (Fin.natAdd inputWidth (Fin.revPerm index)) = row index := by
  rw [rectangularOperatorAssignment, Fin.append_right]
  simp

/-- Recover the input assignment from the first boundary block. -/
def rectangularOperatorColumn (inputWidth outputWidth : ℕ)
    (assignment : Fin (inputWidth + outputWidth) →
      Domain domainCardinality) :
    Fin inputWidth → Domain domainCardinality :=
  assignment ∘ Fin.castAdd outputWidth

/-- Recover the output assignment from the reversed final boundary block. -/
def rectangularOperatorRow (inputWidth outputWidth : ℕ)
    (assignment : Fin (inputWidth + outputWidth) →
      Domain domainCardinality) :
    Fin outputWidth → Domain domainCardinality :=
  assignment ∘ Fin.natAdd inputWidth ∘ Fin.revPerm

/-- Splitting then flattening a rectangular boundary assignment is the
identity, even for zero widths or an empty domain. -/
theorem rectangularOperatorAssignment_split (inputWidth outputWidth : ℕ)
    (assignment : Fin (inputWidth + outputWidth) →
      Domain domainCardinality) :
    rectangularOperatorAssignment inputWidth outputWidth
      (rectangularOperatorRow inputWidth outputWidth assignment)
      (rectangularOperatorColumn inputWidth outputWidth assignment) =
        assignment := by
  calc
    rectangularOperatorAssignment inputWidth outputWidth
        (rectangularOperatorRow inputWidth outputWidth assignment)
        (rectangularOperatorColumn inputWidth outputWidth assignment) =
      Fin.append
        (fun index => assignment (Fin.castAdd outputWidth index))
        (fun index => assignment (Fin.natAdd inputWidth index)) := by
      unfold rectangularOperatorAssignment rectangularOperatorColumn
        rectangularOperatorRow
      congr 1
      funext index
      simp
    _ = assignment := Fin.append_castAdd_natAdd

/-- The rectangular row/column convention is a bijection. -/
def rectangularOperatorAssignmentEquiv (inputWidth outputWidth : ℕ) :
    ((Fin outputWidth → Domain domainCardinality) ×
      (Fin inputWidth → Domain domainCardinality)) ≃
      (Fin (inputWidth + outputWidth) → Domain domainCardinality) where
  toFun indices := rectangularOperatorAssignment inputWidth outputWidth
    indices.1 indices.2
  invFun assignment :=
    (rectangularOperatorRow inputWidth outputWidth assignment,
      rectangularOperatorColumn inputWidth outputWidth assignment)
  left_inv := by
    rintro ⟨row, column⟩
    apply Prod.ext
    · funext index
      exact rectangularOperatorAssignment_row
        inputWidth outputWidth row column index
    · funext index
      exact rectangularOperatorAssignment_column
        inputWidth outputWidth row column index
  right_inv := rectangularOperatorAssignment_split inputWidth outputWidth

/-- Read an `(inputWidth + outputWidth)`-port gadget as a rectangular
matrix from input assignments to output assignments. -/
def rectangularOperatorMatrix [CommSemiring R]
    {inputWidth outputWidth : ℕ}
    (gadget : OrderedGadget R domainCardinality
      (inputWidth + outputWidth)) :
    Matrix (Fin outputWidth → Domain domainCardinality)
      (Fin inputWidth → Domain domainCardinality) R :=
  fun row column => gadget.evaluate
    (rectangularOperatorAssignment inputWidth outputWidth row column)

@[simp]
theorem rectangularOperatorMatrix_apply [CommSemiring R]
    {inputWidth outputWidth : ℕ}
    (gadget : OrderedGadget R domainCardinality
      (inputWidth + outputWidth))
    (row : Fin outputWidth → Domain domainCardinality)
    (column : Fin inputWidth → Domain domainCardinality) :
    gadget.rectangularOperatorMatrix row column =
      gadget.evaluate
        (rectangularOperatorAssignment inputWidth outputWidth
          row column) := rfl

/-- Equality of rectangular matrices is exactly equality of tensors. -/
theorem rectangularOperatorMatrix_eq_iff_evaluate_eq [CommSemiring R]
    {inputWidth outputWidth : ℕ}
    (first second : OrderedGadget R domainCardinality
      (inputWidth + outputWidth)) :
    first.rectangularOperatorMatrix = second.rectangularOperatorMatrix ↔
      first.evaluate = second.evaluate := by
  constructor
  · intro hmatrix
    funext assignment
    have hentry := congrFun (congrFun hmatrix
      (rectangularOperatorRow inputWidth outputWidth assignment))
      (rectangularOperatorColumn inputWidth outputWidth assignment)
    change first.evaluate
        (rectangularOperatorAssignment inputWidth outputWidth
          (rectangularOperatorRow inputWidth outputWidth assignment)
          (rectangularOperatorColumn inputWidth outputWidth assignment)) =
      second.evaluate
        (rectangularOperatorAssignment inputWidth outputWidth
          (rectangularOperatorRow inputWidth outputWidth assignment)
          (rectangularOperatorColumn inputWidth outputWidth assignment)) at hentry
    rw [rectangularOperatorAssignment_split] at hentry
    exact hentry
  · intro hevaluate
    ext row column
    exact congrFun hevaluate
      (rectangularOperatorAssignment inputWidth outputWidth row column)

/-- The existing square operator reading is the equal-width case. -/
theorem rectangularOperatorMatrix_square [CommSemiring R]
    {width : ℕ}
    (gadget : OrderedGadget R domainCardinality (width + width)) :
    gadget.rectangularOperatorMatrix = gadget.operatorMatrix := rfl

end Undec.Core.Holant.Diagram.OrderedGadget
