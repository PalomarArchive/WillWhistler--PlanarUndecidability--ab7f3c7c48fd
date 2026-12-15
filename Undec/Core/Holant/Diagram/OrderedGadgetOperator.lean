module

public import Undec.Core.Holant.Diagram.OrderedGadgetRotation
public import Undec.Core.Holant.Diagram.OrderedGadgetStrand
public import Undec.Core.Holant.Diagram.OrderedGadgetBinary
public import Mathlib.Data.Matrix.Basic

/-!
# Operator reading and one-click bending

An ordered `2 * width`-port gadget is read as an operator with the first
`width` ports as columns and the last `width` ports as rows in reverse
order. Thus a boundary assignment is
`(column₀, …, column_{w-1}, row_{w-1}, …, row₀)`.

One cyclic rotation of the boundary is the concrete one-click bend. The
coordinate theorem below states exactly which row and column assignments
the rotated operator reads. It applies to every finite domain, including
the empty domain, and every commutative semiring.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.OrderedGadget

universe u

variable {R : Type u} {domainCardinality : ℕ}

/-- Flatten operator column and row assignments into ordered boundary
ports, reversing the upper row block. -/
def operatorAssignment (width : ℕ)
    (row column : Fin width → Domain domainCardinality) :
    Fin (width + width) → Domain domainCardinality :=
  Fin.append column (row ∘ Fin.revPerm)

@[simp]
theorem operatorAssignment_column (width : ℕ)
    (row column : Fin width → Domain domainCardinality)
    (index : Fin width) :
    operatorAssignment width row column
      (Fin.castAdd width index) = column index := by
  simp [operatorAssignment]

@[simp]
theorem operatorAssignment_row (width : ℕ)
    (row column : Fin width → Domain domainCardinality)
    (index : Fin width) :
    operatorAssignment width row column
      (Fin.natAdd width (Fin.revPerm index)) = row index := by
  rw [operatorAssignment, Fin.append_right]
  simp

/-- The column block extracted from a flat ordered boundary assignment. -/
def operatorColumn (width : ℕ)
    (assignment : Fin (width + width) → Domain domainCardinality) :
    Fin width → Domain domainCardinality :=
  assignment ∘ Fin.castAdd width

/-- The reversed upper row block extracted from a flat ordered boundary
assignment. -/
def operatorRow (width : ℕ)
    (assignment : Fin (width + width) → Domain domainCardinality) :
    Fin width → Domain domainCardinality :=
  assignment ∘ Fin.natAdd width ∘ Fin.revPerm

/-- Flattening the two operator indices recovers every boundary assignment.
There is no information loss in the operator reading, including width zero. -/
theorem operatorAssignment_split (width : ℕ)
    (assignment : Fin (width + width) → Domain domainCardinality) :
    operatorAssignment width
      (operatorRow width assignment)
      (operatorColumn width assignment) = assignment := by
  calc
    operatorAssignment width
        (operatorRow width assignment)
        (operatorColumn width assignment) =
      Fin.append
        (fun index => assignment (Fin.castAdd width index))
        (fun index => assignment (Fin.natAdd width index)) := by
      unfold operatorAssignment operatorColumn operatorRow
      congr 1
      funext index
      simp
    _ = assignment := Fin.append_castAdd_natAdd

/-- The column and reversed-row convention is a bijection between pairs
of operator indices and ordered boundary assignments. -/
def operatorAssignmentEquiv (width : ℕ) :
    ((Fin width → Domain domainCardinality) ×
      (Fin width → Domain domainCardinality)) ≃
      (Fin (width + width) → Domain domainCardinality) where
  toFun indices := operatorAssignment width indices.1 indices.2
  invFun assignment :=
    (operatorRow width assignment, operatorColumn width assignment)
  left_inv := by
    rintro ⟨row, column⟩
    apply Prod.ext
    · funext index
      exact operatorAssignment_row width row column index
    · funext index
      exact operatorAssignment_column width row column index
  right_inv := operatorAssignment_split width

/-- The operator matrix of a gadget in the ordered column/reversed-row
boundary convention. -/
def operatorMatrix [CommSemiring R] {width : ℕ}
    (gadget : OrderedGadget R domainCardinality (width + width)) :
    Matrix (Fin width → Domain domainCardinality)
      (Fin width → Domain domainCardinality) R :=
  fun row column => gadget.evaluate (operatorAssignment width row column)

@[simp]
theorem operatorMatrix_apply [CommSemiring R] {width : ℕ}
    (gadget : OrderedGadget R domainCardinality (width + width))
    (row column : Fin width → Domain domainCardinality) :
    gadget.operatorMatrix row column =
      gadget.evaluate (operatorAssignment width row column) := rfl

/-- Equality of operator matrices is exactly equality of the underlying
even-port tensors. -/
theorem operatorMatrix_eq_iff_evaluate_eq [CommSemiring R] {width : ℕ}
    (first second : OrderedGadget R domainCardinality (width + width)) :
    first.operatorMatrix = second.operatorMatrix ↔
      first.evaluate = second.evaluate := by
  constructor
  · intro hmatrix
    funext assignment
    let row := operatorRow width assignment
    let column := operatorColumn width assignment
    have hentry := congrFun (congrFun hmatrix row) column
    change first.evaluate
        (operatorAssignment width row column) =
      second.evaluate (operatorAssignment width row column) at hentry
    change first.evaluate
        (operatorAssignment width
          (operatorRow width assignment)
          (operatorColumn width assignment)) =
      second.evaluate
        (operatorAssignment width
          (operatorRow width assignment)
          (operatorColumn width assignment)) at hentry
    rw [operatorAssignment_split] at hentry
    exact hentry
  · intro hevaluate
    ext row column
    exact congrFun hevaluate (operatorAssignment width row column)

/-- Column values seen by the original gadget after one external
boundary rotation. -/
def bentColumn (width : ℕ)
    (row column : Fin width → Domain domainCardinality) :
    Fin width → Domain domainCardinality :=
  fun index =>
    operatorAssignment width row column
      ((finRotate (width + width)) (Fin.castAdd width index))

/-- Row values seen by the original gadget after one external boundary
rotation, in the reversed upper-block convention. -/
def bentRow (width : ℕ)
    (row column : Fin width → Domain domainCardinality) :
    Fin width → Domain domainCardinality :=
  fun index =>
    operatorAssignment width row column
      ((finRotate (width + width))
        (Fin.natAdd width (Fin.revPerm index)))

/-- Bending the operator coordinates once gives exactly the cyclically
rotated flat boundary assignment. -/
theorem operatorAssignment_bent (width : ℕ)
    (row column : Fin width → Domain domainCardinality) :
    operatorAssignment width
        (bentRow width row column) (bentColumn width row column) =
      operatorAssignment width row column ∘
        finRotate (width + width) := by
  let shifted := operatorAssignment width row column ∘
    finRotate (width + width)
  calc
    operatorAssignment width
        (bentRow width row column) (bentColumn width row column) =
      Fin.append
        (fun index => shifted (Fin.castAdd width index))
        (fun index => shifted (Fin.natAdd width index)) := by
      unfold operatorAssignment
      congr 1
      funext index
      simp [bentRow, shifted]
    _ = shifted := Fin.append_castAdd_natAdd

/-- One-click bending acts on an operator matrix by moving one boundary
position across the input/output split. -/
theorem operatorMatrix_rotateExternal [CommSemiring R] {width : ℕ}
    (gadget : OrderedGadget R domainCardinality (width + width))
    (row column : Fin width → Domain domainCardinality) :
    gadget.rotateExternal.operatorMatrix row column =
      gadget.operatorMatrix
        (bentRow width row column) (bentColumn width row column) := by
  rw [operatorMatrix_apply, evaluate_rotateExternal,
    operatorMatrix_apply, operatorAssignment_bent]

/-- For one wire, bending swaps the row assignment into the column slot. -/
theorem bentColumn_one
    (row column : Fin 1 → Domain domainCardinality) :
    bentColumn 1 row column = row := by
  funext index
  have hindex : index = (0 : Fin 1) := Subsingleton.elim _ _
  subst index
  have hrotate :
      (finRotate 2) (Fin.castAdd 1 (0 : Fin 1)) =
        Fin.natAdd 1 (Fin.revPerm (0 : Fin 1)) := by decide
  change operatorAssignment 1 row column
    ((finRotate 2) (Fin.castAdd 1 (0 : Fin 1))) = row 0
  rw [hrotate, operatorAssignment_row]

/-- For one wire, bending swaps the column assignment into the row slot. -/
theorem bentRow_one
    (row column : Fin 1 → Domain domainCardinality) :
    bentRow 1 row column = column := by
  funext index
  have hindex : index = (0 : Fin 1) := Subsingleton.elim _ _
  subst index
  have hrotate :
      (finRotate 2) (Fin.natAdd 1 (Fin.revPerm (0 : Fin 1))) =
        Fin.castAdd 1 (0 : Fin 1) := by decide
  change operatorAssignment 1 row column
    ((finRotate 2) (Fin.natAdd 1 (Fin.revPerm (0 : Fin 1)))) = column 0
  rw [hrotate, operatorAssignment_column]

/-- The width-one instance of one-click bending is ordinary matrix
transposition. -/
theorem operatorMatrix_rotateExternal_one [CommSemiring R]
    (gadget : OrderedGadget R domainCardinality (1 + 1)) :
    gadget.rotateExternal.operatorMatrix (width := 1) =
      Matrix.transpose (gadget.operatorMatrix (width := 1)) := by
  ext row column
  rw [operatorMatrix_rotateExternal,
    bentRow_one, bentColumn_one]
  rfl

/-- The binary matrix interface reads the first port as its row; the
operator convention reads the first port as its column. This equation
pins down their transposed coordinate conventions. -/
theorem operatorMatrix_one_apply_eq_binaryMatrix [CommSemiring R]
    (gadget : OrderedGadget R domainCardinality 2)
    (row column : Fin 1 → Domain domainCardinality) :
    gadget.operatorMatrix (width := 1) row column =
      gadget.binaryMatrix (column 0) (row 0) := by
  rw [operatorMatrix_apply, binaryMatrix_apply]
  congr 1
  have hzero : operatorAssignment 1 row column (0 : Fin 2) =
      column 0 := by
    simpa using operatorAssignment_column 1 row column (0 : Fin 1)
  have hone : operatorAssignment 1 row column (1 : Fin 2) =
      row 0 := by
    have hindex : (Fin.natAdd 1 (Fin.revPerm (0 : Fin 1)) : Fin 2) = 1 :=
      by decide
    rw [← hindex]
    exact operatorAssignment_row 1 row column 0
  funext index
  have hcases : index = 0 ∨ index = 1 := by
    have hvalue : index.val = 0 ∨ index.val = 1 := by omega
    rcases hvalue with hvalue | hvalue
    · exact Or.inl (Fin.ext hvalue)
    · exact Or.inr (Fin.ext hvalue)
  rcases hcases with rfl | rfl <;> simp [hzero, hone]

/-- The one-edge strand is the width-one identity operator in this
boundary convention. -/
theorem operatorMatrix_strand [CommSemiring R] :
    (strand R domainCardinality).operatorMatrix (width := 1) = 1 := by
  ext row column
  have hrows : row = column ↔ row 0 = column 0 := by
    constructor
    · rintro rfl
      rfl
    · intro hvalue
      funext index
      have hindex : index = (0 : Fin 1) := Subsingleton.elim _ _
      simpa [hindex] using hvalue
  have hzero : operatorAssignment 1 row column (0 : Fin 2) =
      column 0 := by
    simpa using operatorAssignment_column 1 row column (0 : Fin 1)
  have hone : operatorAssignment 1 row column (1 : Fin 2) =
      row 0 := by
    have hindex : (Fin.natAdd 1 (Fin.revPerm (0 : Fin 1)) : Fin 2) = 1 :=
      by decide
    rw [← hindex]
    exact operatorAssignment_row 1 row column 0
  simp only [operatorMatrix_apply, evaluate_strand, Matrix.one_apply,
    hzero, hone]
  simp [hrows, eq_comm]

end Undec.Core.Holant.Diagram.OrderedGadget
