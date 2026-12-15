module

public import Undec.Core.Holant.Diagram.OrderedGadgetStrand
public import Undec.Core.Holant.Diagram.OrderedGadgetRotation
public import Undec.Core.Holant.Diagram.OrderedGadgetJuxtapositionPlanarity
public import Undec.Core.Holant.Diagram.OrderedGadgetAdjacentPairPlanarity
public import Undec.Core.Holant.Source.PairGlueTwoCycleGenus
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Matrix values of ordered binary gadgets

Two ordered boundary ports determine a matrix: the first is its row and the
second its column. The identity strand is the identity matrix. Gluing the
following port of one gadget to the initial port of another gives matrix
multiplication, with the remaining boundary order fixed as row then column.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.OrderedGadget

universe u

variable {R : Type u} {domainCardinality : ℕ}

/-- The matrix read from the two ordered ports of an open gadget. -/
def binaryMatrix [CommSemiring R]
    (gadget : OrderedGadget R domainCardinality 2) :
    Matrix (Domain domainCardinality) (Domain domainCardinality) R :=
  fun row column => gadget.evaluate ![row, column]

@[simp]
theorem binaryMatrix_apply [CommSemiring R]
    (gadget : OrderedGadget R domainCardinality 2)
    (row column : Domain domainCardinality) :
    gadget.binaryMatrix row column =
      gadget.evaluate ![row, column] := rfl

/-- The two-port identity wire is the identity matrix for every finite
domain, including the empty domain. -/
theorem binaryMatrix_strand [CommSemiring R] :
    (strand R domainCardinality).binaryMatrix = 1 := by
  ext row column
  simp [binaryMatrix, evaluate_strand, Matrix.one_apply]

/-- On two ports, one cyclic boundary rotation transposes the matrix. -/
theorem binaryMatrix_rotateExternal [CommSemiring R]
    (gadget : OrderedGadget R domainCardinality 2) :
    gadget.rotateExternal.binaryMatrix =
      Matrix.transpose gadget.binaryMatrix := by
  ext row column
  rw [binaryMatrix_apply, evaluate_rotateExternal]
  change gadget.evaluate (![row, column] ∘ finRotate 2) =
    gadget.evaluate ![column, row]
  congr 1
  funext port
  have hport : port = 0 ∨ port = 1 := by
    have hvalue : port.val = 0 ∨ port.val = 1 := by omega
    rcases hvalue with hzero | hone
    · exact Or.inl (Fin.ext hzero)
    · exact Or.inr (Fin.ext hone)
  rcases hport with rfl | rfl <;> rfl

/-- Series composition glues the following port of the first gadget to the
initial port of the second. The other two ports remain in that order. -/
def series
    (first second : OrderedGadget R domainCardinality 2) :
    OrderedGadget R domainCardinality 2 :=
  (first.juxtapose second).closePair (1 : Fin 4) (2 : Fin 4)
    (by decide)

/-- The open tensor of a series composite is contraction over its single
internal wire. -/
theorem evaluate_series [CommSemiring R]
    (first second : OrderedGadget R domainCardinality 2)
    (row column : Domain domainCardinality) :
    (first.series second).evaluate ![row, column] =
      ∑ middle : Domain domainCardinality,
        first.evaluate ![row, middle] *
          second.evaluate ![middle, column] := by
  unfold series
  rw [evaluate_closePair]
  unfold HalfEdge.contractBoundaryPair
  apply Finset.sum_congr rfl
  intro middle _
  have hzero :
      Encoding.FinRemoval.removeTwoEquivOfDistinct
          (1 : Fin 4) (2 : Fin 4) (by decide)
          ⟨(0 : Fin 4), by decide⟩ = (0 : Fin 2) := by
    decide
  have hone :
      Encoding.FinRemoval.removeTwoEquivOfDistinct
          (1 : Fin 4) (2 : Fin 4) (by decide)
          ⟨(3 : Fin 4), by decide⟩ = (1 : Fin 2) := by
    decide
  rw [evaluate_juxtapose]
  congr 1
  · congr 1
    funext port
    have hport : port = 0 ∨ port = 1 := by
      have hvalue : port.val = 0 ∨ port.val = 1 := by omega
      rcases hvalue with hzero | hone
      · exact Or.inl (Fin.ext hzero)
      · exact Or.inr (Fin.ext hone)
    rcases hport with rfl | rfl <;>
      simp [HalfEdge.extendBoundaryAssignment, hzero]
  · congr 1
    funext port
    have hport : port = 0 ∨ port = 1 := by
      have hvalue : port.val = 0 ∨ port.val = 1 := by omega
      rcases hvalue with hzero | hone
      · exact Or.inl (Fin.ext hzero)
      · exact Or.inr (Fin.ext hone)
    rcases hport with rfl | rfl <;>
      simp [HalfEdge.extendBoundaryAssignment, hone]

/-- Ordered series composition becomes ordinary matrix multiplication. -/
theorem binaryMatrix_series [CommSemiring R]
    (first second : OrderedGadget R domainCardinality 2) :
    (first.series second).binaryMatrix =
      first.binaryMatrix * second.binaryMatrix := by
  ext row column
  simp only [binaryMatrix_apply, evaluate_series, Matrix.mul_apply]

/-- Series composition with the strand on the left preserves every matrix
entry. -/
theorem binaryMatrix_strand_series [CommSemiring R]
    (gadget : OrderedGadget R domainCardinality 2) :
    ((strand R domainCardinality).series gadget).binaryMatrix =
      gadget.binaryMatrix := by
  rw [binaryMatrix_series, binaryMatrix_strand, one_mul]

/-- Series composition with the strand on the right preserves every matrix
entry. -/
theorem binaryMatrix_series_strand [CommSemiring R]
    (gadget : OrderedGadget R domainCardinality 2) :
    (gadget.series (strand R domainCardinality)).binaryMatrix =
      gadget.binaryMatrix := by
  rw [binaryMatrix_series, binaryMatrix_strand, mul_one]

/-- Series composition is associative at the level of evaluated binary
tensors, even though its numeric shape need not be definitionally the same. -/
theorem binaryMatrix_series_assoc [CommSemiring R]
    (first second third : OrderedGadget R domainCardinality 2) :
    ((first.series second).series third).binaryMatrix =
      (first.series (second.series third)).binaryMatrix := by
  simp only [binaryMatrix_series, Matrix.mul_assoc]

/-- Reversing the two external ports reverses the order of a series product
at the level of its evaluated matrix. -/
theorem binaryMatrix_rotateExternal_series [CommSemiring R]
    (first second : OrderedGadget R domainCardinality 2) :
    (first.series second).rotateExternal.binaryMatrix =
      ((second.rotateExternal).series
        (first.rotateExternal)).binaryMatrix := by
  rw [binaryMatrix_rotateExternal, binaryMatrix_series,
    Matrix.transpose_mul, binaryMatrix_series,
    binaryMatrix_rotateExternal, binaryMatrix_rotateExternal]

/-- Closing both ports of a binary gadget is exactly its matrix trace. -/
theorem evaluate_closePair_eq_trace [CommSemiring R]
    (gadget : OrderedGadget R domainCardinality 2) :
    (gadget.closePair 0 1 (by decide)).evaluate
        (Fin.elim0 : Fin 0 → Domain domainCardinality) =
      Matrix.trace gadget.binaryMatrix := by
  rw [evaluate_closePair]
  unfold HalfEdge.contractBoundaryPair Matrix.trace
  apply Finset.sum_congr rfl
  intro value _
  change gadget.evaluate _ = gadget.evaluate ![value, value]
  congr 1
  funext port
  have hport : port = 0 ∨ port = 1 := by
    have hvalue : port.val = 0 ∨ port.val = 1 := by omega
    rcases hvalue with hzero | hone
    · exact Or.inl (Fin.ext hzero)
    · exact Or.inr (Fin.ext hone)
  rcases hport with rfl | rfl <;> simp

/-- Closing the two ports of a componentwise outer-plane binary gadget
preserves componentwise planarity. The boundary vertex is exactly the
two-dart cycle suppressed by the source theorem. -/
theorem closePair_binary_isComponentwiseOuterPlane
    (gadget : OrderedGadget R domainCardinality 2)
    (hplanar : gadget.IsComponentwiseOuterPlane) :
    (gadget.closePair 0 1 (by decide)).IsComponentwiseOuterPlane := by
  have hfirst :
      gadget.codePort (0 : Fin 2) =
        Fin.cast gadget.boundaryCount_eq.symm 0 := by
    apply Fin.ext
    have hval := gadget.boundaryEquiv_val (gadget.codePort (0 : Fin 2))
    have hinv : gadget.boundaryEquiv (gadget.codePort 0) = 0 :=
      gadget.boundaryEquiv.apply_symm_apply 0
    rw [hinv] at hval
    simpa using hval.symm
  have hsecond :
      gadget.codePort (1 : Fin 2) =
        Fin.cast gadget.boundaryCount_eq.symm 1 := by
    apply Fin.ext
    have hval := gadget.boundaryEquiv_val (gadget.codePort (1 : Fin 2))
    have hinv : gadget.boundaryEquiv (gadget.codePort 1) = 1 :=
      gadget.boundaryEquiv.apply_symm_apply 1
    rw [hinv] at hval
    simpa using hval.symm
  have hcycle :=
    Source.ShapeCode.boundaryTwo_isDisplayedTwoCycle
      gadget.shape gadget.wellFormed gadget.boundaryCount_eq
  rw [← hfirst, ← hsecond] at hcycle
  exact Source.ShapeCode.gluePair_isPlanar_of_twoCycle
    gadget.shape gadget.wellFormed
    (gadget.codePort 0) (gadget.codePort 1)
    (gadget.codePort_ne (by decide)) hcycle hplanar

/-- Gluing the middle adjacent ports of a four-port outer-plane gadget
preserves componentwise planarity. -/
theorem closePair_adjacentFour_isComponentwiseOuterPlane
    (gadget : OrderedGadget R domainCardinality 4)
    (hplanar : gadget.IsComponentwiseOuterPlane) :
    (gadget.closePair 1 2 (by decide)).IsComponentwiseOuterPlane := by
  exact gadget.closePair_adjacent_isComponentwiseOuterPlane
    1 2 0 (by decide) (by decide) (by decide)
    (by decide) (by decide) hplanar

/-- Series composition of two componentwise outer-plane binary gadgets
is componentwise outer-plane. -/
theorem series_isComponentwiseOuterPlane
    (first second : OrderedGadget R domainCardinality 2)
    (hfirst : first.IsComponentwiseOuterPlane)
    (hsecond : second.IsComponentwiseOuterPlane) :
    (first.series second).IsComponentwiseOuterPlane := by
  exact closePair_adjacentFour_isComponentwiseOuterPlane
    (first.juxtapose second)
    (juxtapose_isComponentwiseOuterPlane first second hfirst hsecond)

/-- The closed value of a two-factor series chain is invariant under cyclic
exchange of its factors. -/
theorem evaluate_closePair_series_comm [CommSemiring R]
    (first second : OrderedGadget R domainCardinality 2) :
    ((first.series second).closePair 0 1 (by decide)).evaluate
        (Fin.elim0 : Fin 0 → Domain domainCardinality) =
      ((second.series first).closePair 0 1 (by decide)).evaluate
        (Fin.elim0 : Fin 0 → Domain domainCardinality) := by
  rw [evaluate_closePair_eq_trace, evaluate_closePair_eq_trace,
    binaryMatrix_series, binaryMatrix_series]
  exact Matrix.trace_mul_comm first.binaryMatrix second.binaryMatrix

/-- A series composite has no more structural table entries than the two
factors together, with three entries consumed by the glued pair. -/
theorem itemCount_series_add_three_le
    (first second : OrderedGadget R domainCardinality 2) :
    (first.series second).itemCount + 3 ≤
      first.itemCount + second.itemCount := by
  change ((first.juxtapose second).closePair 1 2
    (by decide)).itemCount + 3 ≤ _
  simpa [itemCount_juxtapose] using
    (first.juxtapose second).itemCount_closePair_add_three_le
      (1 : Fin 4) (2 : Fin 4) (by decide)

end Undec.Core.Holant.Diagram.OrderedGadget
