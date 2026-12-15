module

public import Undec.Core.Holant.Diagram.OrderedGadgetVerticalOperator

/-!
# Interchange of horizontal and vertical gadget composition

An assignment to a combined boundary is uniquely a pair of assignments to
its two ordered blocks. Reindexing the vertical contraction by this pair
separates the finite sum into a product of two sums.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.OrderedGadget

universe u

variable {R : Type u} {domainCardinality : ℕ}

/-- Split and rejoin a finite assignment at an ordered boundary cut. -/
private def assignmentAppendEquiv (firstWidth secondWidth : ℕ) :
    ((Fin firstWidth → Domain domainCardinality) ×
      (Fin secondWidth → Domain domainCardinality)) ≃
      (Fin (firstWidth + secondWidth) → Domain domainCardinality) where
  toFun parts := Fin.append parts.1 parts.2
  invFun assignment :=
    (assignment ∘ Fin.castAdd secondWidth,
      assignment ∘ Fin.natAdd firstWidth)
  left_inv := by
    rintro ⟨first, second⟩
    apply Prod.ext
    · funext index
      simp
    · funext index
      simp
  right_inv := by
    intro assignment
    exact Fin.append_castAdd_natAdd

/-- Horizontal juxtaposition commutes with vertical composition at the
operator level, with the two widths kept as separate ordered blocks. -/
theorem operatorMatrix_horizontal_vertical_interchange [CommSemiring R]
    {firstWidth secondWidth : ℕ}
    (firstTop secondTop : OrderedGadget R domainCardinality
      (firstWidth + firstWidth))
    (firstBottom secondBottom : OrderedGadget R domainCardinality
      (secondWidth + secondWidth))
    (row column : Fin (firstWidth + secondWidth) →
      Domain domainCardinality) :
    ((firstTop.horizontalJuxtapose firstBottom).verticalCompose
      (secondTop.horizontalJuxtapose secondBottom)).operatorMatrix row column =
    ((firstTop.verticalCompose secondTop).horizontalJuxtapose
      (firstBottom.verticalCompose secondBottom)).operatorMatrix row column := by
  let rowFirst := row ∘ Fin.castAdd secondWidth
  let rowSecond := row ∘ Fin.natAdd firstWidth
  let columnFirst := column ∘ Fin.castAdd secondWidth
  let columnSecond := column ∘ Fin.natAdd firstWidth
  let reindex :
      ((Fin firstWidth → Domain domainCardinality) ×
        (Fin secondWidth → Domain domainCardinality)) ≃
        (Fin (firstWidth + secondWidth) → Domain domainCardinality) :=
    assignmentAppendEquiv firstWidth secondWidth
  rw [operatorMatrix_verticalCompose, Matrix.mul_apply]
  rw [operatorMatrix_horizontalJuxtapose,
    operatorMatrix_verticalCompose, Matrix.mul_apply,
    operatorMatrix_verticalCompose, Matrix.mul_apply]
  calc
    (∑ middle : Fin (firstWidth + secondWidth) → Domain domainCardinality,
      (secondTop.horizontalJuxtapose secondBottom).operatorMatrix row middle *
        (firstTop.horizontalJuxtapose firstBottom).operatorMatrix middle column) =
      ∑ parts :
        (Fin firstWidth → Domain domainCardinality) ×
          (Fin secondWidth → Domain domainCardinality),
        (secondTop.operatorMatrix rowFirst parts.1 *
          firstTop.operatorMatrix parts.1 columnFirst) *
        (secondBottom.operatorMatrix rowSecond parts.2 *
          firstBottom.operatorMatrix parts.2 columnSecond) := by
      apply Fintype.sum_equiv reindex.symm
      intro middle
      simp only [operatorMatrix_horizontalJuxtapose]
      change _ =
        (secondTop.operatorMatrix rowFirst
            (middle ∘ Fin.castAdd secondWidth) *
          firstTop.operatorMatrix
            (middle ∘ Fin.castAdd secondWidth) columnFirst) *
        (secondBottom.operatorMatrix rowSecond
            (middle ∘ Fin.natAdd firstWidth) *
          firstBottom.operatorMatrix
            (middle ∘ Fin.natAdd firstWidth) columnSecond)
      ring
    _ =
      (∑ middleFirst : Fin firstWidth → Domain domainCardinality,
        secondTop.operatorMatrix rowFirst middleFirst *
          firstTop.operatorMatrix middleFirst columnFirst) *
      (∑ middleSecond : Fin secondWidth → Domain domainCardinality,
        secondBottom.operatorMatrix rowSecond middleSecond *
          firstBottom.operatorMatrix middleSecond columnSecond) := by
      rw [Fintype.sum_prod_type, Fintype.sum_mul_sum]

/-- The interchange law holds for the entire evaluated tensors, since the
operator reading is injective. -/
theorem evaluate_horizontal_vertical_interchange [CommSemiring R]
    {firstWidth secondWidth : ℕ}
    (firstTop secondTop : OrderedGadget R domainCardinality
      (firstWidth + firstWidth))
    (firstBottom secondBottom : OrderedGadget R domainCardinality
      (secondWidth + secondWidth)) :
    ((firstTop.horizontalJuxtapose firstBottom).verticalCompose
      (secondTop.horizontalJuxtapose secondBottom)).evaluate =
    ((firstTop.verticalCompose secondTop).horizontalJuxtapose
      (firstBottom.verticalCompose secondBottom)).evaluate := by
  apply (operatorMatrix_eq_iff_evaluate_eq _ _).mp
  ext row column
  exact operatorMatrix_horizontal_vertical_interchange
    firstTop secondTop firstBottom secondBottom row column

end Undec.Core.Holant.Diagram.OrderedGadget
