module

public import Undec.Core.Holant.Diagram.OrderedGadgetVerticalBoundary
public import Mathlib.Data.Matrix.Mul

/-!
# Operator semantics of vertical composition

The explicit boundary coordinates turn the nested finite-sum contraction
into ordinary matrix multiplication in the column/reversed-row convention.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.OrderedGadget

universe u

variable {R : Type u} {domainCardinality : ℕ}

private theorem append_right_addNat {α : Type*} (size : ℕ)
    (first second : Fin size → α) (index : Fin size) :
    Fin.append first second (index.addNat size) = second index := by
  simpa only [Fin.natAdd_eq_addNat] using
    (Fin.append_right first second index)

/-- The four flat blocks of a restored vertical composition are precisely
the two boundary assignments of its factors. -/
private theorem flatVerticalAssignment_operator_blocks
    (width : ℕ)
    (row column middle : Fin width → Domain domainCardinality) :
    (fun index : Fin ((width + width) + (width + width)) =>
      flatVerticalAssignment width width
        (operatorAssignment width row column) middle
        (Fin.cast (by omega) index)) =
      Fin.append (operatorAssignment width middle column)
        (operatorAssignment width row middle) := by
  funext index
  refine Fin.addCases (fun half => ?_) (fun half => ?_) index
  · refine Fin.addCases (fun block => ?_) (fun block => ?_) half
    · simp [flatVerticalAssignment, operatorAssignment]
      change Fin.append column (row ∘ Fin.revPerm)
        (Fin.castAdd width block) = column block
      simp
    · simp [flatVerticalAssignment, operatorAssignment]
      rw [append_right_addNat]
      apply congrArg middle
      apply Fin.ext
      simp only [Fin.revPerm_apply, Fin.val_rev]
      omega
  · refine Fin.addCases (fun block => ?_) (fun block => ?_) half
    · simp [flatVerticalAssignment, operatorAssignment]
      simp only [dite_eq_right (show ¬ width + width + block.val < width by omega)]
      rw [append_right_addNat, Fin.append_left]
    · simp [flatVerticalAssignment, operatorAssignment]
      simp only [dite_eq_right (show ¬ width + width + (width + block.val) < width by omega)]
      rw [append_right_addNat, append_right_addNat]
      change Fin.append column (row ∘ Fin.revPerm)
        (block.addNat width) = row (Fin.revPerm block)
      rw [append_right_addNat]
      rfl

/-- Vertical composition is the usual sum over the shared operator index.
The first gadget is encountered before the second in the boundary order. -/
theorem evaluate_verticalCompose_operator [CommSemiring R]
    {width : ℕ}
    (first second : OrderedGadget R domainCardinality (width + width))
    (row column : Fin width → Domain domainCardinality) :
    (first.verticalCompose second).evaluate
        (operatorAssignment width row column) =
      ∑ middle : Fin width → Domain domainCardinality,
        first.evaluate (operatorAssignment width middle column) *
          second.evaluate (operatorAssignment width row middle) := by
  rw [evaluate_verticalCompose_eq_sum]
  apply Finset.sum_congr rfl
  intro middle _
  rw [expandVerticalAssignment_eq_flat, evaluate_castPortCount,
    evaluate_juxtapose]
  let assignment : Fin ((width + width) + (width + width)) →
      Domain domainCardinality :=
    fun index => flatVerticalAssignment width width
      (operatorAssignment width row column) middle
      (Fin.cast (by omega) index)
  have hassignment : assignment =
      Fin.append (operatorAssignment width middle column)
        (operatorAssignment width row middle) :=
    flatVerticalAssignment_operator_blocks width row column middle
  change first.evaluate (assignment ∘ Fin.castAdd (width + width)) *
      second.evaluate (assignment ∘ Fin.natAdd (width + width)) = _
  rw [hassignment]
  simp only [Function.comp_def, Fin.append_left, Fin.append_right]

/-- Nested planar gluing of ordered gadgets realizes matrix
multiplication at every finite width and over every finite domain. -/
theorem operatorMatrix_verticalCompose [CommSemiring R]
    {width : ℕ}
    (first second : OrderedGadget R domainCardinality (width + width)) :
    (first.verticalCompose second).operatorMatrix =
      second.operatorMatrix * first.operatorMatrix := by
  ext row column
  rw [Matrix.mul_apply, operatorMatrix_apply,
    evaluate_verticalCompose_operator]
  apply Finset.sum_congr rfl
  intro middle _
  simp only [operatorMatrix_apply]
  exact mul_comm _ _

/-- Vertical composition is associative at the tensor level. The three
concrete diagram codes need not be definitionally identical. -/
theorem evaluate_verticalCompose_assoc [CommSemiring R]
    {width : ℕ}
    (first second third :
      OrderedGadget R domainCardinality (width + width)) :
    ((first.verticalCompose second).verticalCompose third).evaluate =
      (first.verticalCompose (second.verticalCompose third)).evaluate := by
  apply (operatorMatrix_eq_iff_evaluate_eq _ _).mp
  simp only [operatorMatrix_verticalCompose, Matrix.mul_assoc]

end Undec.Core.Holant.Diagram.OrderedGadget
