module

public import Undec.Core.Holant.Diagram.OrderedGadgetOperator
public import Undec.Core.Holant.Diagram.OrderedGadgetJuxtapositionPlanarity

/-!
# Horizontal juxtaposition of operator gadgets

The boundary order of two side-by-side operators is columns of the first,
columns of the second, rows of the second in reverse order, then rows of
the first in reverse order. Starting with two contiguous gadget boundaries,
we half-turn the first, juxtapose, then rotate the result to this order.
All steps are cyclic boundary rotations or disjoint union, so they preserve
componentwise planarity.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.OrderedGadget

universe u

variable {R : Type u} {domainCardinality : ℕ}

/-- Transport only the type-level port count across a natural-number
equality. The underlying code, signatures and ordered numeric boundary
are unchanged. -/
def castPortCount {m n : ℕ} (hcount : m = n)
    (gadget : OrderedGadget R domainCardinality m) :
    OrderedGadget R domainCardinality n := by
  cases hcount
  exact gadget

@[simp]
theorem castPortCount_itemCount {m n : ℕ} (hcount : m = n)
    (gadget : OrderedGadget R domainCardinality m) :
    (gadget.castPortCount hcount).itemCount = gadget.itemCount := by
  cases hcount
  rfl

theorem castPortCount_isComponentwiseOuterPlane {m n : ℕ}
    (hcount : m = n)
    (gadget : OrderedGadget R domainCardinality m)
    (hplanar : gadget.IsComponentwiseOuterPlane) :
    (gadget.castPortCount hcount).IsComponentwiseOuterPlane := by
  cases hcount
  exact hplanar

/-- Transporting a port count reindexes only the typed input assignment. -/
theorem evaluate_castPortCount [CommSemiring R] {m n : ℕ}
    (hcount : m = n)
    (gadget : OrderedGadget R domainCardinality m)
    (assignment : Fin n → Domain domainCardinality) :
    (gadget.castPortCount hcount).evaluate assignment =
      gadget.evaluate (assignment ∘ Fin.cast hcount) := by
  cases hcount
  rfl

/-- Place two operator gadgets side by side with the full boundary order
`first columns, second columns, second reversed rows, first reversed rows`.
The final cast only reassociates the equal port counts. -/
def horizontalJuxtapose {firstWidth secondWidth : ℕ}
    (first : OrderedGadget R domainCardinality
      (firstWidth + firstWidth))
    (second : OrderedGadget R domainCardinality
      (secondWidth + secondWidth)) :
    OrderedGadget R domainCardinality
      ((firstWidth + secondWidth) + (firstWidth + secondWidth)) :=
  (((first.rotateExternalN firstWidth).juxtapose second).rotateExternalN
      (firstWidth + secondWidth + secondWidth)).castPortCount
        (by omega)

/-- Horizontal juxtaposition preserves componentwise outer-planarity. -/
theorem horizontalJuxtapose_isComponentwiseOuterPlane
    {firstWidth secondWidth : ℕ}
    (first : OrderedGadget R domainCardinality
      (firstWidth + firstWidth))
    (second : OrderedGadget R domainCardinality
      (secondWidth + secondWidth))
    (hfirst : first.IsComponentwiseOuterPlane)
    (hsecond : second.IsComponentwiseOuterPlane) :
    (first.horizontalJuxtapose second).IsComponentwiseOuterPlane := by
  unfold horizontalJuxtapose
  apply castPortCount_isComponentwiseOuterPlane
  apply rotateExternalN_isComponentwiseOuterPlane
  exact juxtapose_isComponentwiseOuterPlane
    _ _ (rotateExternalN_isComponentwiseOuterPlane _ first hfirst) hsecond

/-- Horizontal juxtaposition adds the structural table sizes exactly. -/
theorem itemCount_horizontalJuxtapose
    {firstWidth secondWidth : ℕ}
    (first : OrderedGadget R domainCardinality
      (firstWidth + firstWidth))
    (second : OrderedGadget R domainCardinality
      (secondWidth + secondWidth)) :
    (first.horizontalJuxtapose second).itemCount =
      first.itemCount + second.itemCount := by
  unfold horizontalJuxtapose
  rw [castPortCount_itemCount, itemCount_rotateExternalN,
    itemCount_juxtapose, itemCount_rotateExternalN]

/-- Under the final cyclic shift, a port of the second operator moves to
the middle block beginning after the first operator's columns. -/
private theorem horizontalSecond_value
    (firstWidth secondWidth : ℕ)
    (hcount :
      (firstWidth + firstWidth) + (secondWidth + secondWidth) =
        (firstWidth + secondWidth) +
          (firstWidth + secondWidth))
    (assignment :
      Fin ((firstWidth + secondWidth) +
        (firstWidth + secondWidth)) → Domain domainCardinality)
    (index : Fin (secondWidth + secondWidth)) :
    rotateAssignmentN
        (firstWidth + secondWidth + secondWidth)
        (assignment ∘ Fin.cast hcount)
        (Fin.natAdd (firstWidth + firstWidth) index) =
      assignment
        ⟨firstWidth + index.val,
          by have := index.isLt; omega⟩ := by
  haveI : NeZero ((firstWidth + firstWidth) +
      (secondWidth + secondWidth)) :=
    ⟨by have := index.isLt; omega⟩
  rw [rotateAssignmentN_apply]
  apply congrArg assignment
  apply Fin.ext
  simp only [Fin.val_cast, Fin.val_add, Fin.val_natAdd,
    Fin.val_ofNat]
  rw [Nat.add_mod_mod]
  have hsum : firstWidth + firstWidth + index.val +
      (firstWidth + secondWidth + secondWidth) =
      ((firstWidth + firstWidth) +
        (secondWidth + secondWidth)) +
        (firstWidth + index.val) := by omega
  rw [hsum, Nat.add_mod_left]
  apply Nat.mod_eq_of_lt
  have := index.isLt
  omega

/-- The first factor's column block lands at the start of the combined
operator boundary after its half-turn and the final cyclic shift. -/
private theorem horizontalFirst_column_value
    (firstWidth secondWidth : ℕ)
    (hcount :
      (firstWidth + firstWidth) + (secondWidth + secondWidth) =
        (firstWidth + secondWidth) +
          (firstWidth + secondWidth))
    (assignment :
      Fin ((firstWidth + secondWidth) +
        (firstWidth + secondWidth)) → Domain domainCardinality)
    (index : Fin firstWidth) :
    rotateAssignmentN firstWidth
        ((rotateAssignmentN
          (firstWidth + secondWidth + secondWidth)
          (assignment ∘ Fin.cast hcount)) ∘
          Fin.castAdd (secondWidth + secondWidth))
        (Fin.castAdd firstWidth index) =
      assignment
        (Fin.castAdd (firstWidth + secondWidth)
          (Fin.castAdd secondWidth index)) := by
  haveI : NeZero (firstWidth + firstWidth) :=
    ⟨by have := index.isLt; omega⟩
  haveI : NeZero ((firstWidth + firstWidth) +
      (secondWidth + secondWidth)) :=
    ⟨by have := index.isLt; omega⟩
  rw [rotateAssignmentN_apply]
  change rotateAssignmentN
      (firstWidth + secondWidth + secondWidth)
      (assignment ∘ Fin.cast hcount)
      (Fin.castAdd (secondWidth + secondWidth)
        ((Fin.castAdd firstWidth index) +
          Fin.ofNat (firstWidth + firstWidth) firstWidth)) = _
  rw [rotateAssignmentN_apply]
  apply congrArg assignment
  apply Fin.ext
  simp only [Fin.val_cast, Fin.val_add, Fin.val_castAdd,
    Fin.val_ofNat]
  have hw : firstWidth < firstWidth + firstWidth := by
    have := index.isLt
    omega
  rw [Nat.mod_eq_of_lt hw]
  have hinner : index.val + firstWidth <
      firstWidth + firstWidth := by
    have := index.isLt
    omega
  rw [Nat.mod_eq_of_lt hinner, Nat.add_mod_mod]
  have hsum : index.val + firstWidth +
      (firstWidth + secondWidth + secondWidth) =
      ((firstWidth + firstWidth) +
        (secondWidth + secondWidth)) + index.val := by omega
  rw [hsum, Nat.add_mod_left]
  apply Nat.mod_eq_of_lt
  have := index.isLt
  omega

/-- The first factor's reversed row block lands at the end of the
combined operator boundary. -/
private theorem horizontalFirst_row_value
    (firstWidth secondWidth : ℕ)
    (hcount :
      (firstWidth + firstWidth) + (secondWidth + secondWidth) =
        (firstWidth + secondWidth) +
          (firstWidth + secondWidth))
    (assignment :
      Fin ((firstWidth + secondWidth) +
        (firstWidth + secondWidth)) → Domain domainCardinality)
    (index : Fin firstWidth) :
    rotateAssignmentN firstWidth
        ((rotateAssignmentN
          (firstWidth + secondWidth + secondWidth)
          (assignment ∘ Fin.cast hcount)) ∘
          Fin.castAdd (secondWidth + secondWidth))
        (Fin.natAdd firstWidth (Fin.revPerm index)) =
      assignment
        (Fin.natAdd (firstWidth + secondWidth)
          (Fin.revPerm (Fin.castAdd secondWidth index))) := by
  haveI : NeZero (firstWidth + firstWidth) :=
    ⟨by have := index.isLt; omega⟩
  haveI : NeZero ((firstWidth + firstWidth) +
      (secondWidth + secondWidth)) :=
    ⟨by have := index.isLt; omega⟩
  rw [rotateAssignmentN_apply]
  change rotateAssignmentN
      (firstWidth + secondWidth + secondWidth)
      (assignment ∘ Fin.cast hcount)
      (Fin.castAdd (secondWidth + secondWidth)
        ((Fin.natAdd firstWidth (Fin.revPerm index)) +
          Fin.ofNat (firstWidth + firstWidth) firstWidth)) = _
  rw [rotateAssignmentN_apply]
  apply congrArg assignment
  apply Fin.ext
  simp only [Fin.val_cast, Fin.val_add, Fin.val_castAdd,
    Fin.val_natAdd, Fin.val_ofNat]
  have hw : firstWidth < firstWidth + firstWidth := by
    have := index.isLt
    omega
  rw [Nat.mod_eq_of_lt hw]
  have hsum : firstWidth + (Fin.revPerm index).val + firstWidth =
      (firstWidth + firstWidth) +
        (Fin.revPerm index).val := by omega
  rw [hsum, Nat.add_mod_left]
  have hrevlt : (Fin.revPerm index).val < firstWidth :=
    (Fin.revPerm index).isLt
  have hrevlt2 : (Fin.revPerm index).val <
      firstWidth + firstWidth := by omega
  rw [Nat.mod_eq_of_lt hrevlt2, Nat.add_mod_mod]
  have hcomm : (Fin.revPerm index).val +
      (firstWidth + secondWidth + secondWidth) =
      firstWidth + secondWidth + secondWidth +
        (Fin.revPerm index).val := by omega
  rw [hcomm]
  have houter : firstWidth + secondWidth + secondWidth +
      (Fin.revPerm index).val <
      (firstWidth + firstWidth) +
        (secondWidth + secondWidth) := by omega
  rw [Nat.mod_eq_of_lt houter]
  have hrev : (Fin.revPerm index).val =
      firstWidth - (index.val + 1) := Fin.val_rev index
  have hglobal :
      (Fin.revPerm (Fin.castAdd secondWidth index)).val =
        firstWidth + secondWidth - (index.val + 1) := by
    change (Fin.castAdd secondWidth index).rev.val = _
    simpa only [Fin.val_castAdd] using
      (Fin.val_rev (Fin.castAdd secondWidth index))
  have := index.isLt
  omega

/-- The second factor reads its columns and reversed rows from the middle
two blocks of the combined operator assignment. -/
theorem horizontalSecond_assignment
    (firstWidth secondWidth : ℕ)
    (hcount :
      (firstWidth + firstWidth) + (secondWidth + secondWidth) =
        (firstWidth + secondWidth) +
          (firstWidth + secondWidth))
    (row column : Fin (firstWidth + secondWidth) →
      Domain domainCardinality) :
    (rotateAssignmentN
        (firstWidth + secondWidth + secondWidth)
        (operatorAssignment (firstWidth + secondWidth)
          row column ∘ Fin.cast hcount)) ∘
        Fin.natAdd (firstWidth + firstWidth) =
      operatorAssignment secondWidth
        (row ∘ Fin.natAdd firstWidth)
        (column ∘ Fin.natAdd firstWidth) := by
  funext boundary
  refine Fin.addCases (fun index => ?_) (fun index => ?_) boundary
  · rw [Function.comp_apply,
      horizontalSecond_value firstWidth secondWidth hcount]
    have htarget :
        (⟨firstWidth +
          (Fin.castAdd secondWidth index).val,
          by have := (Fin.castAdd secondWidth index).isLt; omega⟩ :
            Fin ((firstWidth + secondWidth) +
              (firstWidth + secondWidth))) =
          Fin.castAdd (firstWidth + secondWidth)
            (Fin.natAdd firstWidth index) := by
      apply Fin.ext
      rfl
    rw [htarget, operatorAssignment_column,
      operatorAssignment_column]
    rfl
  · rw [Function.comp_apply,
      horizontalSecond_value firstWidth secondWidth hcount]
    have htarget :
        (⟨firstWidth +
          (Fin.natAdd secondWidth index).val,
          by have := (Fin.natAdd secondWidth index).isLt
             omega⟩ :
            Fin ((firstWidth + secondWidth) +
              (firstWidth + secondWidth))) =
          Fin.natAdd (firstWidth + secondWidth)
            (Fin.revPerm
              (Fin.natAdd firstWidth (Fin.revPerm index))) := by
      apply Fin.ext
      simp only [Fin.val_natAdd]
      have hrev : (Fin.revPerm index).val =
          secondWidth - (index.val + 1) := Fin.val_rev index
      have hglobal :
          (Fin.revPerm
            (Fin.natAdd firstWidth (Fin.revPerm index))).val =
            firstWidth + secondWidth -
              (firstWidth + (Fin.revPerm index).val + 1) := by
        change (Fin.natAdd firstWidth (Fin.revPerm index)).rev.val = _
        simpa only [Fin.val_natAdd] using
          (Fin.val_rev
            (Fin.natAdd firstWidth (Fin.revPerm index)))
      have := index.isLt
      omega
    rw [htarget]
    have hrevrev :
        Fin.revPerm (Fin.revPerm index) = index := by
      change index.rev.rev = index
      exact Fin.rev_rev index
    simpa only [Function.comp_apply, hrevrev] using
      (operatorAssignment_row (firstWidth + secondWidth)
        row column
        (Fin.natAdd firstWidth (Fin.revPerm index))).trans
        (operatorAssignment_row secondWidth
          (row ∘ Fin.natAdd firstWidth)
          (column ∘ Fin.natAdd firstWidth)
          (Fin.revPerm index)).symm

/-- The first factor reads its columns from the initial block and its
reversed rows from the final block of the combined operator boundary. -/
theorem horizontalFirst_assignment
    (firstWidth secondWidth : ℕ)
    (hcount :
      (firstWidth + firstWidth) + (secondWidth + secondWidth) =
        (firstWidth + secondWidth) +
          (firstWidth + secondWidth))
    (row column : Fin (firstWidth + secondWidth) →
      Domain domainCardinality) :
    rotateAssignmentN firstWidth
        ((rotateAssignmentN
          (firstWidth + secondWidth + secondWidth)
          (operatorAssignment (firstWidth + secondWidth)
            row column ∘ Fin.cast hcount)) ∘
          Fin.castAdd (secondWidth + secondWidth)) =
      operatorAssignment firstWidth
        (row ∘ Fin.castAdd secondWidth)
        (column ∘ Fin.castAdd secondWidth) := by
  funext boundary
  refine Fin.addCases (fun index => ?_) (fun index => ?_) boundary
  · rw [horizontalFirst_column_value
      firstWidth secondWidth hcount,
      operatorAssignment_column,
      operatorAssignment_column]
    rfl
  · have hrevrev :
        Fin.revPerm (Fin.revPerm index) = index := by
      change index.rev.rev = index
      exact Fin.rev_rev index
    have h := horizontalFirst_row_value
      firstWidth secondWidth hcount
      (operatorAssignment (firstWidth + secondWidth) row column)
      (Fin.revPerm index)
    rw [hrevrev] at h
    rw [h]
    simpa only [Function.comp_apply, hrevrev] using
      (operatorAssignment_row (firstWidth + secondWidth)
        row column (Fin.castAdd secondWidth (Fin.revPerm index))).trans
        (operatorAssignment_row firstWidth
          (row ∘ Fin.castAdd secondWidth)
          (column ∘ Fin.castAdd secondWidth)
          (Fin.revPerm index)).symm

/-- Horizontal juxtaposition evaluates as the tensor product of the two
operator matrices, with each factor's row and column vectors restricted to
its own contiguous coordinate block. -/
theorem operatorMatrix_horizontalJuxtapose [CommSemiring R]
    {firstWidth secondWidth : ℕ}
    (first : OrderedGadget R domainCardinality
      (firstWidth + firstWidth))
    (second : OrderedGadget R domainCardinality
      (secondWidth + secondWidth))
    (row column : Fin (firstWidth + secondWidth) →
      Domain domainCardinality) :
    (first.horizontalJuxtapose second).operatorMatrix row column =
      first.operatorMatrix
          (row ∘ Fin.castAdd secondWidth)
          (column ∘ Fin.castAdd secondWidth) *
        second.operatorMatrix
          (row ∘ Fin.natAdd firstWidth)
          (column ∘ Fin.natAdd firstWidth) := by
  simp only [operatorMatrix_apply]
  unfold horizontalJuxtapose
  rw [evaluate_castPortCount, evaluate_rotateExternalN,
    evaluate_juxtapose, evaluate_rotateExternalN]
  rw [horizontalFirst_assignment,
    horizontalSecond_assignment]

end Undec.Core.Holant.Diagram.OrderedGadget
