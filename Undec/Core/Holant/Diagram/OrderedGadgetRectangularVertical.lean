module

public import Undec.Core.Holant.Diagram.OrderedGadgetRectangularOperator
public import Undec.Core.Holant.Diagram.OrderedGadgetMiddleFoldBoundary
public import Undec.Core.Holant.Diagram.OrderedGadgetMiddleFoldFullPlanarity
public import Mathlib.Data.Matrix.Mul

/-!
# Vertical composition at unequal boundary widths

Juxtaposing an `a → b` gadget and a `b → c` gadget gives ordered blocks
`a input, b reversed output, b input, c reversed output`. The middle
fold joins the two `b` blocks and leaves an `a → c` gadget. The matrix
law below identifies this planar gluing with rectangular multiplication.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.OrderedGadget

universe u

variable {R : Type u} {domainCardinality : ℕ}

/-- Compose rectangular gadgets by closing their common interface from
the middle outwards. -/
def rectangularVerticalCompose {a b c : ℕ}
    (first : OrderedGadget R domainCardinality (a + b))
    (second : OrderedGadget R domainCardinality (b + c)) :
    OrderedGadget R domainCardinality (a + c) :=
  middleFold a c b
    ((first.juxtapose second).castPortCount (by omega))

/-- Each joined port pair removes at least three structural items. -/
theorem itemCount_rectangularVerticalCompose_add_three_mul_le
    {a b c : ℕ}
    (first : OrderedGadget R domainCardinality (a + b))
    (second : OrderedGadget R domainCardinality (b + c)) :
    (first.rectangularVerticalCompose second).itemCount + 3 * b ≤
      first.itemCount + second.itemCount := by
  unfold rectangularVerticalCompose
  have h := itemCount_middleFold_add_three_mul_le a c b
    ((first.juxtapose second).castPortCount (by omega))
  simpa only [castPortCount_itemCount, itemCount_juxtapose] using h

/-- Vertical composition remains componentwise outer-plane for any three
boundary widths, including all zero-width cases. -/
theorem rectangularVerticalCompose_isComponentwiseOuterPlane
    {a b c : ℕ}
    (first : OrderedGadget R domainCardinality (a + b))
    (second : OrderedGadget R domainCardinality (b + c))
    (hfirst : first.IsComponentwiseOuterPlane)
    (hsecond : second.IsComponentwiseOuterPlane) :
    (first.rectangularVerticalCompose second).IsComponentwiseOuterPlane := by
  unfold rectangularVerticalCompose
  apply middleFold_isComponentwiseOuterPlane_all
  apply castPortCount_isComponentwiseOuterPlane
  exact juxtapose_isComponentwiseOuterPlane
    first second hfirst hsecond

/-- The four explicit blocks restored by the middle fold are the two
rectangular operator assignments. -/
private theorem flatMiddleAssignment_rectangularOperator_blocks
    (a b c : ℕ)
    (row : Fin c → Domain domainCardinality)
    (column : Fin a → Domain domainCardinality)
    (middle : Fin b → Domain domainCardinality) :
    (fun index : Fin ((a + b) + (b + c)) =>
      flatMiddleAssignment a c b
        (rectangularOperatorAssignment a c row column) middle
        (Fin.cast (by omega) index)) =
      Fin.append
        (rectangularOperatorAssignment a b middle column)
        (rectangularOperatorAssignment b c row middle) := by
  funext index
  refine Fin.addCases (fun first => ?_) (fun second => ?_) index
  · refine Fin.addCases (fun input => ?_) (fun output => ?_) first
    · simp [flatMiddleAssignment, rectangularOperatorAssignment]
      change Fin.append column (row ∘ Fin.revPerm)
        (Fin.castAdd c input) = column input
      simp
    · simp [flatMiddleAssignment, rectangularOperatorAssignment]
      apply congrArg middle
      apply Fin.ext
      simp only [Fin.val_rev]
      omega
  · refine Fin.addCases (fun input => ?_) (fun output => ?_) second
    · simp [flatMiddleAssignment, rectangularOperatorAssignment]
      intro h
      omega
    · simp [flatMiddleAssignment, rectangularOperatorAssignment]
      simp only [dite_eq_right (show ¬ a + b + (b + output.val) < a by omega)]
      have hidx :
          (⟨a + b + (b + output.val) - (b + b), by omega⟩ :
            Fin (a + c)) =
            Fin.natAdd a output := by
        apply Fin.ext
        simp only [Fin.val_natAdd]
        omega
      rw [hidx, Fin.append_right]
      rfl

/-- Rectangular vertical composition sums over exactly the shared
boundary assignment. -/
theorem evaluate_rectangularVerticalCompose_operator [CommSemiring R]
    {a b c : ℕ}
    (first : OrderedGadget R domainCardinality (a + b))
    (second : OrderedGadget R domainCardinality (b + c))
    (row : Fin c → Domain domainCardinality)
    (column : Fin a → Domain domainCardinality) :
    (first.rectangularVerticalCompose second).evaluate
        (rectangularOperatorAssignment a c row column) =
      ∑ middle : Fin b → Domain domainCardinality,
        first.evaluate
            (rectangularOperatorAssignment a b middle column) *
          second.evaluate
            (rectangularOperatorAssignment b c row middle) := by
  rw [rectangularVerticalCompose, evaluate_middleFold_eq_sum]
  apply Finset.sum_congr rfl
  intro middle _
  rw [expandMiddleAssignment_eq_flat, evaluate_castPortCount,
    evaluate_juxtapose]
  let assignment : Fin ((a + b) + (b + c)) →
      Domain domainCardinality :=
    fun index => flatMiddleAssignment a c b
      (rectangularOperatorAssignment a c row column) middle
      (Fin.cast (by omega) index)
  have hassignment : assignment =
      Fin.append
        (rectangularOperatorAssignment a b middle column)
        (rectangularOperatorAssignment b c row middle) :=
    flatMiddleAssignment_rectangularOperator_blocks a b c row column middle
  change first.evaluate (assignment ∘ Fin.castAdd (b + c)) *
      second.evaluate (assignment ∘ Fin.natAdd (a + b)) = _
  rw [hassignment]
  simp only [Function.comp_def, Fin.append_left, Fin.append_right]

/-- Planar vertical gluing is rectangular matrix multiplication. -/
theorem rectangularOperatorMatrix_rectangularVerticalCompose [CommSemiring R]
    {a b c : ℕ}
    (first : OrderedGadget R domainCardinality (a + b))
    (second : OrderedGadget R domainCardinality (b + c)) :
    (first.rectangularVerticalCompose second).rectangularOperatorMatrix =
      second.rectangularOperatorMatrix *
        first.rectangularOperatorMatrix := by
  ext row column
  rw [Matrix.mul_apply, rectangularOperatorMatrix_apply,
    evaluate_rectangularVerticalCompose_operator]
  apply Finset.sum_congr rfl
  intro middle _
  simp only [rectangularOperatorMatrix_apply]
  exact mul_comm _ _

/-- Associativity holds at the complete boundary-tensor level. -/
theorem evaluate_rectangularVerticalCompose_assoc [CommSemiring R]
    {a b c e : ℕ}
    (first : OrderedGadget R domainCardinality (a + b))
    (second : OrderedGadget R domainCardinality (b + c))
    (third : OrderedGadget R domainCardinality (c + e)) :
    ((first.rectangularVerticalCompose second).rectangularVerticalCompose
        third).evaluate =
      (first.rectangularVerticalCompose
        (second.rectangularVerticalCompose third)).evaluate := by
  apply (rectangularOperatorMatrix_eq_iff_evaluate_eq _ _).mp
  simp only [rectangularOperatorMatrix_rectangularVerticalCompose,
    Matrix.mul_assoc]

end Undec.Core.Holant.Diagram.OrderedGadget
