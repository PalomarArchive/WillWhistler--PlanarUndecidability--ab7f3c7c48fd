module

public import Undec.Core.Holant.Source.PermutationNonloopEdgeContractionComponents
public import Undec.Core.Holant.Source.GeneratedComponentSum

/-!
# Contracting an isolated unary-to-unary edge

When both endpoint rotation cycles are singletons, the selected paired
edge is a whole connected component. Contracting it deletes that
component. The survivor system is literally the other summand.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.PermutationSystem

open Permutation

variable {α : Type*} [DecidableEq α]

/-- The two selected darts and all surviving darts form a disjoint
partition of the old carrier. -/
def isolatedPairSumEquiv
    (first second : α) (hdistinct : first ≠ second) :
    Bool ⊕ PairSurvivor first second ≃ α where
  toFun
    | .inl false => first
    | .inl true => second
    | .inr point => point.val
  invFun point :=
    if hfirst : point = first then .inl false
    else if hsecond : point = second then .inl true
    else .inr ⟨point, hfirst, hsecond⟩
  left_inv := by
    intro point
    rcases point with ⟨b⟩ | ⟨point⟩
    · cases b
      · simp
      · simp [hdistinct.symm]
    · simp [point.prop.1, point.prop.2]
  right_inv := by
    intro point
    by_cases hfirst : point = first
    · simp [hfirst]
    · by_cases hsecond : point = second
      · subst point
        simp [hdistinct.symm]
      · simp [hfirst, hsecond]

/-- One isolated edge as a two-dart rotation/pairing system. -/
def isolatedPairSystem : PermutationSystem Bool where
  left := 1
  right := Equiv.swap false true

/-- The isolated two-dart system has one generated component. -/
theorem isolatedPairSystem_componentCount :
    isolatedPairSystem.componentCount = 1 := by
  have hconnected (x y : Bool) : isolatedPairSystem.Connected x y := by
    cases x <;> cases y
    · exact Relation.EqvGen.refl _
    · exact isolatedPairSystem.connected_of_right_sameCycle
        ⟨1, by decide⟩
    · exact isolatedPairSystem.connected_of_right_sameCycle
        ⟨1, by decide⟩
    · exact Relation.EqvGen.refl _
  have hsub : Subsingleton isolatedPairSystem.ComponentQuotient := by
    constructor
    intro x y
    induction x using Quotient.inductionOn with
    | h x =>
      induction y using Quotient.inductionOn with
      | h y => exact Quotient.sound (hconnected x y)
  letI : Inhabited isolatedPairSystem.ComponentQuotient :=
    ⟨Quotient.mk _ false⟩
  letI : Unique isolatedPairSystem.ComponentQuotient :=
    { default := default, uniq := fun _ => Subsingleton.elim _ _ }
  exact Nat.card_unique

/-- Away from an isolated unary-to-unary edge, the contracted vertex
rotation is literally the original rotation. -/
theorem contractNonloopEdge_left_apply_val_of_isolated
    (system : PermutationSystem α)
    (first second : α) (hdistinct : first ≠ second)
    (hfirstFixed : system.left first = first)
    (hsecondFixed : system.left second = second)
    (point : PairSurvivor first second) :
    ((system.contractNonloopEdge first second hdistinct).left point).val =
      system.left point.val := by
  have hfirst : system.left point.val ≠ first := by
    intro heq
    exact point.prop.1
      (system.left.injective (heq.trans hfirstFixed.symm))
  have hsecond : system.left point.val ≠ second := by
    intro heq
    exact point.prop.2
      (system.left.injective (heq.trans hsecondFixed.symm))
  let joined := system.swapLeft (system.left first) (system.left second)
  have hjoined : joined.left point.val = system.left point.val := by
    simp [joined, swapLeft, hfirstFixed, hsecondFixed,
      Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne hfirst hsecond]
  change (erasePair joined.left first second hdistinct point).val = _
  have hjoinedFirst : joined.left point.val ≠ first := by
    rw [hjoined]
    exact hfirst
  have hjoinedSecond : joined.left point.val ≠ second := by
    rw [hjoined]
    exact hsecond
  rw [erasePair_apply_of_image_ne joined.left first second hdistinct
    point hjoinedFirst hjoinedSecond]
  exact hjoined

/-- The contracted edge pairing is the old pairing restricted to
surviving darts. -/
theorem contractNonloopEdge_right_apply_val
    (system : PermutationSystem α)
    (first second : α) (hdistinct : first ≠ second)
    (hpair : system.right first = second)
    (hinvolutive : Function.Involutive system.right)
    (point : PairSurvivor first second) :
    ((system.contractNonloopEdge first second hdistinct).right point).val =
      system.right point.val :=
  erasePair_paired_apply_val system.right first second hdistinct
    hpair hinvolutive point

/-- In the unary-to-unary case, the original permutation system is
isomorphic to one isolated paired component plus the contracted
survivor system. -/
def isolatedPairSumIsomorphism
    (system : PermutationSystem α)
    (first second : α) (hdistinct : first ≠ second)
    (hpair : system.right first = second)
    (hinvolutive : Function.Involutive system.right)
    (hfirstFixed : system.left first = first)
    (hsecondFixed : system.left second = second) :
    Isomorphism
      (isolatedPairSystem.sum
        (system.contractNonloopEdge first second hdistinct))
      system where
  pointEquiv := isolatedPairSumEquiv first second hdistinct
  left_commutes := by
    intro point
    rcases point with ⟨b⟩ | ⟨point⟩
    · cases b
      · simpa [sum, isolatedPairSystem, isolatedPairSumEquiv] using
          hfirstFixed.symm
      · simpa [sum, isolatedPairSystem, isolatedPairSumEquiv] using
          hsecondFixed.symm
    · exact contractNonloopEdge_left_apply_val_of_isolated system
        first second hdistinct hfirstFixed hsecondFixed point
  right_commutes := by
    intro point
    rcases point with ⟨b⟩ | ⟨point⟩
    · cases b
      · simpa [sum, isolatedPairSystem, isolatedPairSumEquiv] using
          hpair.symm
      · have hback : system.right second = first := by
          rw [← hpair]
          exact hinvolutive first
        simpa [sum, isolatedPairSystem, isolatedPairSumEquiv] using
          hback.symm
    · exact contractNonloopEdge_right_apply_val system
        first second hdistinct hpair hinvolutive point

variable [Fintype α]

/-- Contracting an isolated unary-to-unary edge deletes exactly one
generated connected component. -/
theorem componentCount_contractNonloopEdge_of_isolated
    (system : PermutationSystem α)
    (first second : α) (hdistinct : first ≠ second)
    (hpair : system.right first = second)
    (hinvolutive : Function.Involutive system.right)
    (hfirstFixed : system.left first = first)
    (hsecondFixed : system.left second = second) :
    (system.contractNonloopEdge first second hdistinct).componentCount + 1 =
      system.componentCount := by
  have hiso :=
    (isolatedPairSumIsomorphism system first second hdistinct hpair
      hinvolutive hfirstFixed hsecondFixed).componentCount_eq
  rw [componentCount_sum, isolatedPairSystem_componentCount] at hiso
  omega

end Undec.Core.Holant.Source.PermutationSystem
