module

public import Undec.Core.Holant.Source.PermutationNonloopEdgeContractionTrace

/-!
# The canonical target of one non-loop contraction

The finite trace relation permits arbitrary survivor renumberings. For a
single selected edge, the first target is simply the actual paired-dart
survivor system with its edge count decreased by one. This constructor
keeps the non-loop and pairing hypotheses visible to callers.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.FiniteContractionState

open Permutation

universe u

/-- The immediate survivor state of one displayed edge. -/
noncomputable def contractNonloopEdgeState
    (before : FiniteContractionState.{u})
    (first second : before.carrier) (hdistinct : first ≠ second) :
    FiniteContractionState.{u} := by
  letI := before.finite
  letI := before.decEq
  exact {
    carrier := PairSurvivor first second
    finite := inferInstance
    decEq := inferInstance
    system := before.system.contractNonloopEdge first second hdistinct
    edgeCount := before.edgeCount - 1
  }

/-- The direct paired-dart deletion is a certified trace step whenever
the selected edge connects different vertex cycles. -/
theorem contractsTo_contractNonloopEdgeState
    (before : FiniteContractionState.{u})
    (first second : before.carrier) (hdistinct : first ≠ second)
    (hpair : before.system.right first = second)
    (hinvolutive : Function.Involutive before.system.right)
    (hseparate : ¬ before.system.left.SameCycle first second)
    (hpositive : 0 < before.edgeCount) :
    before.ContractsTo
      (before.contractNonloopEdgeState first second hdistinct) := by
  letI := before.finite
  letI := before.decEq
  refine ⟨first, second, hdistinct, hpair, hinvolutive, hseparate, ?_, ?_⟩
  · exact {
      pointEquiv := Equiv.refl _
      left_commutes := by intro point; rfl
      right_commutes := by intro point; rfl
    }
  · exact Nat.sub_add_cancel hpositive

end Undec.Core.Holant.Source.FiniteContractionState
