module

public import Undec.Core.Holant.Source.PermutationIndexedContractionAdvance

/-!
# The exact next indexed contraction state

A rank-certified unprocessed edge is contracted, preserving the
original-dart carrier, generated vertex classes, pairing restriction,
Euler-safe trace, and paid edge count.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

open Permutation
open scoped Classical

universe u v w

variable {edge : Type v} {vertex : Type w}
variable [Fintype edge] [DecidableEq edge]
variable {before : FiniteContractionState.{u}}
variable {data : IndexedContractionData before edge vertex}
variable {processed : Finset edge}

namespace IndexedContractionPrefix

/-- Contract the next actual indexed edge. No independent non-loop or
positive-count certificate is required: both follow from the static
rank and source edge-count data. -/
noncomputable def advance
    (stage : IndexedContractionPrefix before data processed)
    (chosen : edge) (hnew : chosen ∉ processed)
    (hordered : ∀ previous ∈ processed,
      data.rank (data.child previous) ≤ data.rank (data.child chosen)) :
    IndexedContractionPrefix before data (insert chosen processed) := by
  letI := stage.state.finite
  letI := stage.state.decEq
  letI := before.finite
  letI := before.decEq
  let first := stage.selectedStart chosen hnew
  let second := stage.selectedFinish chosen hnew
  have hdistinct : first ≠ second :=
    stage.selectedStart_ne_finish chosen hnew
  have hpair : stage.state.system.right first = second :=
    stage.selected_paired chosen hnew
  have hseparate : ¬ stage.state.system.left.SameCycle first second :=
    stage.selected_nonloop chosen hnew hordered
  have hpositive : 0 < stage.state.edgeCount :=
    stage.edgeCount_pos_of_unprocessed chosen hnew
  let after := stage.state.contractNonloopEdgeState first second hdistinct
  let origin' := pairSurvivorRemainingEquivOfOrigin
    data.start data.finish data.signedInjective
    processed chosen hnew stage.origin
  have hstep : stage.state.ContractsTo after :=
    stage.state.contractsTo_contractNonloopEdgeState
      first second hdistinct hpair stage.rightInvolutive
      hseparate hpositive
  refine {
    state := after
    origin := origin'
    trace := stage.trace.trans (Relation.ReflTransGen.single hstep)
    classes := ?_
    rightCommutes := ?_
    rightInvolutive := ?_
    edgeCount := ?_
  }
  · intro left right
    change PairSurvivor first second at left right
    have hclass :=
      stage.state.system.contractNonloopEdge_sameCycle_iff_labelBridge
        (ProcessedIndexedEdgeStep processed data.child data.parent)
        (fun point => data.label (stage.origin point).val)
        stage.classes first second hdistinct hseparate left right
    have hfirstLabel : data.label (stage.origin first).val = data.child chosen := by
      rw [stage.selectedStart_origin, data.startLabel]
    have hsecondLabel : data.label (stage.origin second).val = data.parent chosen := by
      rw [stage.selectedFinish_origin, data.finishLabel]
    have hleftVal : (origin' left).val = (stage.origin left.val).val :=
      pairSurvivorRemainingEquivOfOrigin_val
        data.start data.finish data.signedInjective
        processed chosen hnew stage.origin left
    have hrightVal : (origin' right).val = (stage.origin right.val).val :=
      pairSurvivorRemainingEquivOfOrigin_val
        data.start data.finish data.signedInjective
        processed chosen hnew stage.origin right
    have hclass' :
        after.system.left.SameCycle left right ↔
          Relation.EqvGen
            (FiniteRelation.Bridge
              (ProcessedIndexedEdgeStep processed data.child data.parent)
              (data.child chosen) (data.parent chosen))
            (data.label (origin' left).val)
            (data.label (origin' right).val) := by
      change (stage.state.system.contractNonloopEdge first second
        hdistinct).left.SameCycle left right ↔ _
      simpa only [hfirstLabel, hsecondLabel,
        hleftVal, hrightVal] using hclass
    exact hclass'.trans
      (eqvGen_processedIndexedEdgeStep_insert_iff_bridge
        processed data.child data.parent chosen
        (data.label (origin' left).val)
        (data.label (origin' right).val)).symm
  · intro point
    change PairSurvivor first second at point
    have hback : stage.state.system.right second = first := by
      rw [← hpair]
      exact stage.rightInvolutive first
    have hfirstImage :
        stage.state.system.right point.val ≠ first := by
      intro heq
      have h := congrArg stage.state.system.right heq
      rw [stage.rightInvolutive point.val, hpair] at h
      exact point.prop.2 h
    have hsecondImage :
        stage.state.system.right point.val ≠ second := by
      intro heq
      have h := congrArg stage.state.system.right heq
      rw [stage.rightInvolutive point.val, hback] at h
      exact point.prop.1 h
    change (origin' (erasePair stage.state.system.right
      first second hdistinct point)).val =
        before.system.right (origin' point).val
    have hval (survivor : PairSurvivor first second) :
        (origin' survivor).val = (stage.origin survivor.val).val :=
      pairSurvivorRemainingEquivOfOrigin_val
        data.start data.finish data.signedInjective
        processed chosen hnew stage.origin survivor
    rw [hval, hval]
    rw [erasePair_apply_of_image_ne
      stage.state.system.right first second hdistinct
      point hfirstImage hsecondImage]
    exact stage.rightCommutes point.val
  · change Function.Involutive
        (erasePair stage.state.system.right first second hdistinct)
    exact PermutationSystem.erasePair_involutive_of_pair
      stage.state.system.right first second hdistinct
      hpair stage.rightInvolutive
  · change stage.state.edgeCount - 1 + (insert chosen processed).card =
      before.edgeCount
    rw [Finset.card_insert_of_notMem hnew]
    have hcount := stage.edgeCount
    omega

end IndexedContractionPrefix
end Undec.Core.Holant.Source
