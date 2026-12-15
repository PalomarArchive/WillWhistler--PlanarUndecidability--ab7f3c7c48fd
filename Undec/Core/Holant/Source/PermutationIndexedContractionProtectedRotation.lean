module

public import Undec.Core.Holant.Source.PermutationIndexedContractionTrace
public import Undec.Core.Holant.Source.PermutationNonloopEdgeSurvivorSuccessor

/-!
# Rotation preserved on a protected original vertex sector

An indexed edge-contraction trace never changes the pointwise rotation
on an original subset closed under the old rotation and disjoint from
every contracted edge end. This keeps actual original dart names,
rather than only rotation classes, through the finite ranked schedule.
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

/-- An untouched original sector is a union of old rotation cycles and
contains no chosen contraction dart. -/
structure IndexedContractionProtectedSector
    (before : FiniteContractionState.{u})
    (data : IndexedContractionData before edge vertex) where
  contains : before.carrier → Prop
  closed : ∀ point, contains point → contains (before.system.left point)
  start_disjoint : ∀ chosen, ¬ contains (data.start chosen)
  finish_disjoint : ∀ chosen, ¬ contains (data.finish chosen)

namespace IndexedContractionPrefix

/-- The exact original-name pointwise rotation comparison carried by a
contraction prefix. -/
def PreservesProtectedRotation
    {processed : Finset edge}
    (stage : IndexedContractionPrefix before data processed)
    (sector : IndexedContractionProtectedSector before data) : Prop :=
  ∀ point : stage.state.carrier,
    sector.contains (stage.origin point).val →
      (stage.origin (stage.state.system.left point)).val =
        before.system.left (stage.origin point).val

omit [Fintype edge] [DecidableEq edge] in
theorem preservesProtectedRotation_cast
    {first second : Finset edge} (h : first = second)
    (stage : IndexedContractionPrefix before data first)
    (sector : IndexedContractionProtectedSector before data)
    (hstage : stage.PreservesProtectedRotation sector) :
    (h ▸ stage).PreservesProtectedRotation sector := by
  cases h
  exact hstage

omit [Fintype edge] [DecidableEq edge] in
theorem empty_preservesProtectedRotation
    (sector : IndexedContractionProtectedSector before data) :
    (IndexedContractionPrefix.empty before data).PreservesProtectedRotation
      sector := by
  intro point _
  rfl

theorem advance_preservesProtectedRotation
    {processed : Finset edge}
    (stage : IndexedContractionPrefix before data processed)
    (sector : IndexedContractionProtectedSector before data)
    (hstage : stage.PreservesProtectedRotation sector)
    (chosen : edge) (hnew : chosen ∉ processed)
    (hordered : ∀ previous ∈ processed,
      data.rank (data.child previous) ≤ data.rank (data.child chosen)) :
    (stage.advance chosen hnew hordered).PreservesProtectedRotation
      sector := by
  letI := stage.state.finite
  letI := stage.state.decEq
  let first := stage.selectedStart chosen hnew
  let second := stage.selectedFinish chosen hnew
  have hdistinct := stage.selectedStart_ne_finish chosen hnew
  intro point hprotected
  change PairSurvivor first second at point
  have horigin (survivor : PairSurvivor first second) :
      ((stage.advance chosen hnew hordered).origin survivor).val =
        (stage.origin survivor.val).val := by
    exact pairSurvivorRemainingEquivOfOrigin_val
      data.start data.finish data.signedInjective processed chosen hnew
      stage.origin survivor
  have hprotectedOld : sector.contains (stage.origin point.val).val := by
    rw [← horigin]
    exact hprotected
  have hold := hstage point.val hprotectedOld
  have hprotectedNext :
      sector.contains (stage.origin (stage.state.system.left point.val)).val := by
    rw [hold]
    exact sector.closed _ hprotectedOld
  have hfirst : stage.state.system.left point.val ≠ first := by
    intro heq
    have hname := congrArg (fun current : stage.state.carrier =>
      (stage.origin current).val) heq
    rw [stage.selectedStart_origin] at hname
    exact sector.start_disjoint chosen (hname ▸ hprotectedNext)
  have hsecond : stage.state.system.left point.val ≠ second := by
    intro heq
    have hname := congrArg (fun current : stage.state.carrier =>
      (stage.origin current).val) heq
    rw [stage.selectedFinish_origin] at hname
    exact sector.finish_disjoint chosen (hname ▸ hprotectedNext)
  have hsuccessor := stage.state.system
    |>.contractNonloopEdge_left_apply_val_of_successor_survives
      first second hdistinct point hfirst hsecond
  change ((stage.advance chosen hnew hordered).origin
      ((stage.state.system.contractNonloopEdge first second hdistinct).left
        point)).val =
    before.system.left
      ((stage.advance chosen hnew hordered).origin point).val
  rw [horigin, horigin]
  rw [hsuccessor]
  exact hold

theorem runScheduleAux_preservesProtectedRotation
    (sector : IndexedContractionProtectedSector before data) :
    (remaining consumed : List edge) →
    (hsplit : data.contractionSchedule = consumed ++ remaining) →
    (stage : IndexedContractionPrefix before data consumed.toFinset) →
    stage.PreservesProtectedRotation sector →
    (runScheduleAux data remaining consumed hsplit stage).PreservesProtectedRotation
      sector
  | [], consumed, hsplit, stage, hstage => by
      have hset : consumed.toFinset = (Finset.univ : Finset edge) := by
        ext selected
        constructor
        · intro _
          exact Finset.mem_univ _
        · intro _
          have hmem := data.contractionSchedule_mem selected
          rw [hsplit] at hmem
          simpa using hmem
      exact preservesProtectedRotation_cast hset stage sector hstage
  | chosen :: remaining, consumed, hsplit, stage, hstage => by
      have hprefix := rankOrderedEdgeSchedule_prefix
        Finset.univ (fun selected => data.rank (data.child selected))
        consumed remaining chosen hsplit
      let hnext := stage.advance chosen hprefix.1 hprefix.2
      have hnextRotation : hnext.PreservesProtectedRotation sector :=
        stage.advance_preservesProtectedRotation
          sector hstage chosen hprefix.1 hprefix.2
      have hprocess :
          (consumed ++ [chosen]).toFinset =
            insert chosen consumed.toFinset := by
        ext point
        simp only [List.mem_toFinset, List.mem_append,
          List.mem_singleton, Finset.mem_insert]
        tauto
      let hnext' : IndexedContractionPrefix before data
          (consumed ++ [chosen]).toFinset :=
        hprocess.symm ▸ hnext
      have hnextRotation' : hnext'.PreservesProtectedRotation sector :=
        preservesProtectedRotation_cast hprocess.symm hnext sector hnextRotation
      have hsplit' :
          data.contractionSchedule =
            (consumed ++ [chosen]) ++ remaining := by
        simpa only [List.append_assoc, List.singleton_append] using hsplit
      exact runScheduleAux_preservesProtectedRotation sector remaining
        (consumed ++ [chosen]) hsplit' hnext' hnextRotation'

/-- The full ranked contraction schedule retains the original
pointwise rotation on every protected sector. -/
theorem runAll_preservesProtectedRotation
    (sector : IndexedContractionProtectedSector before data) :
    (runAll before data).PreservesProtectedRotation sector := by
  have hsplit : data.contractionSchedule =
      ([] : List edge) ++ data.contractionSchedule := by simp
  exact runScheduleAux_preservesProtectedRotation sector
    data.contractionSchedule [] hsplit
    (IndexedContractionPrefix.empty before data)
    (empty_preservesProtectedRotation sector)

end IndexedContractionPrefix

end Undec.Core.Holant.Source
