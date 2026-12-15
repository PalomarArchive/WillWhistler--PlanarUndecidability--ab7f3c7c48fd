module

public import Undec.Core.Holant.Source.PermutationRankedEdgeRemainingCarrier
public import Undec.Core.Holant.Source.FiniteRelationIndexedRankedEdges
public import Undec.Core.Holant.Source.PermutationNonloopEdgeContractionStep

/-!
# State invariant for contracting a finite selected edge family

The static data name only actual paired edges. A prefix state remembers
the current survivor system, the exact original-dart carrier, the
processed vertex relation, and the full certified contraction trace.
This module constructs the empty prefix; the following module advances
it by one rank-certified non-loop edge.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

open Permutation
open scoped Classical

universe u v w

variable {edge : Type v} {vertex : Type w}

/-- Literal physical edges chosen for a rooted contraction. Each edge
has one child vertex and one rank-decreasing parent vertex. -/
structure IndexedContractionData
    (before : FiniteContractionState.{u})
    (edge : Type v) (vertex : Type w) where
  start : edge → before.carrier
  finish : edge → before.carrier
  signedInjective : Function.Injective (signedEdgeDart start finish)
  child : edge → vertex
  parent : edge → vertex
  childInjective : Function.Injective child
  rank : vertex → ℕ
  rankDescent : ∀ chosen, rank (parent chosen) < rank (child chosen)
  label : before.carrier → vertex
  startLabel : ∀ chosen, label (start chosen) = child chosen
  finishLabel : ∀ chosen, label (finish chosen) = parent chosen
  paired : ∀ chosen, before.system.right (start chosen) = finish chosen
  rightInvolutive : Function.Involutive before.system.right
  initialClasses : ∀ first second,
    before.system.left.SameCycle first second ↔
      label first = label second
  edgeCountBound : Nat.card edge ≤ before.edgeCount

/-- A generated path using zero processed edges is equality of vertex
labels. -/
theorem eqvGen_processedIndexedEdgeStep_empty_iff_eq
    (child parent : edge → vertex) (first second : vertex) :
    Relation.EqvGen
      (ProcessedIndexedEdgeStep (∅ : Finset edge) child parent)
      first second ↔ first = second := by
  constructor
  · intro h
    induction h with
    | rel first second hstep =>
        obtain ⟨_, hmem, _⟩ := hstep
        simp at hmem
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · intro h
    subst second
    exact Relation.EqvGen.refl _

variable [Fintype edge] [DecidableEq edge]

/-- The exact invariant carried through the ranked edge-contraction
trace. `origin` retains numeric original darts, including untouched
edges and original boundary flags. -/
structure IndexedContractionPrefix
    (before : FiniteContractionState.{u})
    (data : IndexedContractionData before edge vertex)
    (processed : Finset edge) where
  state : FiniteContractionState.{u}
  origin : state.carrier ≃
    RemainingEdgeDart data.start data.finish processed
  trace : Relation.ReflTransGen FiniteContractionState.ContractsTo
    before state
  classes : ∀ first second : state.carrier,
    state.system.left.SameCycle first second ↔
      Relation.EqvGen
        (ProcessedIndexedEdgeStep processed data.child data.parent)
        (data.label (origin first).val)
        (data.label (origin second).val)
  rightCommutes : ∀ point : state.carrier,
    (origin (state.system.right point)).val =
      before.system.right (origin point).val
  rightInvolutive : Function.Involutive state.system.right
  edgeCount : state.edgeCount + processed.card = before.edgeCount

namespace IndexedContractionPrefix

/-- The initial system is the empty contraction prefix. -/
noncomputable def empty
    (before : FiniteContractionState.{u})
    (data : IndexedContractionData before edge vertex) :
    IndexedContractionPrefix before data ∅ where
  state := before
  origin := emptyRemainingEdgeDartEquiv data.start data.finish
  trace := Relation.ReflTransGen.refl
  classes := by
    intro first second
    change before.system.left.SameCycle first second ↔
      Relation.EqvGen
        (ProcessedIndexedEdgeStep (∅ : Finset edge)
          data.child data.parent)
        (data.label first) (data.label second)
    exact (data.initialClasses first second).trans
      (eqvGen_processedIndexedEdgeStep_empty_iff_eq
        data.child data.parent (data.label first) (data.label second)).symm
  rightCommutes := by intro point; rfl
  rightInvolutive := data.rightInvolutive
  edgeCount := by simp

end IndexedContractionPrefix
end Undec.Core.Holant.Source
