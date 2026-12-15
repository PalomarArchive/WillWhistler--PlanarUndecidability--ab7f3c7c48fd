module

public import Undec.Core.Holant.Source.PermutationNonloopEdgeContractionSymmetry

/-!
# Euler measure along a certified finite contraction trace

Each step supplies the selected paired non-loop edge and an explicit
isomorphism from its survivor system to the next state. The trace
theorem accumulates the one-edge Euler equality across changes of
dart carrier and numbering. A concrete network cut must still
construct the trace and identify its terminal rotation system.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

universe u

/-- One finite rotation system and its claimed number of paired edges. -/
structure FiniteContractionState where
  carrier : Type u
  finite : Fintype carrier
  decEq : DecidableEq carrier
  system : PermutationSystem carrier
  edgeCount : ℕ

namespace FiniteContractionState

/-- Componentwise Euler measure of a finite rotation system. -/
noncomputable def eulerMeasure (state : FiniteContractionState) : ℤ := by
  letI := state.finite
  letI := state.decEq
  exact state.system.eulerPotential + state.edgeCount

/-- One certified contraction of a paired edge between distinct
vertex cycles. The next state can use any equivalent numbering of
the surviving darts. -/
def ContractsTo (before after : FiniteContractionState) : Prop := by
  letI := before.finite
  letI := before.decEq
  letI := after.finite
  letI := after.decEq
  exact ∃ (first second : before.carrier) (hdistinct : first ≠ second),
    before.system.right first = second ∧
    Function.Involutive before.system.right ∧
    ¬ before.system.left.SameCycle first second ∧
    ∃ _isomorphism : PermutationSystem.Isomorphism
      (before.system.contractNonloopEdge first second hdistinct)
      after.system,
    after.edgeCount + 1 = before.edgeCount

/-- A single certified contraction preserves the Euler measure. -/
theorem eulerMeasure_eq_of_contractsTo
    {before after : FiniteContractionState}
    (hstep : before.ContractsTo after) :
    before.eulerMeasure = after.eulerMeasure := by
  letI := before.finite
  letI := before.decEq
  letI := after.finite
  letI := after.decEq
  obtain ⟨first, second, hdistinct, hpair, hinvolutive,
    hseparate, hisomorphism, hedge⟩ := hstep
  have hmeasure := before.system.contractNonloopEdge_eulerMeasure
    first second hdistinct hpair hinvolutive hseparate
    before.edgeCount after.edgeCount hedge
  have hpotential := hisomorphism.eulerPotential_eq
  unfold eulerMeasure
  rw [← hpotential]
  exact hmeasure.symm

/-- Every finite sequence of certified non-loop contractions
preserves the exact componentwise Euler measure. -/
theorem eulerMeasure_eq_of_contractionTrace
    {before after : FiniteContractionState}
    (htrace : Relation.ReflTransGen ContractsTo before after) :
    before.eulerMeasure = after.eulerMeasure := by
  induction htrace with
  | refl => rfl
  | tail hab hbc ih =>
      exact ih.trans (eulerMeasure_eq_of_contractsTo hbc)

/-- The Euler-zero condition used for disconnected planar rotation
systems is invariant along a finite certified contraction trace. -/
theorem planarEuler_iff_of_contractionTrace
    {before after : FiniteContractionState}
    (htrace : Relation.ReflTransGen ContractsTo before after) :
    (before.eulerMeasure = 0) ↔ (after.eulerMeasure = 0) := by
  rw [eulerMeasure_eq_of_contractionTrace htrace]

end FiniteContractionState

end Undec.Core.Holant.Source
