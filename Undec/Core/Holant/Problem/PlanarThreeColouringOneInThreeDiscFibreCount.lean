module

public import Undec.Core.Holant.Problem.PlanarThreeColouringOneInThreeOpenFramedCount
public import Undec.Core.Holant.Problem.PlanarThreeColouringOneInThreeClauseDiscConnected
public import Mathlib.Data.Fintype.BigOperators

/-!
# One-disc factor-one colouring count

The actual output is the connected planar map produced by ordered
degree-three clause-disc substitution. A host restriction and a
physical-colouring fibre equivalence are explicit resources: the
deleted host clause ports and the open cell's independent boundary
colours must be accounted for by the eventual geometry proof. Given
that equivalence, the checked 40-flag open-cell theorem turns each
host fibre into the one-in-three indicator with no extra factor.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open scoped BigOperators Classical

theorem planarThreeColouringCount_eq_card
    (input : PlanarPottsInput) :
    planarThreeColouringCount input =
      Nat.card {colour : Fin input.val.dartCount → Fin 3 //
        ProperThreeColouring input.val colour} := by
  classical
  rw [Nat.card_eq_fintype_card]
  simp [planarThreeColouringCount, Fintype.card_subtype]

/-- Actual proper colourings of the substituted official map. -/
def OneInThreeDiscOutputColouring
    {code : MapCode}
    (presentation : MapOrderedShapePresentation code)
    (hplane : code.IsPlane)
    (clause : Fin presentation.vertexCount)
    (hdegree : presentation.arity clause = 3)
    (hpositive : ∀ vertex, 0 < presentation.arity vertex) :=
  {colour : Fin (oneInThreeClauseDiscInputOfPositiveArity
      presentation hplane clause hdegree hpositive).val.dartCount → Fin 3 //
    ProperThreeColouring
      (oneInThreeClauseDiscInputOfPositiveArity
        presentation hplane clause hdegree hpositive).val colour}

/-- Exact one-clause sum over a supplied set of host states. The
`fibre` hypothesis must be proved from physical substitution for a
chosen host restriction: it identifies *all* proper output colourings
above one host state with the full framed open-cell fibre. This
theorem neither assumes a free common boundary vertex nor suppresses
an extension multiplier. -/
theorem oneInThreeDisc_count_eq_sum_of_fibre
    {code : MapCode}
    (presentation : MapOrderedShapePresentation code)
    (hplane : code.IsPlane)
    (clause : Fin presentation.vertexCount)
    (hdegree : presentation.arity clause = 3)
    (hpositive : ∀ vertex, 0 < presentation.arity vertex)
    (HostState : Type) [Fintype HostState]
    (restrict : OneInThreeDiscOutputColouring
      presentation hplane clause hdegree hpositive → HostState)
    (frame : HostState → Equiv.Perm (Fin 3))
    (hostBits : HostState → Fin 3 → Bool)
    (fibre : ∀ state : HostState,
      {output : OneInThreeDiscOutputColouring
        presentation hplane clause hdegree hpositive //
          restrict output = state} ≃
        OneInThreeOpenFramedColouring (frame state)
          (fun port => hostBits state port.rev)) :
    planarThreeColouringCount
        (oneInThreeClauseDiscInputOfPositiveArity
          presentation hplane clause hdegree hpositive) =
      ∑ state : HostState,
        if OneInThree (hostBits state 0)
            (hostBits state 1) (hostBits state 2) then 1 else 0 := by
  classical
  let output := oneInThreeClauseDiscInputOfPositiveArity
    presentation hplane clause hdegree hpositive
  change planarThreeColouringCount output = _
  rw [planarThreeColouringCount_eq_card]
  change Nat.card (OneInThreeDiscOutputColouring
    presentation hplane clause hdegree hpositive) = _
  calc
    Nat.card (OneInThreeDiscOutputColouring
        presentation hplane clause hdegree hpositive) =
      Nat.card (Σ state : HostState,
        {output : OneInThreeDiscOutputColouring
          presentation hplane clause hdegree hpositive //
            restrict output = state}) := by
      exact Nat.card_congr (Equiv.sigmaFiberEquiv restrict).symm
    _ = ∑ state : HostState,
          Nat.card {output : OneInThreeDiscOutputColouring
            presentation hplane clause hdegree hpositive //
              restrict output = state} := by
      haveI (state : HostState) :
          Finite {output : OneInThreeDiscOutputColouring
            presentation hplane clause hdegree hpositive //
              restrict output = state} :=
        letI : Finite (OneInThreeOpenFramedColouring
            (frame state) (fun port => hostBits state port.rev)) :=
          Finite.of_injective Subtype.val Subtype.val_injective
        Finite.of_equiv _ (fibre state).symm
      exact Nat.card_sigma
    _ = ∑ state : HostState,
          if OneInThree (hostBits state 0)
              (hostBits state 1) (hostBits state 2) then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro state _
      rw [Nat.card_congr (fibre state)]
      exact oneInThreeOpenFramedColouring_card_reversed
        (frame state) (hostBits state)

end Undec.Core.Holant.Problem
