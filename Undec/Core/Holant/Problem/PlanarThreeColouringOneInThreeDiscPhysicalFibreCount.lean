module

public import Undec.Core.Holant.Problem.PlanarThreeColouringOneInThreeDiscVertexBlocks

/-!
# Physical host and cell fibres of one ordered clause disc

The previous vertex-block equivalence identifies every proper
colouring of the official output with a surviving-host table and an
eleven-vertex cell table satisfying every actual paired edge. This
module slices that physical predicate by the host table. It obtains
an unconditional sum of cell-fibre sizes, then applies the checked
open-cell zero-or-one count under an explicit fibre identification.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open Undec.Core.Holant.Diagram
open scoped BigOperators Classical

variable {code : MapCode}
    (presentation : MapOrderedShapePresentation code)
    (hplane : code.IsPlane)
    (clause : Fin presentation.vertexCount)
    (hdegree : presentation.arity clause = 3)

/-- Actual cell vertex-colour tables over one fixed survivor table,
tested against the complete physical output pairing. -/
def OneInThreeDiscPhysicalCellFibre
    (hostColour : Fin (presentation.vertexCount - 1) → Fin 3) :=
  {cellColour : Fin 11 → Fin 3 //
    ClosedShapeVertexEdgesProper
      (insertOneInThreeClauseDisc
        presentation hplane clause hdegree)
      (insertOneInThreeClauseDisc_sizes
        presentation hplane clause hdegree).2.2
      ((oneInThreeDiscVertexBlockEquiv
        presentation hplane clause hdegree).symm
        (hostColour, cellColour))}

/-- Split one proper two-block output table by its actual surviving
host colours. This equivalence does not classify or drop edges. -/
noncomputable def oneInThreeDiscPhysicalBlocksSigmaEquiv :
    OneInThreeDiscPhysicalBlocks
      presentation hplane clause hdegree ≃
      Σ hostColour : Fin (presentation.vertexCount - 1) → Fin 3,
        OneInThreeDiscPhysicalCellFibre
          presentation hplane clause hdegree hostColour where
  toFun block := ⟨block.1.1, ⟨block.1.2, block.2⟩⟩
  invFun pair := ⟨(pair.1, pair.2.1), pair.2.2⟩
  left_inv block := by cases block; rfl
  right_inv pair := by cases pair with | mk host cell => cases cell; rfl

/-- Unconditional exact count of official output colourings as a sum
over physical cell fibres. Every host and cell colour is counted
once; the full output edge predicate remains in the fibre. -/
theorem oneInThreeDisc_count_eq_sum_physicalFibres
    (hpositive : ∀ vertex, 0 < presentation.arity vertex) :
    planarThreeColouringCount
        (oneInThreeClauseDiscInputOfPositiveArity
          presentation hplane clause hdegree hpositive) =
      ∑ hostColour : Fin (presentation.vertexCount - 1) → Fin 3,
        Nat.card (OneInThreeDiscPhysicalCellFibre
          presentation hplane clause hdegree hostColour) := by
  classical
  rw [planarThreeColouringCount_eq_card]
  change Nat.card (OneInThreeDiscOutputColouring
    presentation hplane clause hdegree hpositive) = _
  calc
    Nat.card (OneInThreeDiscOutputColouring
        presentation hplane clause hdegree hpositive) =
      Nat.card (OneInThreeDiscPhysicalBlocks
        presentation hplane clause hdegree) :=
      Nat.card_congr (oneInThreeDiscOutputVertexBlocksEquiv
        presentation hplane clause hdegree hpositive)
    _ = Nat.card (Σ hostColour : Fin (presentation.vertexCount - 1) → Fin 3,
        OneInThreeDiscPhysicalCellFibre
          presentation hplane clause hdegree hostColour) :=
      Nat.card_congr (oneInThreeDiscPhysicalBlocksSigmaEquiv
        presentation hplane clause hdegree)
    _ = ∑ hostColour : Fin (presentation.vertexCount - 1) → Fin 3,
          Nat.card (OneInThreeDiscPhysicalCellFibre
            presentation hplane clause hdegree hostColour) := by
      haveI (hostColour : Fin (presentation.vertexCount - 1) → Fin 3) :
          Finite (OneInThreeDiscPhysicalCellFibre
            presentation hplane clause hdegree hostColour) :=
        Finite.of_injective Subtype.val Subtype.val_injective
      exact Nat.card_sigma

/-- Factor-one one-in-three count for the actual official output,
provided each physical eleven-vertex cell fibre is identified with
the full framed open-cell fibre at the three independent boundary
colours. This is the precise remaining geometric colouring obligation. -/
theorem oneInThreeDisc_count_eq_sum_oneInThree_of_physicalFibre
    (hpositive : ∀ vertex, 0 < presentation.arity vertex)
    (frame : (Fin (presentation.vertexCount - 1) → Fin 3) →
      Equiv.Perm (Fin 3))
    (hostBits : (Fin (presentation.vertexCount - 1) → Fin 3) →
      Fin 3 → Bool)
    (hfibre : ∀ hostColour,
      OneInThreeDiscPhysicalCellFibre
        presentation hplane clause hdegree hostColour ≃
      OneInThreeOpenFramedColouring (frame hostColour)
        (fun port => hostBits hostColour port.rev)) :
    planarThreeColouringCount
        (oneInThreeClauseDiscInputOfPositiveArity
          presentation hplane clause hdegree hpositive) =
      ∑ hostColour : Fin (presentation.vertexCount - 1) → Fin 3,
        if OneInThree (hostBits hostColour 0)
            (hostBits hostColour 1) (hostBits hostColour 2)
          then 1 else 0 := by
  rw [oneInThreeDisc_count_eq_sum_physicalFibres
    presentation hplane clause hdegree hpositive]
  apply Finset.sum_congr rfl
  intro hostColour _
  rw [Nat.card_congr (hfibre hostColour)]
  exact oneInThreeOpenFramedColouring_card_reversed
    (frame hostColour) (hostBits hostColour)

end Undec.Core.Holant.Problem
