module

public import Undec.Core.Holant.Problem.PlanarPottsClosedShapeVertexColours
public import Undec.Core.Holant.Problem.PlanarThreeColouringOneInThreeDiscFibreCount
public import Undec.Core.Holant.Problem.PlanarThreeColouringOneInThreeClauseDiscConnected
public import Undec.Core.Holant.Diagram.CodeOrientedSubstitutionArity

/-!
# Physical vertex-colour blocks of one clause-disc substitution

The inserted closed shape has an initial block of surviving host
vertices and a final block of eleven cell vertices. Every one of
these vertices has a port. Thus all proper output colourings can be
viewed as two vertex-colour tables, with physical pairing inequalities
still to be classified into host, cell, and three cross-edge cases.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open Undec.Core.Holant.Diagram

variable {code : MapCode}
    (presentation : MapOrderedShapePresentation code)
    (hplane : code.IsPlane)
    (clause : Fin presentation.vertexCount)
    (hdegree : presentation.arity clause = 3)

private theorem discInterface
    (hdegree : presentation.arity clause = 3) :
    oneInThreeClauseOpenShape.boundaryCount =
      presentation.toShapeCode.arity clause := by
  change 3 = presentation.arity clause
  exact hdegree.symm

/-- The output has exactly the survivor and eleven-cell vertex blocks. -/
theorem oneInThreeDisc_vertexCount :
    (insertOneInThreeClauseDisc
      presentation hplane clause hdegree).vertexCount =
      (presentation.vertexCount - 1) + 11 := by
  exact presentation.toShapeCode.substituteReversedBoundary_vertexCount
    (presentation.toShapeCode_wellFormed hplane.1) clause
    oneInThreeClauseOpenShape oneInThreeClauseOpenShape_wellFormed
    (discInterface presentation clause hdegree)

/-- Positive arity survives the physical disc replacement. This is
the resource needed to recover every output vertex colour from its
actual flag colours. -/
theorem oneInThreeDisc_positive
    (hpositive : ∀ vertex, 0 < presentation.arity vertex) :
    ∀ vertex : Fin (insertOneInThreeClauseDisc
        presentation hplane clause hdegree).vertexCount,
      0 < (insertOneInThreeClauseDisc
        presentation hplane clause hdegree).arity vertex := by
  intro vertex
  let shape := insertOneInThreeClauseDisc
    presentation hplane clause hdegree
  let raw : Fin ((presentation.vertexCount - 1) + 11) :=
    Fin.cast (oneInThreeDisc_vertexCount
      presentation hplane clause hdegree) vertex
  have hvertex : vertex = Fin.cast
      (oneInThreeDisc_vertexCount
        presentation hplane clause hdegree).symm raw := by
    simp [raw]
  rw [hvertex]
  induction raw using Fin.addCases with
  | left survivor =>
      have harity :=
        presentation.toShapeCode.substituteReversedBoundary_arity_survivor
          (presentation.toShapeCode_wellFormed hplane.1) clause
          oneInThreeClauseOpenShape oneInThreeClauseOpenShape_wellFormed
          (discInterface presentation clause hdegree) survivor
      change shape.arity
        (Fin.cast (oneInThreeDisc_vertexCount
          presentation hplane clause hdegree).symm
          (Fin.castAdd 11 survivor)) = _ at harity
      rw [harity]
      exact hpositive _
  | right cellVertex =>
      have harity :=
        presentation.toShapeCode.substituteReversedBoundary_arity_gadget
          (presentation.toShapeCode_wellFormed hplane.1) clause
          oneInThreeClauseOpenShape oneInThreeClauseOpenShape_wellFormed
          (discInterface presentation clause hdegree) cellVertex
      change shape.arity
        (Fin.cast (oneInThreeDisc_vertexCount
          presentation hplane clause hdegree).symm
          (Fin.natAdd (presentation.vertexCount - 1) cellVertex)) = _ at harity
      rw [harity]
      exact oneInThreeClauseOpenShape_arity_positive cellVertex

/-- Unrestricted vertex-colour tables split exactly into surviving
host and inserted cell tables, before any edge predicate is imposed. -/
noncomputable def oneInThreeDiscVertexBlockEquiv :
    (Fin (insertOneInThreeClauseDisc
      presentation hplane clause hdegree).vertexCount → Fin 3) ≃
    ((Fin (presentation.vertexCount - 1) → Fin 3) ×
      (Fin 11 → Fin 3)) := by
  let index :
      (Fin (presentation.vertexCount - 1) ⊕ Fin 11) ≃
        Fin (insertOneInThreeClauseDisc
          presentation hplane clause hdegree).vertexCount :=
    finSumFinEquiv.trans
      (finCongr (oneInThreeDisc_vertexCount
        presentation hplane clause hdegree).symm)
  exact (Equiv.piCongrLeft (fun _ => Fin 3) index).symm.trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

@[simp] theorem oneInThreeDiscVertexBlockEquiv_host
    (colour : Fin (insertOneInThreeClauseDisc
      presentation hplane clause hdegree).vertexCount → Fin 3)
    (vertex : Fin (presentation.vertexCount - 1)) :
    (oneInThreeDiscVertexBlockEquiv
      presentation hplane clause hdegree colour).1 vertex =
      colour (Fin.cast
        (oneInThreeDisc_vertexCount
          presentation hplane clause hdegree).symm
        (Fin.castAdd 11 vertex)) := by
  simp [oneInThreeDiscVertexBlockEquiv,
    Equiv.sumArrowEquivProdArrow_apply_fst]

@[simp] theorem oneInThreeDiscVertexBlockEquiv_cell
    (colour : Fin (insertOneInThreeClauseDisc
      presentation hplane clause hdegree).vertexCount → Fin 3)
    (vertex : Fin 11) :
    (oneInThreeDiscVertexBlockEquiv
      presentation hplane clause hdegree colour).2 vertex =
      colour (Fin.cast
        (oneInThreeDisc_vertexCount
          presentation hplane clause hdegree).symm
        (Fin.natAdd (presentation.vertexCount - 1) vertex)) := by
  simp [oneInThreeDiscVertexBlockEquiv,
    Equiv.sumArrowEquivProdArrow_apply_snd]

/-- The precise physical paired-edge predicate on an eleven-colour
cell table and a surviving-host colour table. No edge condition is
omitted or inferred from a synthetic boundary vertex. -/
def OneInThreeDiscPhysicalBlocks :=
  {block : (Fin (presentation.vertexCount - 1) → Fin 3) ×
      (Fin 11 → Fin 3) //
    ClosedShapeVertexEdgesProper
      (insertOneInThreeClauseDisc
        presentation hplane clause hdegree)
      (insertOneInThreeClauseDisc_sizes
        presentation hplane clause hdegree).2.2
      ((oneInThreeDiscVertexBlockEquiv
        presentation hplane clause hdegree).symm block)}

/-- All proper colourings of the *official* substituted map are
exactly the two vertex-colour blocks satisfying its real pairing
table. This is a factor-one equivalence, not an assumed fibre law. -/
noncomputable def oneInThreeDiscOutputVertexBlocksEquiv
    (hpositive : ∀ vertex, 0 < presentation.arity vertex) :
    OneInThreeDiscOutputColouring
      presentation hplane clause hdegree hpositive ≃
    OneInThreeDiscPhysicalBlocks
      presentation hplane clause hdegree := by
  let shape := insertOneInThreeClauseDisc
    presentation hplane clause hdegree
  let hwell : shape.WellFormed :=
    insertOneInThreeClauseDisc_wellFormed
      presentation hplane clause hdegree
  let hclosed : shape.boundaryCount = 0 :=
    (insertOneInThreeClauseDisc_sizes
      presentation hplane clause hdegree).2.2
  let e := oneInThreeDiscVertexBlockEquiv
    presentation hplane clause hdegree
  let first := closedShapeProperVertexColouringEquiv
    shape hwell hclosed
      (oneInThreeDisc_positive
        presentation hplane clause hdegree hpositive)
  let second :
      {vertexColour : Fin shape.vertexCount → Fin 3 //
        ClosedShapeVertexEdgesProper shape hclosed vertexColour} ≃
      {block : (Fin (presentation.vertexCount - 1) → Fin 3) ×
          (Fin 11 → Fin 3) //
        ClosedShapeVertexEdgesProper shape hclosed
          (e.symm block)} :=
    Equiv.subtypeEquiv e (fun vertexColour => by simp)
  exact first.trans second

end Undec.Core.Holant.Problem
