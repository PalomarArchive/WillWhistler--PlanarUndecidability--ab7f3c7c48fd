module

public import Undec.Core.Holant.Problem.PlanarThreeColouringOneInThreePorts

/-!
# Decode every proper dart colouring of the clause map

The local clause equation was first proved for a graph-vertex colour
table. This file checks that the explicit rotation table has exactly
the eleven advertised vertex cycles. Consequently every proper dart
colouring is uniquely represented by that vertex table, with no
unaccounted colouring multiplicity.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

/-- One representative dart of each displayed vertex rotation cycle. -/
def oneInThreeClauseRepresentative : Fin 11 → Fin 34 := ![
  0, 1, 3, 12, 16, 20, 5, 9, 17, 19, 11]

/-- Number of forward rotation steps from each dart to its named
vertex representative. -/
def oneInThreeClauseRepresentativeDistance : Fin 34 → ℕ := ![
  0, 0, 1, 0, 2, 0, 2, 1, 1, 0, 2, 0,
  0, 2, 1, 3, 0, 0, 1, 0, 0, 1, 1, 2,
  1, 4, 2, 2, 3, 1, 1, 3, 1, 2]

theorem oneInThreeClauseRepresentative_vertex (vertex : Fin 11) :
    oneInThreeClauseVertex
      (oneInThreeClauseRepresentative vertex) = vertex := by
  fin_cases vertex <;> decide

theorem oneInThreeClauseRepresentative_reached (dart : Fin 34) :
    let rotation : Fin 34 → Fin 34 := oneInThreeClauseCode.rotation
    (rotation^[oneInThreeClauseRepresentativeDistance dart]) dart =
      oneInThreeClauseRepresentative (oneInThreeClauseVertex dart) := by
  fin_cases dart <;> decide

/-- A rotation-invariant dart colouring is constant along every
finite forward-rotation path. -/
private theorem colour_iterate_rotation
    (code : MapCode) (colour : Fin code.dartCount → Fin 3)
    (hrotation : ∀ dart, colour (code.rotation dart) = colour dart)
    (steps : ℕ) (dart : Fin code.dartCount) :
    colour ((code.rotation^[steps]) dart) = colour dart := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
    rw [Function.iterate_succ_apply']
    exact (hrotation ((code.rotation^[steps]) dart)).trans ih

/-- Read one colour from each of the eleven rotation cycles. -/
def oneInThreeClauseDecode
    (dartColour : Fin 34 → Fin 3) : Fin 11 → Fin 3 :=
  fun vertex => dartColour (oneInThreeClauseRepresentative vertex)

/-- Encoding a vertex colouring as a rotation-invariant dart
colouring and then decoding it is the identity. -/
theorem oneInThreeClauseDecode_encode
    (vertexColour : Fin 11 → Fin 3) :
    oneInThreeClauseDecode
        (fun dart => vertexColour (oneInThreeClauseVertex dart)) =
      vertexColour := by
  funext vertex
  simp [oneInThreeClauseDecode,
    oneInThreeClauseRepresentative_vertex]

/-- Decoding and then encoding recovers every rotation-invariant dart
colouring, pointwise on all 34 darts. -/
theorem oneInThreeClauseDecode_complete
    (dartColour : Fin 34 → Fin 3)
    (hrotation : ∀ dart,
      dartColour (oneInThreeClauseCode.rotation dart) = dartColour dart) :
    (fun dart => oneInThreeClauseDecode dartColour
      (oneInThreeClauseVertex dart)) = dartColour := by
  funext dart
  have hpath := colour_iterate_rotation oneInThreeClauseCode
    dartColour hrotation
    (oneInThreeClauseRepresentativeDistance dart) dart
  exact (congrArg dartColour (oneInThreeClauseRepresentative_reached dart)).symm.trans hpath

/-- Proper dart colourings and proper vertex-table colourings are in
exact bijection. -/
def oneInThreeClauseColouringEquiv :
    {dartColour : Fin 34 → Fin 3 //
      ProperThreeColouring oneInThreeClauseCode dartColour} ≃
    {vertexColour : Fin 11 → Fin 3 //
      oneInThreeClauseEdgesProper vertexColour} where
  toFun dartColour :=
    ⟨oneInThreeClauseDecode dartColour.val, by
      have hrep := oneInThreeClauseDecode_complete
        dartColour.val dartColour.property.1
      have hproper : ProperThreeColouring oneInThreeClauseCode
          (fun dart => oneInThreeClauseDecode dartColour.val
            (oneInThreeClauseVertex dart)) := by
        exact hrep.symm ▸ dartColour.property
      exact (oneInThreeClause_proper_iff_edges _).1 hproper⟩
  invFun vertexColour :=
    ⟨fun dart => vertexColour.val (oneInThreeClauseVertex dart),
      (oneInThreeClause_proper_iff_edges _).2 vertexColour.property⟩
  left_inv dartColour := by
    apply Subtype.ext
    exact oneInThreeClauseDecode_complete dartColour.val
      dartColour.property.1
  right_inv vertexColour := by
    apply Subtype.ext
    exact oneInThreeClauseDecode_encode vertexColour.val

end Undec.Core.Holant.Problem
