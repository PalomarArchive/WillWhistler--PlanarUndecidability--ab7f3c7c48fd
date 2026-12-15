module

public import Undec.Core.Holant.Problem.PlanarThreeColouringOneInThreeFrame

/-!
# Five accessible ports of the planar one-in-three clause

The local clause has a common outer face containing the two frame
anchors `(false, reference)` followed by the three Boolean signal
ports. Its third anchor colour is forced by the triangle, so only two
frame colours need to be propagated into a clause disk. A global
insertion still needs certified corridors and same-face corner data.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

/-- Two colour-frame anchors and the three signal vertices occur on
one literal face cycle in order `reference, false, x, y, z`. -/
theorem oneInThreeClause_outerFivePortOrder :
    oneInThreeClauseFace 1 = 4 ∧
    (oneInThreeClauseFace^[2]) 4 = 14 ∧
    (oneInThreeClauseFace^[3]) 14 = 16 ∧
    (oneInThreeClauseFace^[2]) 16 = 20 ∧
    (oneInThreeClauseFace^[2]) 20 = 1 := by
  decide

/-- The five face darts really address the advertised graph vertices. -/
theorem oneInThreeClause_outerFivePortVertices :
    oneInThreeClauseVertex 1 = 1 ∧
    oneInThreeClauseVertex 4 = 0 ∧
    oneInThreeClauseVertex 14 = 3 ∧
    oneInThreeClauseVertex 16 = 4 ∧
    oneInThreeClauseVertex 20 = 5 := by
  decide

/-- Distinct false and reference colours determine a full global
three-colour frame; the true colour is the unique third colour. -/
noncomputable def oneInThreeFrameOfPair
    (falseColour referenceColour : Fin 3)
    (hdistinct : falseColour ≠ referenceColour) :
    Equiv.Perm (Fin 3) :=
  Equiv.ofBijective
    (![falseColour, referenceColour,
        thirdColour falseColour referenceColour] : Fin 3 → Fin 3)
    (by
      fin_cases falseColour <;> fin_cases referenceColour <;>
        simp_all [thirdColour, Function.Bijective] <;> decide)

@[simp] theorem oneInThreeFrameOfPair_false
    (falseColour referenceColour : Fin 3)
    (hdistinct : falseColour ≠ referenceColour) :
    oneInThreeFrameOfPair falseColour referenceColour hdistinct 0 =
      falseColour := rfl

@[simp] theorem oneInThreeFrameOfPair_reference
    (falseColour referenceColour : Fin 3)
    (hdistinct : falseColour ≠ referenceColour) :
    oneInThreeFrameOfPair falseColour referenceColour hdistinct 1 =
      referenceColour := rfl

@[simp] theorem oneInThreeFrameOfPair_true
    (falseColour referenceColour : Fin 3)
    (hdistinct : falseColour ≠ referenceColour) :
    oneInThreeFrameOfPair falseColour referenceColour hdistinct 2 =
      thirdColour falseColour referenceColour := rfl

/-- In any proper clause-colouring, the two accessible frame anchors
force the third anchor through the literal triangle edges. -/
theorem oneInThreeClause_trueAnchor_forced
    (colour : Fin 11 → Fin 3)
    (hproper : oneInThreeClauseEdgesProper colour) :
    colour 2 = thirdColour (colour 0) (colour 1) := by
  have h01 := hproper 0
  have h02 := hproper 1
  have h12 := hproper 3
  simpa [oneInThreeClauseEdge] using
    (thirdColour_unique (colour 0) (colour 1) (colour 2)
      (by simpa [oneInThreeClauseEdge] using h01)
      (by simpa [oneInThreeClauseEdge] using h02.symm)
      (by simpa [oneInThreeClauseEdge] using h12.symm))

/-- The frame reconstructed from the two exposed anchor ports agrees
with all three literal anchor colours. -/
theorem oneInThreeClause_frame_trueAnchor
    (colour : Fin 11 → Fin 3)
    (hproper : oneInThreeClauseEdgesProper colour) :
    (oneInThreeFrameOfPair (colour 0) (colour 1)
      (by simpa [oneInThreeClauseEdge] using hproper 0)) 2 =
        colour 2 := by
  rw [oneInThreeFrameOfPair_true,
    oneInThreeClause_trueAnchor_forced colour hproper]

end Undec.Core.Holant.Problem
