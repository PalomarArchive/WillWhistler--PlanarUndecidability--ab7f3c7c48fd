module

public import Undec.Core.Holant.Problem.PlanarPottsTriangleAtEdgeWordProgram

/-!
# A factor-one Boolean NOT cell in planar three-colouring

Fix colours `0` and `2` as Boolean false and true, with colour `1` as a
reference. A vertex adjacent to the reference has exactly the two
Boolean colours. Completing its reference edge to a triangle forces the
new vertex to carry the opposite Boolean colour. The underlying map
insertion is certified by `triangleAtEdgePlanarPottsInput`, and its
physical public-word writer is `Potts.triangleAtEdgeWord`.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

/-- The Boolean colours in a supplied three-colour frame. -/
def boolSignalColour (bit : Bool) : Fin 3 :=
  if bit then 2 else 0

theorem boolSignalColour_ne_reference (bit : Bool) :
    boolSignalColour bit ≠ 1 := by
  cases bit <;> decide

private theorem boolSignalColour_inverse (colour : Fin 3)
    (hcolour : colour ≠ 1) :
    boolSignalColour (colour = 2) = colour := by
  fin_cases colour <;> simp_all [boolSignalColour]

/-- Every colour other than the reference is exactly one Boolean state. -/
def boolSignalColourEquiv : Bool ≃ {colour : Fin 3 // colour ≠ 1} where
  toFun bit := ⟨boolSignalColour bit, boolSignalColour_ne_reference bit⟩
  invFun colour := colour.val = 2
  left_inv bit := by cases bit <;> rfl
  right_inv colour := by
    apply Subtype.ext
    exact boolSignalColour_inverse colour.val colour.property

/-- The third colour relative to a Boolean signal and the reference is
the opposite Boolean signal. -/
theorem thirdColour_boolNot (bit : Bool) :
    thirdColour (boolSignalColour bit) 1 =
      boolSignalColour (!bit) := by
  cases bit <;> decide

/-- In the actual raw map insertion, the fresh vertex computes Boolean
NOT whenever the old oriented edge joins a Boolean signal to the
reference-colour vertex. -/
theorem triangleAtEdge_boolNot
    (code : MapCode) (hwell : code.WellFormed)
    (site predecessor : Fin code.dartCount)
    (hpredecessor : code.rotation predecessor = code.pairing site)
    (bit : Bool)
    (full : Fin (triangleAtEdgeMapCode code site predecessor).dartCount →
      Fin 3)
    (hfull : ProperThreeColouring
      (triangleAtEdgeMapCode code site predecessor) full)
    (hsignal :
      (triangleAtEdgeRestrict code site predecessor full) site =
        boolSignalColour bit)
    (hreference :
      (triangleAtEdgeRestrict code site predecessor full) predecessor = 1) :
    (restrictPendantColour (pendantMapCode code site) full)
        (pendantLeafDart code) =
      boolSignalColour (!bit) := by
  rw [triangleAtEdge_leaf_forced code hwell site predecessor
    hpredecessor full hfull, hsignal, hreference]
  exact thirdColour_boolNot bit

end Undec.Core.Holant.Problem
