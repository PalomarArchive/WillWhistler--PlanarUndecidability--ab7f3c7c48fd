module

public import Undec.Core.Holant.Problem.PottsMedialRawPlanarity
public import Undec.Core.Holant.Problem.PottsMedialPhysicalValue
public import Undec.Core.Holant.Problem.PottsMedialRawSize

/-!
# Certified official medial query

The numeric raw code is well formed, planar in the statement's own
rotation-system predicate, and has the exact fixed Potts point value.
Its singleton public word has an explicit polynomial size bound.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.PottsMedial

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Problem

/-- A fixed actual site signature and equality-turn signature give
one official planar query for each public source plane map. -/
noncomputable def officialQuery
    {d : ℕ} (P : Presentation d) (u : ℕ)
    (R : DirectPaletteResources P u)
    (input : PlanarPottsInput) : PlaneInput P :=
  ⟨rawCode P u R input,
    rawCode_wellFormed P u R input,
    rawCode_isPlane P u R input⟩

@[simp] theorem officialQuery_val
    {d : ℕ} (P : Presentation d) (u : ℕ)
    (R : DirectPaletteResources P u)
    (input : PlanarPottsInput) :
    (officialQuery P u R input).val =
      rawCode P u R input := rfl

/-- Exact cross-multiplied Potts value of the official planar query. -/
theorem officialQuery_value
    {d : ℕ} (P : Presentation d) (u : ℕ)
    (R : DirectPaletteResources P u)
    (input : PlanarPottsInput) :
    ((d : P.K) ^ u) ^ input.val.vertexCount *
        holant P.palette (officialQuery P u R input).val =
      ((d : P.K) ^ u) ^ input.val.edgeCount *
        planarPottsQPointValue
          P.K (d ^ (2 * u)) 1 input := by
  exact rawCode_holant_eq_pottsPoint P u R input

/-- The certified query carries the same source-paid word bound as
its raw code because plane and palette proofs are erased. -/
theorem officialQuery_singletonWordLength_le_polynomial
    {d : ℕ} (P : Presentation d) (u : ℕ)
    (R : DirectPaletteResources P u)
    (input : PlanarPottsInput) :
    (encodeList (encodePlaneInput P)
      [officialQuery P u R input]).length ≤
      (rawCodeSingletonQueryPolynomial P u R).eval
        (encodePlanarPottsInput input).length := by
  exact rawCode_singletonWordLength_le_polynomial
    P u R input

end Undec.Core.Holant.Problem.PottsMedial
