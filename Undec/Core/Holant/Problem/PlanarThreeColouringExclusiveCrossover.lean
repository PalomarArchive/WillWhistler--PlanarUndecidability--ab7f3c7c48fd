module

public import Undec.Core.Holant.Problem.PlanarPottsTriangleAtEdgeColouring

/-!
# A planar exclusive crossing of two distinct colours

The five-vertex wheel in Barbanchon, Figure 11, has four boundary ports
`x,y,x',y'` in that cyclic order and a centre. Its outer edges form a
quadrilateral; every outer vertex is adjacent to the centre. For three
colours, a proper colouring has `x = x'`, `y = y'`, and `x ≠ y`.
Conversely, each ordered pair of distinct input colours extends uniquely.

This file gives the actual numbered plane map and exact local colouring
equivalence. It does not assert that the map can be placed in an arbitrary
face of a larger map without a supplied boundary interface.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open scoped Classical

/-- Darts on the four outer edges, then on the four spokes. Each edge is
paired as `(0,1), (2,3), …, (14,15)`. The rotation orbits are
`x={0,8,7}`, `y={1,2,10}`, `x'={3,4,12}`, `y'={5,6,14}`,
and `centre={9,11,13,15}`. -/
def exclusiveCrossoverCode : MapCode where
  dartCount := 16
  rotation := ![8, 2, 10, 4, 12, 6, 14, 0,
    7, 11, 1, 13, 3, 15, 5, 9]
  pairing := ![1, 0, 3, 2, 5, 4, 7, 6,
    9, 8, 11, 10, 13, 12, 15, 14]

set_option maxRecDepth 4096 in
/-- The finite rotation certificate has five vertices, eight edges, five
faces, and Euler characteristic two. -/
theorem exclusiveCrossoverCode_isPlane : exclusiveCrossoverCode.IsPlane := by
  decide

/-- The standalone gadget is an actual official planar-colouring input. -/
def exclusiveCrossoverInput : PlanarPottsInput :=
  ⟨exclusiveCrossoverCode, exclusiveCrossoverCode_isPlane⟩

/-- The unique dart colouring extending distinct colours `a,b` at the
first two ports. -/
def exclusiveCrossoverColour (a b : Fin 3) : Fin 16 → Fin 3 :=
  ![a, b, b, a, a, b, b, a,
    a, thirdColour a b, b, thirdColour a b,
    a, thirdColour a b, b, thirdColour a b]

theorem exclusiveCrossoverColour_proper (a b : Fin 3) (hne : a ≠ b) :
    ProperThreeColouring exclusiveCrossoverCode
      (exclusiveCrossoverColour a b) := by
  constructor
  · intro dart
    fin_cases dart <;> rfl
  · intro dart
    fin_cases dart <;>
      simp [exclusiveCrossoverCode, exclusiveCrossoverColour,
        hne, hne.symm, thirdColour_ne_first a b hne,
        thirdColour_ne_second a b hne,
        (thirdColour_ne_first a b hne).symm,
        (thirdColour_ne_second a b hne).symm]

private theorem same_remaining_colour (a b c d : Fin 3)
    (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    (hda : d ≠ a) (hdb : d ≠ b) : c = d := by
  calc
    c = thirdColour a b := thirdColour_unique a b c hab hca hcb
    _ = d := (thirdColour_unique a b d hab hda hdb).symm

/-- Any proper dart colouring is determined by the colours at the first
two boundary ports. In particular, the other ports repeat those colours
and the centre is forced. -/
theorem exclusiveCrossoverColour_unique
    (colour : Fin 16 → Fin 3)
    (hproper : ProperThreeColouring exclusiveCrossoverCode colour) :
    colour = exclusiveCrossoverColour (colour 0) (colour 1) := by
  have h8 : colour 8 = colour 0 := by
    simpa [exclusiveCrossoverCode] using hproper.1 (0 : Fin 16)
  have h7 : colour 7 = colour 0 := by
    have h := hproper.1 (8 : Fin 16)
    simpa [exclusiveCrossoverCode, h8] using h
  have h2 : colour 2 = colour 1 := by
    simpa [exclusiveCrossoverCode] using hproper.1 (1 : Fin 16)
  have h10 : colour 10 = colour 1 := by
    have h := hproper.1 (2 : Fin 16)
    simpa [exclusiveCrossoverCode, h2] using h
  have h4 : colour 4 = colour 3 := by
    simpa [exclusiveCrossoverCode] using hproper.1 (3 : Fin 16)
  have h12 : colour 12 = colour 3 := by
    have h := hproper.1 (4 : Fin 16)
    simpa [exclusiveCrossoverCode, h4] using h
  have h6 : colour 6 = colour 5 := by
    simpa [exclusiveCrossoverCode] using hproper.1 (5 : Fin 16)
  have h14 : colour 14 = colour 5 := by
    have h := hproper.1 (6 : Fin 16)
    simpa [exclusiveCrossoverCode, h6] using h
  have h11 : colour 11 = colour 9 := by
    simpa [exclusiveCrossoverCode] using hproper.1 (9 : Fin 16)
  have h13 : colour 13 = colour 9 := by
    have h := hproper.1 (11 : Fin 16)
    simpa [exclusiveCrossoverCode, h11] using h
  have h15 : colour 15 = colour 9 := by
    have h := hproper.1 (13 : Fin 16)
    simpa [exclusiveCrossoverCode, h13] using h
  have h01 : colour 0 ≠ colour 1 := by
    have h := hproper.2 (0 : Fin 16)
    simpa [exclusiveCrossoverCode, ne_comm] using h
  have hcenter0 : colour 9 ≠ colour 0 := by
    have h := hproper.2 (8 : Fin 16)
    simpa [exclusiveCrossoverCode, h8] using h
  have hcenter1 : colour 9 ≠ colour 1 := by
    have h := hproper.2 (10 : Fin 16)
    simpa [exclusiveCrossoverCode, h10, h11] using h
  have hcenter : colour 9 = thirdColour (colour 0) (colour 1) :=
    thirdColour_unique _ _ _ h01 hcenter0 hcenter1
  have h3ne1 : colour 3 ≠ colour 1 := by
    have h := hproper.2 (2 : Fin 16)
    simpa [exclusiveCrossoverCode, h2] using h
  have h3necenter : colour 3 ≠ colour 9 := by
    have h := hproper.2 (12 : Fin 16)
    simpa [exclusiveCrossoverCode, h12, h13, ne_comm] using h
  have h3 : colour 3 = colour 0 :=
    (same_remaining_colour (colour 1) (colour 9)
      (colour 3) (colour 0) hcenter1.symm h3ne1 h3necenter
      h01 hcenter0.symm)
  have h5ne0 : colour 5 ≠ colour 0 := by
    have h := hproper.2 (6 : Fin 16)
    simpa [exclusiveCrossoverCode, h6, h7, ne_comm] using h
  have h5necenter : colour 5 ≠ colour 9 := by
    have h := hproper.2 (14 : Fin 16)
    simpa [exclusiveCrossoverCode, h14, h15, ne_comm] using h
  have h5 : colour 5 = colour 1 :=
    (same_remaining_colour (colour 0) (colour 9)
      (colour 5) (colour 1) hcenter0.symm h5ne0 h5necenter
      h01.symm hcenter1.symm)
  funext dart
  fin_cases dart <;>
    simp [exclusiveCrossoverColour, h2, h3, h4, h5, h6, h7,
      h8, h10, h11, h12, h13, h14, h15, hcenter]

/-- The exclusive crossing has precisely one state for each ordered pair
of distinct colours. This is the local parsimonious interface used for
palette-pair propagation. -/
def exclusiveCrossoverColouringEquiv :
    {colour : Fin 16 → Fin 3 //
      ProperThreeColouring exclusiveCrossoverCode colour} ≃
    {pair : Fin 3 × Fin 3 // pair.1 ≠ pair.2} where
  toFun colour := ⟨(colour.val 0, colour.val 1), by
    have h := colour.property.2 (0 : Fin 16)
    simpa [exclusiveCrossoverCode, ne_comm] using h⟩
  invFun pair := ⟨exclusiveCrossoverColour pair.val.1 pair.val.2,
    exclusiveCrossoverColour_proper pair.val.1 pair.val.2 pair.property⟩
  left_inv colour := by
    apply Subtype.ext
    exact (exclusiveCrossoverColour_unique colour.val colour.property).symm
  right_inv pair := by
    apply Subtype.ext
    simp [exclusiveCrossoverColour]

set_option maxRecDepth 4096 in
/-- The official standalone planar Potts instance has exactly six
colourings: the six ordered choices of distinct port colours. -/
theorem exclusiveCrossoverInput_count :
    planarThreeColouringCount exclusiveCrossoverInput = 6 := by
  classical
  letI : Fintype {colour : Fin exclusiveCrossoverCode.dartCount → Fin 3 //
      ProperThreeColouring exclusiveCrossoverCode colour} :=
    Subtype.fintype (ProperThreeColouring exclusiveCrossoverCode)
  have hcount :
      (∑ colour : Fin exclusiveCrossoverCode.dartCount → Fin 3,
        if ProperThreeColouring exclusiveCrossoverCode colour
          then (1 : ℕ) else 0) =
        Fintype.card
          {colour : Fin exclusiveCrossoverCode.dartCount → Fin 3 //
            ProperThreeColouring exclusiveCrossoverCode colour} := by
    rw [Fintype.card_subtype, Finset.card_filter]
  have hraw :
      (∑ colour : Fin exclusiveCrossoverCode.dartCount → Fin 3,
        if ProperThreeColouring exclusiveCrossoverCode colour
          then (1 : ℕ) else 0) = 6 := calc
    _ = Fintype.card
        {colour : Fin exclusiveCrossoverCode.dartCount → Fin 3 //
          ProperThreeColouring exclusiveCrossoverCode colour} := hcount
    _ = Fintype.card {pair : Fin 3 × Fin 3 // pair.1 ≠ pair.2} :=
      Fintype.card_congr exclusiveCrossoverColouringEquiv
    _ = 6 := by decide
  simp only [planarThreeColouringCount, exclusiveCrossoverInput]
  convert hraw using 1
  apply Finset.sum_congr
  · ext colour
    exact Iff.rfl
  · intro colour _
    rfl

end Undec.Core.Holant.Problem
