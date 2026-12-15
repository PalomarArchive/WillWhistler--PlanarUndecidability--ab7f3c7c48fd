module

public import Undec.Core.Holant.Problem.PlanarThreeColouringTwoWayConverterVertexColour

/-!
# The two literal exclusive-crossing diamonds in Figure 13

The 52-dart converter contains two five-vertex exclusive crossings.
We reuse the checked 16-dart diamond uniqueness theorem to force each
opposite pair and each centre in every proper physical colouring.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

/-- Vertex labels of the top diamond's sixteen directed darts. -/
def twoWayTopDiamondVertex : Fin 16 → Fin 14 :=
  ![4, 2, 2, 9, 9, 8, 8, 4,
    4, 10, 2, 10, 9, 10, 8, 10]

def twoWayTopDiamondColour (c : Fin 14 → Fin 3) :
    Fin 16 → Fin 3 := c ∘ twoWayTopDiamondVertex

/-- Vertex labels of the bottom diamond's sixteen directed darts. -/
def twoWayBottomDiamondVertex : Fin 16 → Fin 14 :=
  ![5, 12, 12, 11, 11, 3, 3, 5,
    5, 13, 12, 13, 11, 13, 3, 13]

def twoWayBottomDiamondColour (c : Fin 14 → Fin 3) :
    Fin 16 → Fin 3 := c ∘ twoWayBottomDiamondVertex

theorem twoWayTopDiamond_proper
    (c : Fin 14 → Fin 3) (h : TwoWayConverterEdges c) :
    ProperThreeColouring exclusiveCrossoverCode
      (twoWayTopDiamondColour c) := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7,
    h8, h9, h10, h11, h12, h13, h14, h15,
    h16, h17, h18, h19, h20, h21, h22, h23, h24, h25⟩
  constructor
  · intro dart
    fin_cases dart <;> rfl
  · intro dart
    fin_cases dart <;>
      simp [exclusiveCrossoverCode, twoWayTopDiamondColour,
        twoWayTopDiamondVertex, h4, h5, h6, h10, h11,
        h20, h21, h22, ne_comm]

theorem twoWayBottomDiamond_proper
    (c : Fin 14 → Fin 3) (h : TwoWayConverterEdges c) :
    ProperThreeColouring exclusiveCrossoverCode
      (twoWayBottomDiamondColour c) := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7,
    h8, h9, h10, h11, h12, h13, h14, h15,
    h16, h17, h18, h19, h20, h21, h22, h23, h24, h25⟩
  constructor
  · intro dart
    fin_cases dart <;> rfl
  · intro dart
    fin_cases dart <;>
      simp [exclusiveCrossoverCode, twoWayBottomDiamondColour,
        twoWayBottomDiamondVertex, h7, h8, h9, h14, h15,
        h23, h24, h25, ne_comm]

/-- The upper opposite ports repeat colours, and its centre is the
unique third colour. -/
theorem twoWayTopDiamond_forced
    (c : Fin 14 → Fin 3) (h : TwoWayConverterEdges c) :
    c 9 = c 4 ∧ c 8 = c 2 ∧
      c 10 = thirdColour (c 4) (c 2) := by
  have hnorm := exclusiveCrossoverColour_unique
    (twoWayTopDiamondColour c) (twoWayTopDiamond_proper c h)
  refine ⟨?_, ?_, ?_⟩
  · simpa [twoWayTopDiamondColour, twoWayTopDiamondVertex,
      exclusiveCrossoverColour] using
      congrArg (fun colour => colour (3 : Fin 16)) hnorm
  · simpa [twoWayTopDiamondColour, twoWayTopDiamondVertex,
      exclusiveCrossoverColour] using
      congrArg (fun colour => colour (5 : Fin 16)) hnorm
  · simpa [twoWayTopDiamondColour, twoWayTopDiamondVertex,
      exclusiveCrossoverColour] using
      congrArg (fun colour => colour (9 : Fin 16)) hnorm

/-- The lower opposite ports repeat colours, and its centre is the
unique third colour. -/
theorem twoWayBottomDiamond_forced
    (c : Fin 14 → Fin 3) (h : TwoWayConverterEdges c) :
    c 11 = c 5 ∧ c 3 = c 12 ∧
      c 13 = thirdColour (c 5) (c 12) := by
  have hnorm := exclusiveCrossoverColour_unique
    (twoWayBottomDiamondColour c)
    (twoWayBottomDiamond_proper c h)
  refine ⟨?_, ?_, ?_⟩
  · simpa [twoWayBottomDiamondColour,
      twoWayBottomDiamondVertex, exclusiveCrossoverColour] using
      congrArg (fun colour => colour (3 : Fin 16)) hnorm
  · simpa [twoWayBottomDiamondColour,
      twoWayBottomDiamondVertex, exclusiveCrossoverColour] using
      congrArg (fun colour => colour (5 : Fin 16)) hnorm
  · simpa [twoWayBottomDiamondColour,
      twoWayBottomDiamondVertex, exclusiveCrossoverColour] using
      congrArg (fun colour => colour (9 : Fin 16)) hnorm

end Undec.Core.Holant.Problem
