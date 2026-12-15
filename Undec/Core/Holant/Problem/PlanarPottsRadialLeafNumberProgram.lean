module

public import Undec.Core.Holant.Problem.PlanarPottsRadialSourcePairNumbers
public import Undec.Core.Holant.Complexity.Structured.NaturalMultiplication
public import Undec.Core.Holant.Complexity.Structured.UnaryConversion
public import Undec.Core.Holant.Complexity.Structured.Constant
public import Mathlib.Tactic

/-!
# Costed arithmetic for a numbered radial leaf

The tile number, physical side, and width position determine one
leaf dart. The width is unary because the output tile has quadratic
size in that width.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "U" => unaryNatBitEncoding
local notation "NN" => prodBitEncoding N N
local notation "Input" => prodBitEncoding NN (prodBitEncoding N U)

/-- Standard-TM2 arithmetic for one leaf in one numbered radial tile. -/
noncomputable def radialLeafNumberProgram :
    Program ((ℕ × ℕ) × (ℕ × ℕ)) ℕ Input N :=
  let tileSide := projectFirst NN (prodBitEncoding N U)
  let indexWidth := projectSecond NN (prodBitEncoding N U)
  let leafTile := (projectFirst N N).comp tileSide
  let leafSide := (projectSecond N N).comp tileSide
  let leafIndex := (projectFirst N U).comp indexWidth
  let leafWidth := unaryToBinary.comp ((projectSecond N U).comp indexWidth)
  let leafSquare := multiplication.comp (leafWidth.fanout leafWidth)
  let leafTwelveSquare := multiplication.comp ((constant Input N 12).fanout leafSquare)
  let leafFourWidth := multiplication.comp ((constant Input N 4).fanout leafWidth)
  let leafStride := add.comp (leafTwelveSquare.fanout leafFourWidth)
  add.comp
    ((add.comp
      ((multiplication.comp (leafTile.fanout leafStride)).fanout
        leafTwelveSquare)).fanout
      (add.comp
        ((multiplication.comp (leafSide.fanout leafWidth)).fanout
          leafIndex)))

@[simp] theorem radialLeafNumberProgram_run
    (tile side index width : ℕ) :
    radialLeafNumberProgram.run ((tile, side), (index, width)) =
      tile * (12 * width * width + 4 * width) +
        12 * width * width + side * width + index := by
  simp [radialLeafNumberProgram]
  ring

/-- For positive width, the machine's arithmetic equals the exact
numeric leaf dart in the repeated tile map. -/
theorem radialLeafNumberProgram_indexedPort
    (code : Undec.Core.Holant.Source.MapCode)
    (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (port : RadialEdgeRepresentative code × RadialBoundaryPort k) :
    radialLeafNumberProgram.run
      (((radialRepresentativeNumbering code hwell port.1).val,
        port.2.1.val), (port.2.2.val, k)) =
      (radialIndexedTilePortLeaf code hwell k hk port).val := by
  rw [radialLeafNumberProgram_run,
    radialIndexedTilePortLeaf_val]
  rw [radialTileDartCount_eq k hk]
  have hvertex :
      RadialVertexDartCount k * 3 = 12 * k * k := by
    dsimp [RadialVertexDartCount, RadialRedSiteDartCount]
    have hsub : k - 1 + 1 = k := by omega
    nlinarith
  rw [hvertex]
  ring

end Undec.Core.Holant.Problem
