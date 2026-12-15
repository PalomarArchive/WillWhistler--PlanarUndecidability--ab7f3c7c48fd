module

public import Undec.Core.Holant.Problem.PlanarPottsRadialRedSiteListProgram
public import Undec.Core.Holant.Problem.PlanarPottsRadialSourceWordProgram
public import Undec.Core.Holant.Problem.PlanarPottsRadialStretchedDegree

/-!
# Source-paid E5 red-subdivision site schedule

The public source map pays for its edge count; the supplied unary
width pays for the tile grid. Unary arithmetic computes the number
of subdivisions needed to make each red edge a path of length
`4k²N`.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Bridge
open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "U" => unaryNatBitEncoding
local notation "NL" => listBitEncoding N
local notation "Params" => prodBitEncoding U U
local notation "Source" =>
  prodBitEncoding pottsInputBitEncoding U

/-- Unary number of new vertices appended at each original red edge. -/
noncomputable def radialE5RedExtraUnaryProgram :
    Program (ℕ × ℕ) ℕ Params U := by
  let width : Program _ ℕ Params U := projectFirst U U
  let count : Program _ ℕ Params U := projectSecond U U
  let four : Program _ ℕ Params U := constant Params U 4
  let squared : Program _ ℕ Params U :=
    mulUnary.comp (width.fanout width)
  let fourSquared : Program _ ℕ Params U :=
    mulUnary.comp (four.fanout squared)
  let pathLength : Program _ ℕ Params U :=
    mulUnary.comp (fourSquared.fanout count)
  exact predecessorUnary.comp pathLength

@[simp] theorem radialE5RedExtraUnaryProgram_run
    (k count : ℕ) :
    radialE5RedExtraUnaryProgram.run (k, count) =
      pottsE5RedPathLength k count - 1 := by
  simp [radialE5RedExtraUnaryProgram, pottsE5RedPathLength]
  ring

/-- Unary width and tile count determine the complete repeated
numeric red-site schedule. -/
noncomputable def radialE5RedSitesFromParamsProgram :
    Program (ℕ × ℕ) (List ℕ) Params NL :=
  radialRedSubdivisionSitesProgram.comp
    ((Program.identity Params).fanout
      radialE5RedExtraUnaryProgram)

theorem radialE5RedSitesFromParamsProgram_correct
    (code : Undec.Core.Holant.Source.MapCode)
    (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k) :
    radialE5RedSitesFromParamsProgram.run
        (k, code.edgeCount) =
      (radialSourceJoinedRedSubdivisionSites code hwell k hk
        (pottsE5RedPathLength k code.edgeCount - 1)).map
          Fin.val := by
  change radialRedSubdivisionSitesProgram.run
      ((k, code.edgeCount),
        radialE5RedExtraUnaryProgram.run
          (k, code.edgeCount)) = _
  rw [radialE5RedExtraUnaryProgram_run]
  exact radialRedSubdivisionSitesProgram_correct
    code hwell k hk _

/-- Source-paid numeric red-subdivision sites from the official map
input and unary width. -/
noncomputable def radialSourceE5SitesProgram :
    Program (PlanarPottsInput × ℕ) (List ℕ) Source NL :=
  radialE5RedSitesFromParamsProgram.comp
    radialSourceTileParametersProgram

theorem radialSourceE5SitesProgram_correct
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k) :
    radialSourceE5SitesProgram.run (source, k) =
      (radialSourceJoinedRedSubdivisionSites source.val
        source.property.1 k hk
        (pottsE5RedPathLength k source.val.edgeCount - 1)).map
          Fin.val := by
  simp only [radialSourceE5SitesProgram, Program.comp_run,
    radialSourceTileParametersProgram_run]
  exact radialE5RedSitesFromParamsProgram_correct
    source.val source.property.1 k hk

end Undec.Core.Holant.Problem
