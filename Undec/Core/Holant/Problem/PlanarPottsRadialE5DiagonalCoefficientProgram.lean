module

public import Undec.Core.Holant.Problem.PlanarPottsRadialE5ConnectedNormalization
public import Undec.Core.Holant.Statement.LagrangeSamplePolynomialCorrect
public import Undec.Core.Holant.Statement.RationalScalarProgram
public import Undec.Core.Holant.Statement.FieldInverseProgram

/-!
# Costed diagonal coefficient recovery from an E5 radial row

The source map prints the interpolation nodes. The supplied row is
normalized entrywise and then passed to the fixed rational Lagrange
machine. The exact output theorem retains the radial coefficient
equation as a hypothesis.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

set_option maxHeartbeats 1000000

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Bridge
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Problem.Potts

local notation "P" => pottsInputBitEncoding
local notation "Q" => ratBitEncoding
local notation "RatRow" => listBitEncoding Q
local notation "Input" => prodBitEncoding P RatRow
local notation "coordinateIndex" => ⟨0, by decide⟩

private theorem rationalScalar_run_id (value : ℚ) :
    rationalPottsPresentation.rationalScalarProgram.run value = value := by
  change (algebraMap ℚ ℚ) value = value
  simp

private theorem coordinateRead_run_id (value : ℚ) :
    (rationalPottsPresentation.coordinateReadProgram
      coordinateIndex).run value = value := by
  change rationalPottsPresentation.coordinates value
    coordinateIndex = value
  exact rationalPottsPresentation_coordinate value

/-- Produce the complete ascending rational diagonal coefficient row
from an official source map and a supplied radial coefficient row. -/
noncomputable def radialE5DiagonalCoefficientProgram (q : ℕ) :
    Program (PlanarPottsInput × List ℚ) (List ℚ) Input RatRow := by
  let source : Program _ PlanarPottsInput Input P :=
    projectFirst P RatRow
  let nodes := (radialE5DiagonalNodesProgram q).comp source
  let samples := radialE5NormalizeCoefficientRowProgram q
  let toField := mapFramedList
    rationalPottsPresentation.rationalScalarProgram
  let fieldNodes := toField.comp nodes
  let fieldSamples := toField.comp samples
  let interpolation :=
    rationalPottsPresentation.lagrangeSamplePolynomialProgram.comp
      (fieldNodes.fanout fieldSamples)
  exact (mapFramedList
    (rationalPottsPresentation.coordinateReadProgram coordinateIndex)).comp
      interpolation

@[simp] theorem radialE5DiagonalCoefficientProgram_run
    (q : ℕ) (source : PlanarPottsInput) (raw : List ℚ) :
    (radialE5DiagonalCoefficientProgram q).run (source, raw) =
      rationalPottsPresentation.lagrangeSamplePolynomialProgram.run
        ((radialE5DiagonalNodesProgram q).run source,
          (radialE5NormalizeCoefficientRowProgram q).run
            (source, raw)) := by
  simp only [radialE5DiagonalCoefficientProgram,
    Program.comp_run, Program.fanout_run,
    mapFramedList_run, projectFirst_run]
  have hscalar :
      rationalPottsPresentation.rationalScalarProgram.run =
        (id : ℚ → ℚ) := by
    funext value
    exact rationalScalar_run_id value
  have hcoordinate :
      (rationalPottsPresentation.coordinateReadProgram
        coordinateIndex).run = (id : ℚ → ℚ) := by
    funext value
    exact coordinateRead_run_id value
  rw [hscalar, hcoordinate]
  change List.map (id : ℚ → ℚ)
      (rationalPottsPresentation.lagrangeSamplePolynomialProgram.run
        (List.map (id : ℚ → ℚ)
            ((radialE5DiagonalNodesProgram q).run source),
          List.map (id : ℚ → ℚ)
            ((radialE5NormalizeCoefficientRowProgram q).run
              (source, raw)))) = _
  dsimp only [rationalPottsPresentation]
  simp only [List.map_id]

/-- Under the radial coefficient equation, the composed public-bit
program returns every ascending rational diagonal coefficient. -/
theorem radialE5DiagonalCoefficientProgram_correct
    (q : ℕ) (hq : 4 ≤ q)
    (source : PlanarPottsInput) (raw : List ℚ)
    (hraw : raw =
      (List.range (2 * source.val.edgeCount + 1)).map
        (fun predecessor =>
          ((q : ℚ) - 1) ^
            ((predecessor + 1) *
              (source.val.vertexCount -
                planarPottsSubsetGraphicRank source
                  (planarPottsEdgeRepresentatives source.val))) *
            ((planarPottsDiagonalRankPolynomial source).map
              (Int.castRingHom ℚ)).eval
                (radialE5DiagonalNode q (predecessor + 1)))) :
    (radialE5DiagonalCoefficientProgram q).run (source, raw) =
      List.ofFn (fun index :
        Fin (radialE5DiagonalNodes q source.val.edgeCount).length =>
          ((planarPottsDiagonalRankPolynomial source).map
            (Int.castRingHom ℚ)).coeff index.val) := by
  let polynomial := (planarPottsDiagonalRankPolynomial source).map
    (Int.castRingHom ℚ)
  let nodes := radialE5DiagonalNodes q source.val.edgeCount
  have hnodes : nodes.Nodup :=
    radialE5DiagonalNodes_nodup q source.val.edgeCount hq
  have hbound : polynomial.natDegree ≤ 2 * source.val.edgeCount :=
    radialE5PublicDiagonal_natDegree_le source
  have hlength : nodes.length = 2 * source.val.edgeCount + 1 :=
    radialE5DiagonalNodes_length q source.val.edgeCount
  have hnat : polynomial.natDegree < nodes.length := by
    rw [hlength]
    omega
  have hdegree : polynomial.degree < nodes.length :=
    (Polynomial.degree_le_natDegree).trans_lt
      (WithBot.coe_lt_coe.mpr hnat)
  have hsamples : nodes.map polynomial.eval =
      List.ofFn (fun index : Fin nodes.length =>
        polynomial.eval (nodes.get index)) := by
    apply List.ext_getElem
    · simp
    · intro index hleft hright
      simp [List.getElem_ofFn]
  have hl :=
    rationalPottsPresentation.lagrangeSamplePolynomialProgram_eq_coefficients
      nodes polynomial hnodes hdegree
  rw [radialE5DiagonalCoefficientProgram_run,
    radialE5DiagonalNodesProgram_run,
    radialE5NormalizeCoefficientRowProgram_correct_connected
      q hq source raw hraw,
    hsamples]
  exact hl

end Undec.Core.Holant.Problem
