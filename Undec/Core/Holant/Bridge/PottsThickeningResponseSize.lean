module

public import Undec.Core.Holant.Bridge.PottsThickeningQueryRecovery
public import Undec.Core.Holant.Bridge.PottsCanonicalGraphOutputSize
public import Undec.Core.Holant.Problem.GraphMatrixOutputSize
public import Undec.Core.Holant.Complexity.Structured.FramedListMap

/-!
# Exact-field response length for the parallel sample row

The fixed interaction matrix turns each Potts value into a graph-matrix
value. The canonical graph printer is a standard TM2, and the fixed-field
graph-matrix height theorem bounds its answer word. This gives a uniform
polynomial bound for the full sample-answer transcript in the public
source-map word. No scalar-point hardness claim is used.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Problem
open Undec.Core.Holant.Problem.Potts
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

variable {d : ℕ} (P : Presentation d)

/-- Costed graph-code row corresponding to the public parallel Potts
query row. Every map is independently checked as a graph code. -/
noncomputable def pottsThickeningGraphQueryRowProgram :
    Program PlanarPottsInput (List GraphMatrix.Code)
      pottsInputBitEncoding
      (listBitEncoding GraphMatrix.bitEncoding) :=
  (mapFramedList pottsCanonicalGraphCheckedCodeProgram).comp
    parallelSampleQueryListProgram

@[simp] theorem pottsThickeningGraphQueryRowProgram_run
    (input : PlanarPottsInput) :
    pottsThickeningGraphQueryRowProgram.run input =
      (parallelSampleQueryListProgram.run input).map
        pottsCanonicalGraphCheckedCodeProgram.run := by
  simp [pottsThickeningGraphQueryRowProgram]

/-- The actual point-answer row is exactly the graph-matrix answer row
for the corresponding checked graph codes. -/
theorem pottsThickeningPublicAnswers_eq_graphAnswers
    (q : ℕ) (v : P.K) (input : PlanarPottsInput) :
    (parallelSampleQueryListProgram.run input).map
        (planarPottsQPointValue P.K q v) =
      (pottsThickeningGraphQueryRowProgram.run input).map
        (GraphMatrix.value (pottsPointMatrix (q := q) v)) := by
  rw [pottsThickeningGraphQueryRowProgram_run]
  simp only [List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro query _
  exact planarPottsQPointValue_eq_printedGraphMatrix P.K q v query

/-- The complete exact-field answer transcript has polynomial bit
length in the public source-map encoding. The constants depend on the
fixed field presentation, fixed `q`, and fixed interaction scalar. -/
theorem pottsThickeningPublicAnswers_polynomialOutputSize
    (q : ℕ) (v : P.K) :
    PolynomialOutputSize pottsInputBitEncoding
      (listBitEncoding P.bitEncoding)
      (fun input : PlanarPottsInput =>
        (parallelSampleQueryListProgram.run input).map
          (planarPottsQPointValue P.K q v)) := by
  let M : Fin q → Fin q → P.K := pottsPointMatrix v
  let graphRow := pottsThickeningGraphQueryRowProgram
  obtain ⟨constant, exponent, hgraph⟩ := graphRow.outputSize
  refine ⟨GraphMatrix.graphResponseFactor P M * constant, exponent, ?_⟩
  intro input
  have hresponse := GraphMatrix.graphResponseList_size_le P M
    (graphRow.run input)
  have heq := pottsThickeningPublicAnswers_eq_graphAnswers
    P q v input
  change (listBitEncoding P.bitEncoding).size
    ((parallelSampleQueryListProgram.run input).map
      (planarPottsQPointValue P.K q v)) ≤ _
  rw [heq]
  calc
    _ ≤ GraphMatrix.graphResponseFactor P M *
          (listBitEncoding GraphMatrix.bitEncoding).size
            (graphRow.run input) := hresponse
    _ ≤ GraphMatrix.graphResponseFactor P M *
          (constant * (pottsInputBitEncoding.size input + 1) ^ exponent) :=
      Nat.mul_le_mul_left _ (hgraph input)
    _ = _ := by ring

/-- A natural-coefficient polynomial bounds the complete framed
response word, matching the standard-TM2 recovery machine's input
encoding. -/
theorem pottsThickeningPublicAnswers_exists_polynomial_bound
    (q : ℕ) (v : P.K) :
    ∃ bound : Polynomial ℕ,
      ∀ input : PlanarPottsInput,
        (listBitEncoding P.bitEncoding).size
          ((parallelSampleQueryListProgram.run input).map
            (planarPottsQPointValue P.K q v)) ≤
          bound.eval (pottsInputBitEncoding.size input) :=
  (pottsThickeningPublicAnswers_polynomialOutputSize P q v).exists_polynomial_majorant

end Undec.Core.Holant.Bridge
