module

public import Undec.Core.Holant.Bridge.PottsSeriesFlowCoefficientProgram
public import Undec.Core.Holant.Complexity.Structured.FramedListSelect
public import Undec.Core.Holant.Problem.PlanarPottsPartitionLoopDiagonalPoint

/-!
# Source-paid partition-loop scalar recovery

At loop parameter `n`, a planar Potts value at `q = n²` and edge
weight `n` is the partition-loop diagonal coefficient multiplied by
`n` once per public source vertex. The program below computes this
scalar from the canonical vertex-root markers and multiplies one
exact-field oracle answer by it.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Problem
open Undec.Core.Holant.Complexity.Structured

/-- Recover the square-domain Potts value from one coefficient answer.
The input carries the public plane map and its framed answer list. -/
noncomputable def partitionLoopScalarRecoveryProgram
    {d : ℕ} (P : Presentation d) (n : ℕ) :
    Program (PlanarPottsInput × List P.K) P.K
      (prodBitEncoding pottsInputBitEncoding
        (listBitEncoding P.bitEncoding)) P.bitEncoding := by
  let Values := listBitEncoding P.bitEncoding
  let Input := prodBitEncoding pottsInputBitEncoding Values
  let source : Program _ PlanarPottsInput Input pottsInputBitEncoding :=
    projectFirst pottsInputBitEncoding Values
  let answers : Program _ (List P.K) Input Values :=
    projectSecond pottsInputBitEncoding Values
  let markers := pottsZeroWeightVertexMarkersProgram.comp source
  let base := constant Input P.bitEncoding (n : P.K)
  let power := P.fieldPowerMarkersProgram.comp
    (base.fanout markers)
  let first : Program (List P.K) P.K Values P.bitEncoding :=
    (selectFramedListGetD P.bitEncoding 0).comp
      ((constant Values natBitEncoding 0).fanout
        (Program.identity Values))
  let answer := first.comp answers
  exact P.multiplicationProgram.comp (power.fanout answer)

@[simp] theorem partitionLoopScalarRecoveryProgram_run
    {d : ℕ} (P : Presentation d) (n : ℕ)
    (input : PlanarPottsInput) (answers : List P.K) :
    (partitionLoopScalarRecoveryProgram P n).run
      (input, answers) =
      (n : P.K) ^ input.val.vertexCount *
        answers[0]?.getD 0 := by
  simp [partitionLoopScalarRecoveryProgram,
    pottsZeroWeightVertexMarkersProgram_eq_replicate]

/-- The program recovers any fixed-field value with the displayed
partition-loop scaling law. -/
theorem partitionLoopScalarRecoveryProgram_correct_of_scaling
    {d : ℕ} (P : Presentation d) (n : ℕ)
    (coefficient target : PlanarPottsInput → P.K)
    (hscale : ∀ input,
      target input = (n : P.K) ^ input.val.vertexCount *
        coefficient input)
    (input : PlanarPottsInput) :
    (partitionLoopScalarRecoveryProgram P n).run
      (input, [coefficient input]) = target input := by
  simp [hscale]

end Undec.Core.Holant.Bridge
