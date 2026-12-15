module

public import Undec.Core.Holant.Statement.LinearFactorRowSize
public import Undec.Core.Holant.Complexity.Structured.ThreadedListFold
public import Undec.Core.Holant.Complexity.Structured.ProductRouting
public import Mathlib.Tactic

/-!
# Polynomial-time coefficient rows for products of linear factors

The generic framed-list fold iterates the proved one-node coefficient
step. A shared-coordinate invariant bounds every intermediate row for
every possible initial row, as required by the standard TM2 fold host.
-/

@[expose] public section

namespace Undec.Core.Holant.Statement

open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Complexity.TM2ThreadedListFold

variable {d : ℕ} (P : Presentation d)

/-- Reorder the node and coefficient-row inputs of the one-step
machine to match the generic fold host. -/
noncomputable def Presentation.linearFactorCoefficientFoldStepProgram :
    Program (List P.K × P.K) (List P.K)
      (prodBitEncoding (listBitEncoding P.bitEncoding)
        P.bitEncoding)
      (listBitEncoding P.bitEncoding) :=
  P.linearFactorCoefficientStepProgram.comp
    (swapProduct (listBitEncoding P.bitEncoding)
      P.bitEncoding)

@[simp] theorem Presentation.linearFactorCoefficientFoldStepProgram_run
    (row : List P.K) (node : P.K) :
    P.linearFactorCoefficientFoldStepProgram.run (row, node) =
      linearFactorCoefficientStep node row := by
  simp [Presentation.linearFactorCoefficientFoldStepProgram,
    P.linearFactorCoefficientStepProgram_run]

/-- The cubic row-size bound holds for every prefix of every complete
framed input. -/
theorem Presentation.linearFactorCoefficientFold_prefixBound :
    IntermediateStateSizeBound
      (listBitEncoding P.bitEncoding) P.bitEncoding
      P.linearFactorCoefficientFoldStepProgram.run
      (monomialMajorant P.linearFactorRowFoldCost 3) := by
  intro initial entries consumed remaining hsplit
  have hprefix :
      listEncodingTokenCount P.bitEncoding consumed ≤
        listEncodingTokenCount P.bitEncoding entries := by
    have happend := listBitEncoding_size_append
      P.bitEncoding consumed remaining
    rw [← hsplit] at happend
    simp only [listBitEncoding_size] at happend
    have hremaining :
        1 ≤ listEncodingTokenCount P.bitEncoding remaining := by
      induction remaining with
      | nil => simp [listEncodingTokenCount]
      | cons x xs ih =>
          simp only [listEncodingTokenCount]
          omega
    omega
  have hstate := P.linearFactorRowFold_size_le initial consumed
  simp only [stateAfter,
    P.linearFactorCoefficientFoldStepProgram_run] at ⊢
  simp only [monomialMajorant_eval,
    inputEncoding, prodBitEncoding_size,
    listBitEncoding_size] at ⊢
  let S := listEncodingTokenCount P.bitEncoding initial
  let T := listEncodingTokenCount P.bitEncoding entries
  let U := listEncodingTokenCount P.bitEncoding consumed
  have hM : S + U + 1 ≤
      2 * (2 * S) + 1 + 2 * T + 1 := by
    dsimp [S, T, U]
    omega
  have hpow := Nat.pow_le_pow_left hM 3
  have hmul := Nat.mul_le_mul_left
    P.linearFactorRowFoldCost hpow
  simp only [listBitEncoding_size] at hstate
  dsimp [S, T, U] at hmul hstate ⊢
  exact hstate.trans hmul

/-- Standard TM2 fold over any initial row and input-length node list. -/
noncomputable def Presentation.linearFactorCoefficientFoldProgram :
    Program (List P.K × List P.K) (List P.K)
      (inputEncoding (listBitEncoding P.bitEncoding)
        P.bitEncoding)
      (listBitEncoding P.bitEncoding) :=
  threadedListFold (listBitEncoding P.bitEncoding)
    P.bitEncoding P.linearFactorCoefficientFoldStepProgram
    P.linearFactorRowFoldCost 3
    P.linearFactorCoefficientFold_prefixBound

@[simp] theorem Presentation.linearFactorCoefficientFoldProgram_run
    (initial nodes : List P.K) :
    P.linearFactorCoefficientFoldProgram.run
        (initial, nodes) =
      nodes.foldl
        (fun row node => linearFactorCoefficientStep node row)
        initial := by
  simp [Presentation.linearFactorCoefficientFoldProgram,
    foldWords]

/-- Folding nodes onto a coefficient row reverses their list order in
the syntactic product; commutativity later removes that reversal. -/
theorem Presentation.linearFactorCoefficientFold_row
    (processed nodes : List P.K) :
    nodes.foldl
        (fun row node => linearFactorCoefficientStep node row)
        (P.linearFactorCoefficientRow processed) =
      P.linearFactorCoefficientRow
        (nodes.reverse ++ processed) := by
  induction nodes generalizing processed with
  | nil => simp
  | cons node nodes ih =>
      rw [List.foldl_cons,
        P.linearFactorCoefficientStep_row]
      simpa [List.reverse_cons, List.append_assoc] using
        ih (node :: processed)

/-- Reversing node order does not change the product of commuting
linear factors. -/
theorem Presentation.linearFactorCoefficientRow_reverse
    (nodes : List P.K) :
    P.linearFactorCoefficientRow nodes.reverse =
      P.linearFactorCoefficientRow nodes := by
  unfold Presentation.linearFactorCoefficientRow
  have hpoly : P.linearFactorProduct nodes.reverse =
      P.linearFactorProduct nodes := by
    simp [Presentation.linearFactorProduct,
      List.map_reverse, List.prod_reverse]
  simp [hpoly]

/-- The fixed initial row is the coefficient row of the empty product. -/
theorem Presentation.linearFactorCoefficientRow_nil :
    P.linearFactorCoefficientRow [] = [1] := by
  simp [Presentation.linearFactorCoefficientRow,
    Presentation.linearFactorProduct]

/-- A complete input-length node row is compiled to all coefficients of
its monic linear-factor polynomial in polynomial time. -/
noncomputable def Presentation.linearFactorCoefficientRowProgram :
    Program (List P.K) (List P.K)
      (listBitEncoding P.bitEncoding)
      (listBitEncoding P.bitEncoding) := by
  let E := listBitEncoding P.bitEncoding
  let initial := constant E E [1]
  let input := initial.fanout (Program.identity E)
  exact (P.linearFactorCoefficientFoldProgram.comp input).transport
    P.linearFactorCoefficientRow
    (by
      intro nodes
      change P.linearFactorCoefficientFoldProgram.run
        ([1], nodes) = P.linearFactorCoefficientRow nodes
      rw [P.linearFactorCoefficientFoldProgram_run]
      rw [← P.linearFactorCoefficientRow_nil,
        P.linearFactorCoefficientFold_row]
      simpa using P.linearFactorCoefficientRow_reverse nodes)

@[simp] theorem Presentation.linearFactorCoefficientRowProgram_run
    (nodes : List P.K) :
    P.linearFactorCoefficientRowProgram.run nodes =
      P.linearFactorCoefficientRow nodes :=
  rfl

end Undec.Core.Holant.Statement
