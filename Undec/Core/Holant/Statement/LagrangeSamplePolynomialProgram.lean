module

public import Undec.Core.Holant.Statement.LagrangeCoefficientRowSemantics
public import Undec.Core.Holant.Statement.FieldListSumProgram
public import Undec.Core.Holant.Complexity.Structured.IndexedRetainedWordRow
public import Undec.Core.Holant.Complexity.Structured.FramedListSelect
public import Mathlib.Tactic

/-!
# Polynomial interpolation from fixed-field point samples

The existing coefficient-row program computes one Lagrange basis
polynomial. This file uses it to recover every coefficient of the
polynomial interpolating a framed node/sample row. Both dimensions
are traversed through physical input frames. Missing samples read as
zero, so the programs remain total on arbitrary input pairs.
-/

@[expose] public section

namespace Undec.Core.Holant.Statement

open Undec.Core.Holant.Complexity.Structured

variable {d : ℕ} (P : Presentation d)

/-- One sample's contribution to output coefficient `k`. The
retained context is `((nodes,samples),k)` and the indexed entry gives
the sample position `i`. -/
noncomputable def Presentation.lagrangeSampleCoefficientEntryProgram :
    Program
      (((List P.K × List P.K) × ℕ) × (ℕ × P.K)) P.K
      (prodBitEncoding
        (prodBitEncoding
          (prodBitEncoding (listBitEncoding P.bitEncoding)
            (listBitEncoding P.bitEncoding)) natBitEncoding)
        (prodBitEncoding natBitEncoding P.bitEncoding))
      P.bitEncoding := by
  let V := P.bitEncoding
  let Row := listBitEncoding V
  let Pair := prodBitEncoding Row Row
  let Context := prodBitEncoding Pair natBitEncoding
  let Indexed := prodBitEncoding natBitEncoding V
  let Input := prodBitEncoding Context Indexed
  let context : Program _ _ Input Context :=
    projectFirst Context Indexed
  let indexed : Program _ _ Input Indexed :=
    projectSecond Context Indexed
  let pair : Program _ _ Input Pair :=
    (projectFirst Pair natBitEncoding).comp context
  let k : Program _ ℕ Input natBitEncoding :=
    (projectSecond Pair natBitEncoding).comp context
  let i : Program _ ℕ Input natBitEncoding :=
    (projectFirst natBitEncoding V).comp indexed
  let nodes : Program _ (List P.K) Input Row :=
    (projectFirst Row Row).comp pair
  let samples : Program _ (List P.K) Input Row :=
    (projectSecond Row Row).comp pair
  let basisRow := P.lagrangeCoefficientRowProgram.comp
    (i.fanout nodes)
  let basisCoefficient :=
    (selectFramedListGetD V 0).comp (k.fanout basisRow)
  let sample :=
    (selectFramedListGetD V 0).comp (i.fanout samples)
  exact P.multiplicationProgram.comp
    (basisCoefficient.fanout sample)

@[simp] theorem Presentation.lagrangeSampleCoefficientEntryProgram_run
    (nodes samples : List P.K) (k i : ℕ) (node : P.K) :
    P.lagrangeSampleCoefficientEntryProgram.run
      (((nodes, samples), k), (i, node)) =
        (P.lagrangeCoefficientRowProgram.run
          (i, nodes))[k]?.getD 0 *
          samples[i]?.getD 0 := by
  simp [Presentation.lagrangeSampleCoefficientEntryProgram]

/-- Sum all physical node contributions to one polynomial
coefficient. -/
noncomputable def Presentation.lagrangeSampleCoefficientProgram :
    Program ((List P.K × List P.K) × ℕ) P.K
      (prodBitEncoding
        (prodBitEncoding (listBitEncoding P.bitEncoding)
          (listBitEncoding P.bitEncoding)) natBitEncoding)
      P.bitEncoding := by
  let V := P.bitEncoding
  let Row := listBitEncoding V
  let Pair := prodBitEncoding Row Row
  let Context := prodBitEncoding Pair natBitEncoding
  let pair : Program _ _ Context Pair :=
    projectFirst Pair natBitEncoding
  let nodes : Program _ (List P.K) Context Row :=
    (projectFirst Row Row).comp pair
  exact P.fieldListSum.comp
    ((indexedRetainedWordRow
      P.lagrangeSampleCoefficientEntryProgram).comp
        ((Program.identity Context).fanout nodes))

@[simp] theorem Presentation.lagrangeSampleCoefficientProgram_run
    (nodes samples : List P.K) (k : ℕ) :
    P.lagrangeSampleCoefficientProgram.run
      ((nodes, samples), k) =
      (nodes.mapIdx fun i _ =>
        (P.lagrangeCoefficientRowProgram.run
          (i, nodes))[k]?.getD 0 *
          samples[i]?.getD 0).sum := by
  simp [Presentation.lagrangeSampleCoefficientProgram]

/-- The outer host prints exactly one coefficient for each framed
node. It carries the whole node/sample packet to every coefficient
client, while the current node value is only an iteration marker. -/
noncomputable def Presentation.lagrangeSamplePolynomialEntryProgram :
    Program ((List P.K × List P.K) × (ℕ × P.K)) P.K
      (prodBitEncoding
        (prodBitEncoding (listBitEncoding P.bitEncoding)
          (listBitEncoding P.bitEncoding))
        (prodBitEncoding natBitEncoding P.bitEncoding))
      P.bitEncoding := by
  let V := P.bitEncoding
  let Row := listBitEncoding V
  let Pair := prodBitEncoding Row Row
  let Indexed := prodBitEncoding natBitEncoding V
  let Input := prodBitEncoding Pair Indexed
  let pair : Program _ _ Input Pair :=
    projectFirst Pair Indexed
  let index : Program _ ℕ Input natBitEncoding :=
    (projectFirst natBitEncoding V).comp
      (projectSecond Pair Indexed)
  exact P.lagrangeSampleCoefficientProgram.comp
    (pair.fanout index)

@[simp] theorem Presentation.lagrangeSamplePolynomialEntryProgram_run
    (nodes samples : List P.K) (k : ℕ) (node : P.K) :
    P.lagrangeSamplePolynomialEntryProgram.run
      ((nodes, samples), (k, node)) =
      P.lagrangeSampleCoefficientProgram.run
        ((nodes, samples), k) := by
  rfl

/-- Source-paid standard-TM2 polynomial interpolation. The output
has exactly `nodes.length` ascending coefficient slots. -/
noncomputable def Presentation.lagrangeSamplePolynomialProgram :
    Program (List P.K × List P.K) (List P.K)
      (prodBitEncoding (listBitEncoding P.bitEncoding)
        (listBitEncoding P.bitEncoding))
      (listBitEncoding P.bitEncoding) := by
  let V := P.bitEncoding
  let Row := listBitEncoding V
  let Pair := prodBitEncoding Row Row
  let nodes : Program _ (List P.K) Pair Row :=
    projectFirst Row Row
  exact (indexedRetainedWordRow
    P.lagrangeSamplePolynomialEntryProgram).comp
      ((Program.identity Pair).fanout nodes)

@[simp] theorem Presentation.lagrangeSamplePolynomialProgram_run
    (nodes samples : List P.K) :
    P.lagrangeSamplePolynomialProgram.run (nodes, samples) =
      nodes.mapIdx fun k _ =>
        P.lagrangeSampleCoefficientProgram.run
          ((nodes, samples), k) := by
  simp [Presentation.lagrangeSamplePolynomialProgram]

end Undec.Core.Holant.Statement
