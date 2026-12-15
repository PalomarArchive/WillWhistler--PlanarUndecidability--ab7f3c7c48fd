module

public import Undec.Core.Holant.Statement.RelabelMachine
public import Undec.Core.Holant.Statement.RawCodeLabelRenamingValue

/-!
# Costed vertex-label lookup on raw bipartite codes

A pair of finite image tables reindexes the signature labels on the
left and right shores. Out-of-range labels use the total default-zero
lookup, so the numeric machine is defined on every input word.
For certified palette inclusions, all encountered lookups are valid.
The edge count, ports, and planar rotation system are unchanged.
-/

@[expose] public section

namespace Undec.Core.Holant.Statement

open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

local notation "labelTableEncoding" => listBitEncoding natBitEncoding
local notation "labelPairEncoding" => prodBitEncoding labelTableEncoding labelTableEncoding

/-- Change one numeric row's palette index and retain its ports. -/
def NumericRow.mapLabelTable (images : List ℕ)
    (row : NumericRow) : NumericRow :=
  (numericImage images row.1, row.2)

/-- Change both shores' numeric palette indices independently. -/
def NumericCode.mapLabelTables
    (leftImages rightImages : List ℕ)
    (code : NumericCode) : NumericCode :=
  (code.1,
    (code.2.1.map (NumericRow.mapLabelTable leftImages),
      code.2.2.map (NumericRow.mapLabelTable rightImages)))

/-- Total standard TM2 lookup for one framed numeric row. -/
noncomputable def numericRowLabelTableProgram :
    Program (List ℕ × NumericRow) NumericRow
      (prodBitEncoding labelTableEncoding numericRowBitEncoding)
      numericRowBitEncoding := by
  let images :=
    projectFirst labelTableEncoding numericRowBitEncoding
  let row :=
    projectSecond labelTableEncoding numericRowBitEncoding
  let label :=
    (projectFirst natBitEncoding labelTableEncoding).comp row
  let portsProgram :=
    (projectSecond natBitEncoding labelTableEncoding).comp row
  let mapped := numericImageProgram.comp (images.fanout label)
  exact (mapped.fanout portsProgram).transport
    (fun input => input.2.mapLabelTable input.1)
    (fun input => by
      rcases input with ⟨table, ⟨index, ports⟩⟩
      simp [images, row, label, portsProgram, mapped,
        NumericRow.mapLabelTable,
        numericImageProgram, numericImage])

/-- Total standard TM2 map over a framed side-row list. -/
noncomputable def numericRowsLabelTableProgram :
    Program (List ℕ × List NumericRow) (List NumericRow)
      (prodBitEncoding labelTableEncoding
        (listBitEncoding numericRowBitEncoding))
      (listBitEncoding numericRowBitEncoding) :=
  retainedWordRow numericRowLabelTableProgram

/-- A standard TM2 applies two physically supplied label tables to
every numeric row and copies the edge count. -/
noncomputable def numericCodeLabelTableProgram :
    Program ((List ℕ × List ℕ) × NumericCode) NumericCode
      (prodBitEncoding labelPairEncoding numericCodeBitEncoding)
      numericCodeBitEncoding := by
  let getTables :=
    projectFirst labelPairEncoding numericCodeBitEncoding
  let getCode :=
    projectSecond labelPairEncoding numericCodeBitEncoding
  let leftTable :=
    (projectFirst labelTableEncoding labelTableEncoding).comp getTables
  let rightTable :=
    (projectSecond labelTableEncoding labelTableEncoding).comp getTables
  let leftProgram := numericRowsLabelTableProgram.comp
    (leftTable.fanout ((numericSideProgram false).comp getCode))
  let rightProgram := numericRowsLabelTableProgram.comp
    (rightTable.fanout ((numericSideProgram true).comp getCode))
  let count := numericCountProgram.comp getCode
  exact (count.fanout (leftProgram.fanout rightProgram)).transport
    (fun input => input.2.mapLabelTables input.1.1 input.1.2)
    (fun input => by
      rcases input with ⟨⟨left, right⟩, ⟨edgeCount, ⟨leftRows, rightRows⟩⟩⟩
      simp [getTables, getCode, leftTable, rightTable,
        leftProgram, rightProgram, count,
        numericRowsLabelTableProgram,
        numericRowLabelTableProgram,
        numericCountProgram, numericSideProgram,
        NumericCode.mapLabelTables])

/-- Erasing edge-bound proofs commutes exactly with label-table lookup. -/
theorem RawCode.toNumeric_mapLabelTables
    (code : RawCode) (leftImages rightImages : List ℕ) :
    (code.mapLabels (numericImage leftImages)
      (numericImage rightImages)).toNumeric =
      code.toNumeric.mapLabelTables leftImages rightImages := by
  simp [RawCode.toNumeric, RawCode.mapLabels,
    NumericCode.mapLabelTables, NumericRow.mapLabelTable,
    Row.mapLabel, Row.toNumeric, List.map_map,
    Function.comp_def]

private theorem labelTables_input_encode
    (input : (List ℕ × List ℕ) × RawCode) :
    (prodBitEncoding labelPairEncoding numericCodeBitEncoding).encode
      (input.1, input.2.toNumeric) =
    (prodBitEncoding labelPairEncoding rawCodeBitEncoding).encode
      input := by
  change productFirstFrame ((labelPairEncoding).encode input.1) ++
      numericCodeBitEncoding.encode input.2.toNumeric =
    productFirstFrame ((labelPairEncoding).encode input.1) ++
      rawCodeBitEncoding.encode input.2
  rw [rawCode_toNumeric_encode]

private theorem labelTables_output_encode
    (input : (List ℕ × List ℕ) × RawCode) :
    numericCodeBitEncoding.encode
      (input.2.toNumeric.mapLabelTables input.1.1 input.1.2) =
    rawCodeBitEncoding.encode
      (input.2.mapLabels (numericImage input.1.1)
        (numericImage input.1.2)) := by
  rw [← RawCode.toNumeric_mapLabelTables]
  exact rawCode_toNumeric_encode _

/-- Source-paid polynomial time for physical label tables and arbitrary
raw codes, including nullary rows and parallel edges. -/
theorem RawCode.mapLabelTables_polytime :
    PolytimeComputable
      (prodBitEncoding labelPairEncoding rawCodeBitEncoding)
      rawCodeBitEncoding
      (fun input : (List ℕ × List ℕ) × RawCode =>
        input.2.mapLabels (numericImage input.1.1)
          (numericImage input.1.2)) := by
  exact PolytimeComputable.transport_encoding
    (inputMap := fun input : (List ℕ × List ℕ) × RawCode =>
      (input.1, input.2.toNumeric))
    (rawFunction := fun input : (List ℕ × List ℕ) × NumericCode =>
      input.2.mapLabelTables input.1.1 input.1.2)
    (function := fun input : (List ℕ × List ℕ) × RawCode =>
      input.2.mapLabels (numericImage input.1.1)
        (numericImage input.1.2))
    labelTables_input_encode labelTables_output_encode
    numericCodeLabelTableProgram.polytime

/-- The same program gives a polynomial bound on the complete output
code word, with both lookup tables charged to the input. -/
theorem RawCode.mapLabelTables_outputSize :
    PolynomialOutputSize
      (prodBitEncoding labelPairEncoding rawCodeBitEncoding)
      rawCodeBitEncoding
      (fun input : (List ℕ × List ℕ) × RawCode =>
        input.2.mapLabels (numericImage input.1.1)
          (numericImage input.1.2)) := by
  exact PolynomialOutputSize.transport_encoding
    (inputMap := fun input : (List ℕ × List ℕ) × RawCode =>
      (input.1, input.2.toNumeric))
    (rawFunction := fun input : (List ℕ × List ℕ) × NumericCode =>
      input.2.mapLabelTables input.1.1 input.1.2)
    (function := fun input : (List ℕ × List ℕ) × RawCode =>
      input.2.mapLabels (numericImage input.1.1)
        (numericImage input.1.2))
    labelTables_input_encode labelTables_output_encode
    numericCodeLabelTableProgram.outputSize

end Undec.Core.Holant.Statement
