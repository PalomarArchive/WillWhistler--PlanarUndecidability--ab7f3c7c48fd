module

public import Undec.Core.Holant.Statement.DisjointUnion
public import Undec.Core.Holant.Statement.RawCodeEncoding
public import Undec.Core.Holant.Complexity.Structured.AdditionRow
public import Undec.Core.Holant.Complexity.Structured.Natural
public import Undec.Core.Holant.Complexity.Structured.FramedListAppend
public import Undec.Core.Holant.Complexity.Structured.ProductRouting
public import Undec.Core.Holant.Complexity.Structured.RetainedWordRow

/-!
# Finite machine for statement-code disjoint union

The bounded edge indices in a statement code encode as their natural values.
Erasing those bounds gives a numeric record with *identical* bytes. We build
its union from finite programs for natural addition, retained row maps, and
framed-list append, then transport the resulting TM2 certificate back to the
dependent statement code. This construction handles every raw code; validity
and planarity are separate semantic properties.
-/

@[expose] public section

namespace Undec.Core.Holant.Statement

open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

/-- A row with unchecked natural edge references. -/
abbrev NumericRow := ℕ × List ℕ

/-- A proof-free version of a bipartite statement code. -/
abbrev NumericCode := ℕ × (List NumericRow × List NumericRow)

abbrev numericRowBitEncoding : BitEncoding NumericRow :=
  prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)

abbrev numericCodeBitEncoding : BitEncoding NumericCode :=
  prodBitEncoding natBitEncoding
    (prodBitEncoding
      (listBitEncoding numericRowBitEncoding)
      (listBitEncoding numericRowBitEncoding))

/-- Drop the edge-bound proofs while retaining row order and labels. -/
def Row.toNumeric {e : ℕ} (row : Row e) : NumericRow :=
  (row.label, row.ports.map Fin.val)

/-- Drop all edge-bound proofs in a raw code. -/
def RawCode.toNumeric (code : RawCode) : NumericCode :=
  (code.edgeCount,
    (code.left.map Row.toNumeric,
      code.right.map Row.toNumeric))

theorem row_toNumeric_encode {e : ℕ} (row : Row e) :
    numericRowBitEncoding.encode row.toNumeric =
      (rowBitEncoding e).encode row := by
  change (prodBitEncoding natBitEncoding
      (listBitEncoding natBitEncoding)).encode
        (row.label, row.ports.map Fin.val) = _
  change _ = (prodBitEncoding natBitEncoding
      (listBitEncoding (finBitEncoding e))).encode
        (row.label, row.ports)
  rw [prodBitEncoding_encode, prodBitEncoding_encode]
  congr 1
  exact listBitEncoding_encode_map_of_encode_eq
    (finBitEncoding e) natBitEncoding Fin.val
    (fun _ => rfl) row.ports

theorem rawCode_toNumeric_encode (code : RawCode) :
    numericCodeBitEncoding.encode code.toNumeric =
      rawCodeBitEncoding.encode code := by
  change (prodBitEncoding natBitEncoding
      (prodBitEncoding
        (listBitEncoding numericRowBitEncoding)
        (listBitEncoding numericRowBitEncoding))).encode
      (code.edgeCount,
        (code.left.map Row.toNumeric,
          code.right.map Row.toNumeric)) = _
  change _ = (sigmaBitEncoding natBitEncoding
      (fun e =>
        prodBitEncoding
          (listBitEncoding (rowBitEncoding e))
          (listBitEncoding (rowBitEncoding e)))).encode
      ⟨code.edgeCount, (code.left, code.right)⟩
  have hleft := listBitEncoding_encode_map_of_encode_eq
      (rowBitEncoding code.edgeCount) numericRowBitEncoding
      Row.toNumeric (fun row => row_toNumeric_encode row)
      code.left
  have hright := listBitEncoding_encode_map_of_encode_eq
      (rowBitEncoding code.edgeCount) numericRowBitEncoding
      Row.toNumeric (fun row => row_toNumeric_encode row)
      code.right
  simp only [sigmaBitEncoding, prodBitEncoding_encode,
    bitstringEncoding_encode, hleft, hright]

/-- Shift the edge references in a numeric row. -/
def NumericRow.shift (offset : ℕ) (row : NumericRow) : NumericRow :=
  (row.1, row.2.map (offset + ·))

/-- Literal numeric specification of ordered disjoint union. -/
def NumericCode.disjointUnion (first second : NumericCode) : NumericCode :=
  (first.1 + second.1,
    (first.2.1 ++ second.2.1.map (NumericRow.shift first.1),
      first.2.2 ++ second.2.2.map (NumericRow.shift first.1)))

theorem row_toNumeric_castAdd {e f : ℕ} (row : Row e) :
    (row.mapEdges (Fin.castAdd f)).toNumeric = row.toNumeric := by
  simp [Row.toNumeric, Row.mapEdges, List.map_map, Function.comp_def]

theorem row_toNumeric_natAdd {e f : ℕ} (row : Row f) :
    (row.mapEdges (Fin.natAdd e)).toNumeric =
      row.toNumeric.shift e := by
  simp [Row.toNumeric, Row.mapEdges, NumericRow.shift,
    List.map_map, Function.comp_def]

theorem rawCode_toNumeric_disjointUnion (first second : RawCode) :
    (first.disjointUnion second).toNumeric =
      first.toNumeric.disjointUnion second.toNumeric := by
  simp [RawCode.toNumeric, RawCode.disjointUnion,
    NumericCode.disjointUnion, List.map_append, List.map_map,
    row_toNumeric_castAdd, row_toNumeric_natAdd,
    Function.comp_def]

/-- Finite program retaining a row's label while adding an edge offset to
every port reference. -/
noncomputable def numericRowShiftProgram :
    Program (ℕ × NumericRow) NumericRow
      (prodBitEncoding natBitEncoding numericRowBitEncoding)
      numericRowBitEncoding := by
  let getOffset := projectFirst natBitEncoding numericRowBitEncoding
  let getRow := projectSecond natBitEncoding numericRowBitEncoding
  let getLabel :=
    (projectFirst natBitEncoding
      (listBitEncoding natBitEncoding)).comp getRow
  let getPorts :=
    (projectSecond natBitEncoding
      (listBitEncoding natBitEncoding)).comp getRow
  let shiftedPorts := addOffset.comp (getOffset.fanout getPorts)
  exact (getLabel.fanout shiftedPorts).transport
    (fun input => input.2.shift input.1)
    (fun input => by
      rcases input with ⟨offset, ⟨label, ports⟩⟩
      simp [getLabel, getPorts, getRow, getOffset,
        shiftedPorts, NumericRow.shift])

/-- Apply a retained edge offset to every numeric row. -/
noncomputable def numericRowsShiftProgram :
    Program (ℕ × List NumericRow) (List NumericRow)
      (prodBitEncoding natBitEncoding
        (listBitEncoding numericRowBitEncoding))
      (listBitEncoding numericRowBitEncoding) :=
  retainedWordRow numericRowShiftProgram

/-- The natural edge count of a numeric code. -/
noncomputable def numericCountProgram :
    Program NumericCode ℕ
      numericCodeBitEncoding natBitEncoding :=
  projectFirst natBitEncoding
    (prodBitEncoding
      (listBitEncoding numericRowBitEncoding)
      (listBitEncoding numericRowBitEncoding))

/-- Either ordered vertex-row list of a numeric code. -/
noncomputable def numericSideProgram (side : Bool) :
    Program NumericCode (List NumericRow)
      numericCodeBitEncoding
      (listBitEncoding numericRowBitEncoding) := by
  let getSides :=
    projectSecond natBitEncoding
      (prodBitEncoding
        (listBitEncoding numericRowBitEncoding)
        (listBitEncoding numericRowBitEncoding))
  let getSide :=
    if side then
      projectSecond
        (listBitEncoding numericRowBitEncoding)
        (listBitEncoding numericRowBitEncoding)
    else
      projectFirst
        (listBitEncoding numericRowBitEncoding)
        (listBitEncoding numericRowBitEncoding)
  exact getSide.comp getSides

/-- One side of ordered union: keep the first list, shift the second, and
append the complete framed lists. -/
noncomputable def numericSideUnionProgram (side : Bool) :
    Program (NumericCode × NumericCode) (List NumericRow)
      (prodBitEncoding numericCodeBitEncoding numericCodeBitEncoding)
      (listBitEncoding numericRowBitEncoding) := by
  let getFirst :=
    projectFirst numericCodeBitEncoding numericCodeBitEncoding
  let getSecond :=
    projectSecond numericCodeBitEncoding numericCodeBitEncoding
  let firstCount := numericCountProgram.comp getFirst
  let firstRows := (numericSideProgram side).comp getFirst
  let secondRows := (numericSideProgram side).comp getSecond
  let shifted := numericRowsShiftProgram.comp
    (firstCount.fanout secondRows)
  exact (appendFramedList numericRowBitEncoding).comp
    (firstRows.fanout shifted)

/-- A complete structured program for disjoint union of numeric codes. All
constituents have audited finite TM2 witnesses. -/
noncomputable def numericDisjointUnionProgram :
    Program (NumericCode × NumericCode) NumericCode
      (prodBitEncoding numericCodeBitEncoding numericCodeBitEncoding)
      numericCodeBitEncoding := by
  let getFirst :=
    projectFirst numericCodeBitEncoding numericCodeBitEncoding
  let getSecond :=
    projectSecond numericCodeBitEncoding numericCodeBitEncoding
  let count := add.comp
    ((numericCountProgram.comp getFirst).fanout
      (numericCountProgram.comp getSecond))
  let sides :=
    (numericSideUnionProgram false).fanout
      (numericSideUnionProgram true)
  exact (count.fanout sides).transport
    (fun input => input.1.disjointUnion input.2)
    (fun input => by
      rcases input with ⟨⟨firstCount, ⟨firstLeft, firstRight⟩⟩,
        ⟨secondCount, ⟨secondLeft, secondRight⟩⟩⟩
      simp [count, sides, getFirst, getSecond,
        numericSideUnionProgram, numericRowsShiftProgram,
        numericRowShiftProgram, numericSideProgram,
        numericCountProgram, NumericCode.disjointUnion,
        NumericRow.shift])

/-- Exact equality between the numeric machine input and the dependent
statement input encodings. -/
theorem rawCode_disjointUnion_input_encode
    (first second : RawCode) :
    (prodBitEncoding numericCodeBitEncoding numericCodeBitEncoding).encode
        (first.toNumeric, second.toNumeric) =
      (prodBitEncoding rawCodeBitEncoding rawCodeBitEncoding).encode
        (first, second) := by
  change productFirstFrame
      (numericCodeBitEncoding.encode first.toNumeric) ++
        numericCodeBitEncoding.encode second.toNumeric =
    productFirstFrame (rawCodeBitEncoding.encode first) ++
      rawCodeBitEncoding.encode second
  rw [rawCode_toNumeric_encode, rawCode_toNumeric_encode]

/-- The numeric machine emits exactly the dependent union's bytes. -/
theorem rawCode_disjointUnion_output_encode
    (first second : RawCode) :
    numericCodeBitEncoding.encode
        (first.toNumeric.disjointUnion second.toNumeric) =
      rawCodeBitEncoding.encode (first.disjointUnion second) := by
  rw [← rawCode_toNumeric_disjointUnion]
  exact rawCode_toNumeric_encode _

/-- A genuine finite polynomial-time TM2 computes ordered disjoint union
under the decodable Boolean statement-code encoding. -/
theorem RawCode.disjointUnion_polytime :
    PolytimeComputable
      (prodBitEncoding rawCodeBitEncoding rawCodeBitEncoding)
      rawCodeBitEncoding
      (fun input : RawCode × RawCode =>
        input.1.disjointUnion input.2) := by
  exact PolytimeComputable.transport_encoding
    (inputMap := fun input : RawCode × RawCode =>
      (input.1.toNumeric, input.2.toNumeric))
    (rawFunction := fun input : NumericCode × NumericCode =>
      input.1.disjointUnion input.2)
    (function := fun input : RawCode × RawCode =>
      input.1.disjointUnion input.2)
    (fun input => rawCode_disjointUnion_input_encode input.1 input.2)
    (fun input => rawCode_disjointUnion_output_encode input.1 input.2)
    numericDisjointUnionProgram.polytime

/-- The same exact-encoding transport gives a polynomial result-size
certificate for unchecked raw union. -/
theorem RawCode.disjointUnion_polynomialOutputSize :
    PolynomialOutputSize
      (prodBitEncoding rawCodeBitEncoding rawCodeBitEncoding)
      rawCodeBitEncoding
      (fun input : RawCode × RawCode =>
        input.1.disjointUnion input.2) := by
  exact PolynomialOutputSize.transport_encoding
    (inputMap := fun input : RawCode × RawCode =>
      (input.1.toNumeric, input.2.toNumeric))
    (rawFunction := fun input : NumericCode × NumericCode =>
      input.1.disjointUnion input.2)
    (function := fun input : RawCode × RawCode =>
      input.1.disjointUnion input.2)
    (fun input => rawCode_disjointUnion_input_encode input.1 input.2)
    (fun input => rawCode_disjointUnion_output_encode input.1 input.2)
    numericDisjointUnionProgram.outputSize

end Undec.Core.Holant.Statement
