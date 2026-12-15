module

public import Undec.Core.Holant.Statement.Relabel
public import Undec.Core.Holant.Statement.DisjointUnionMachine
public import Undec.Core.Holant.Complexity.Structured.FramedListSelect
public import Undec.Core.Holant.Complexity.Structured.ProductRouting
public import Undec.Core.Holant.Complexity.Structured.RetainedWordRow

/-!
# Finite machine for explicitly encoded edge relabeling

A permutation of `Fin e` is represented by the length-`e` list of its image
indices. The machine performs total, defaulted lookups on arbitrary numeric
tables. The certified input subtype guarantees that the resulting raw code is
exactly `RawCode.renameEdges` for the represented permutation.
-/

@[expose] public section

namespace Undec.Core.Holant.Statement

open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

local notation "imageListEncoding" => listBitEncoding natBitEncoding

/-- An unchecked numeric edge reference is mapped by a table, defaulting to
zero if the table is short. -/
def numericImage (images : List ℕ) (edge : ℕ) : ℕ :=
  images[edge]?.getD 0

/-- Apply a numeric image table to every port of one ordered row. -/
def NumericRow.relabel (images : List ℕ) (row : NumericRow) : NumericRow :=
  (row.1, row.2.map (numericImage images))

/-- Apply the same image table to both vertex classes. -/
def NumericCode.relabel (images : List ℕ) (code : NumericCode) : NumericCode :=
  (code.1,
    (code.2.1.map (NumericRow.relabel images),
      code.2.2.map (NumericRow.relabel images)))

/-- The existing finite framed-list selector supplies total numeric edge
lookup after exchanging its two input fields. -/
noncomputable def numericImageProgram :
    Program (List ℕ × ℕ) ℕ
      (prodBitEncoding imageListEncoding natBitEncoding)
      natBitEncoding :=
  (selectFramedListGetD natBitEncoding 0).comp
    (swapProduct imageListEncoding natBitEncoding)

/-- Retain a row label and map its ordered edge list through the table. -/
noncomputable def numericRowRelabelProgram :
    Program (List ℕ × NumericRow) NumericRow
      (prodBitEncoding imageListEncoding numericRowBitEncoding)
      numericRowBitEncoding := by
  let getImages :=
    projectFirst imageListEncoding numericRowBitEncoding
  let getRow :=
    projectSecond imageListEncoding numericRowBitEncoding
  let getLabel :=
    (projectFirst natBitEncoding
      (listBitEncoding natBitEncoding)).comp getRow
  let getPorts :=
    (projectSecond natBitEncoding
      (listBitEncoding natBitEncoding)).comp getRow
  let relabelPorts :=
    (retainedWordRow numericImageProgram).comp
      (getImages.fanout getPorts)
  exact (getLabel.fanout relabelPorts).transport
    (fun input => input.2.relabel input.1)
    (fun input => by
      rcases input with ⟨images, ⟨label, ports⟩⟩
      simp [getImages, getRow, getLabel, getPorts,
        relabelPorts, numericImageProgram,
        NumericRow.relabel, numericImage])

/-- Map the row transform over a complete side, retaining the image table. -/
noncomputable def numericRowsRelabelProgram :
    Program (List ℕ × List NumericRow) (List NumericRow)
      (prodBitEncoding imageListEncoding
        (listBitEncoding numericRowBitEncoding))
      (listBitEncoding numericRowBitEncoding) :=
  retainedWordRow numericRowRelabelProgram

/-- Both ordered row lists are transformed while the edge count is copied. -/
noncomputable def numericCodeRelabelProgram :
    Program (List ℕ × NumericCode) NumericCode
      (prodBitEncoding imageListEncoding numericCodeBitEncoding)
      numericCodeBitEncoding := by
  let getImages :=
    projectFirst imageListEncoding numericCodeBitEncoding
  let getCode :=
    projectSecond imageListEncoding numericCodeBitEncoding
  let getCount := numericCountProgram.comp getCode
  let left := numericRowsRelabelProgram.comp
    (getImages.fanout ((numericSideProgram false).comp getCode))
  let right := numericRowsRelabelProgram.comp
    (getImages.fanout ((numericSideProgram true).comp getCode))
  exact (getCount.fanout (left.fanout right)).transport
    (fun input => input.2.relabel input.1)
    (fun input => by
      rcases input with
        ⟨images, ⟨count, ⟨leftRows, rightRows⟩⟩⟩
      simp [getImages, getCode, getCount, left, right,
        numericRowsRelabelProgram, numericRowRelabelProgram,
        numericSideProgram, numericCountProgram,
        NumericCode.relabel, NumericRow.relabel])

/-- A statement code and an explicit table of the images of all its edge
indices. The certificate says that the table represents a permutation. -/
structure RawRelabelRequest where
  code : RawCode
  images : List ℕ
  valid :
    ∃ rename : Equiv.Perm (Fin code.edgeCount),
      images = List.ofFn (fun edge : Fin code.edgeCount =>
        (rename edge).val)

/-- The represented permutation is unique; choosing it only supplies a
convenient mathematical specification of the machine's result. -/
noncomputable def RawRelabelRequest.permutation
    (input : RawRelabelRequest) :
    Equiv.Perm (Fin input.code.edgeCount) :=
  Classical.choose input.valid

noncomputable def RawRelabelRequest.relabel
    (input : RawRelabelRequest) : RawCode :=
  input.code.renameEdges input.permutation

/-- A decodable representation of the certified table and raw code. The
finite machine reads the pair bytes directly; the decoder need not decide
permutation validity in polynomial time. -/
noncomputable def rawRelabelRequestBitEncoding :
    BitEncoding RawRelabelRequest := by
  classical
  let base :=
    prodBitEncoding imageListEncoding rawCodeBitEncoding
  exact
    { encode input := base.encode (input.images, input.code)
      decode bits := do
        let (images, code) ← base.decode bits
        if h : ∃ rename : Equiv.Perm (Fin code.edgeCount),
            images = List.ofFn (fun edge : Fin code.edgeCount =>
              (rename edge).val) then
          some ⟨code, images, h⟩
        else none
      decode_encode := by
        intro input
        rcases input with ⟨code, images, valid⟩
        change (do
          let (images', code') ← base.decode
            (base.encode (images, code))
          if h : ∃ rename : Equiv.Perm (Fin code'.edgeCount),
              images' = List.ofFn
                (fun edge : Fin code'.edgeCount =>
                  (rename edge).val) then
            some (RawRelabelRequest.mk code' images' h)
          else none) = some (RawRelabelRequest.mk code images valid)
        rw [base.decode_encode]
        simp [valid] }

theorem numericImage_ofFn {e : ℕ}
    (rename : Equiv.Perm (Fin e)) (edge : Fin e) :
    numericImage
        (List.ofFn (fun index : Fin e => (rename index).val))
        edge.val = (rename edge).val := by
  simp [numericImage]

/-- An image table determines at most one edge permutation. -/
theorem edgePermutation_unique_of_images {e : ℕ}
    (images : List ℕ)
    (first second : Equiv.Perm (Fin e))
    (hfirst : images = List.ofFn
      (fun edge : Fin e => (first edge).val))
    (hsecond : images = List.ofFn
      (fun edge : Fin e => (second edge).val)) :
    first = second := by
  apply Equiv.ext
  intro edge
  apply Fin.ext
  calc
    (first edge).val = numericImage images edge.val := by
      rw [hfirst]
      exact (numericImage_ofFn first edge).symm
    _ = (second edge).val := by
      rw [hsecond]
      exact numericImage_ofFn second edge

/-- Encode a mathematical edge permutation by its concrete image table. -/
def RawRelabelRequest.ofPermutation
    (code : RawCode)
    (rename : Equiv.Perm (Fin code.edgeCount)) :
    RawRelabelRequest where
  code := code
  images := List.ofFn
    (fun edge : Fin code.edgeCount => (rename edge).val)
  valid := ⟨rename, rfl⟩

theorem RawRelabelRequest.permutation_ofPermutation
    (code : RawCode)
    (rename : Equiv.Perm (Fin code.edgeCount)) :
    (RawRelabelRequest.ofPermutation code rename).permutation =
      rename := by
  apply edgePermutation_unique_of_images
    (RawRelabelRequest.ofPermutation code rename).images
  · exact Classical.choose_spec
      (RawRelabelRequest.ofPermutation code rename).valid
  · rfl

@[simp] theorem RawRelabelRequest.relabel_ofPermutation
    (code : RawCode)
    (rename : Equiv.Perm (Fin code.edgeCount)) :
    (RawRelabelRequest.ofPermutation code rename).relabel =
      code.renameEdges rename := by
  rw [RawRelabelRequest.relabel,
    RawRelabelRequest.permutation_ofPermutation]
  rfl

theorem row_toNumeric_renameEdges {e : ℕ}
    (rename : Equiv.Perm (Fin e)) (row : Row e) :
    (row.mapEdges rename).toNumeric =
      row.toNumeric.relabel
        (List.ofFn (fun edge : Fin e => (rename edge).val)) := by
  simp [Row.toNumeric, Row.mapEdges, NumericRow.relabel,
    List.map_map, Function.comp_def, numericImage_ofFn]

theorem rawCode_toNumeric_renameEdges (code : RawCode)
    (rename : Equiv.Perm (Fin code.edgeCount)) :
    (code.renameEdges rename).toNumeric =
      code.toNumeric.relabel
        (List.ofFn (fun edge : Fin code.edgeCount =>
          (rename edge).val)) := by
  simp [RawCode.toNumeric, RawCode.renameEdges,
    NumericCode.relabel, List.map_map, Function.comp_def,
    row_toNumeric_renameEdges]

theorem rawRelabelRequest_input_encode
    (input : RawRelabelRequest) :
    (prodBitEncoding imageListEncoding numericCodeBitEncoding).encode
        (input.images, input.code.toNumeric) =
      rawRelabelRequestBitEncoding.encode input := by
  change productFirstFrame ((imageListEncoding).encode input.images) ++
      numericCodeBitEncoding.encode input.code.toNumeric =
    productFirstFrame ((imageListEncoding).encode input.images) ++
      rawCodeBitEncoding.encode input.code
  rw [rawCode_toNumeric_encode]

theorem rawRelabelRequest_output_encode
    (input : RawRelabelRequest) :
    numericCodeBitEncoding.encode
        (input.code.toNumeric.relabel input.images) =
      rawCodeBitEncoding.encode input.relabel := by
  have himages := Classical.choose_spec input.valid
  change input.images = List.ofFn
    (fun edge : Fin input.code.edgeCount =>
      (input.permutation edge).val) at himages
  rw [himages, ← rawCode_toNumeric_renameEdges]
  exact rawCode_toNumeric_encode _

/-- A standard finite polynomial-time TM2 performs arbitrary certified
edge permutations supplied as image tables. -/
theorem RawRelabelRequest.relabel_polytime :
    PolytimeComputable
      rawRelabelRequestBitEncoding rawCodeBitEncoding
      RawRelabelRequest.relabel := by
  exact PolytimeComputable.transport_encoding
    (inputMap := fun input : RawRelabelRequest =>
      (input.images, input.code.toNumeric))
    (rawFunction := fun input : List ℕ × NumericCode =>
      input.2.relabel input.1)
    (function := RawRelabelRequest.relabel)
    rawRelabelRequest_input_encode
    rawRelabelRequest_output_encode
    numericCodeRelabelProgram.polytime

/-- Encoded output growth follows from the same exact-bit transport. -/
theorem RawRelabelRequest.relabel_polynomialOutputSize :
    PolynomialOutputSize
      rawRelabelRequestBitEncoding rawCodeBitEncoding
      RawRelabelRequest.relabel := by
  exact PolynomialOutputSize.transport_encoding
    (inputMap := fun input : RawRelabelRequest =>
      (input.images, input.code.toNumeric))
    (rawFunction := fun input : List ℕ × NumericCode =>
      input.2.relabel input.1)
    (function := RawRelabelRequest.relabel)
    rawRelabelRequest_input_encode
    rawRelabelRequest_output_encode
    numericCodeRelabelProgram.outputSize

end Undec.Core.Holant.Statement
