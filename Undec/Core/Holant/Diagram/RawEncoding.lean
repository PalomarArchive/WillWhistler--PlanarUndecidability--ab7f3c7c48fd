module

public import Undec.Core.Holant.Encoding.List

/-!
# External encoding of raw half-edge tables

`RawShapeCode` stores prospective half-edge shape tables entirely as natural
numbers and lists, including malformed data. This module gives the proof-free
record its fixed-field nested-list bit encoding, exact size equation, and
first-stage structural validation predicate.

It deliberately has no dependency on typed or semantic diagrams. Conversion
to dependent `ShapeCode` lives in `Undec.Core.Holant.Diagram.Encoding`.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram

/-- Unchecked serialisable tables for an open half-edge shape. -/
structure RawShapeCode where
  /-- Prospective number of flags. -/
  flagCount : ℕ
  /-- Prospective number of internal vertices. -/
  vertexCount : ℕ
  /-- Prospective number of boundary positions. -/
  boundaryCount : ℕ
  /-- Attachment codes, one prospective entry per flag. -/
  attach : List ℕ
  /-- Pairing indices, one prospective entry per flag. -/
  pairing : List ℕ
  /-- Arity entries, one prospective entry per vertex. -/
  arity : List ℕ
  /-- Ordered port-index tables, one prospective list per vertex. -/
  portFlag : List (List ℕ)
  /-- Prospective boundary-flag indices. -/
  boundaryFlag : List ℕ
  /-- Number of free closed wires. -/
  circles : ℕ
  deriving DecidableEq

namespace RawShapeCode

/-- Fixed-field nested-list serialisation of unchecked shape tables.

The first eight outer entries have fixed meanings. Each scalar field is
stored as a singleton list; the remaining outer entries are the vertex port
tables. -/
def serialise (code : RawShapeCode) : List (List ℕ) :=
  [[code.flagCount], [code.vertexCount], [code.boundaryCount],
    [code.circles], code.attach, code.pairing, code.arity,
    code.boundaryFlag] ++ code.portFlag

/-- Parse the fixed-field nested-list representation. -/
def deserialise : List (List ℕ) → Option RawShapeCode
  | [flagCount] :: [vertexCount] :: [boundaryCount] :: [circles] ::
      attach :: pairing :: arity :: boundaryFlag :: portFlag =>
    some
      { flagCount := flagCount
        vertexCount := vertexCount
        boundaryCount := boundaryCount
        attach := attach
        pairing := pairing
        arity := arity
        portFlag := portFlag
        boundaryFlag := boundaryFlag
        circles := circles }
  | _ => none

/-- Parsing the canonical serialisation returns the original raw tables. -/
@[simp]
theorem deserialise_serialise (code : RawShapeCode) :
    deserialise code.serialise = some code := by
  simp [serialise, deserialise]

/-- Explicit self-delimiting bit encoding of unchecked half-edge tables. -/
def bitEncoding : BitEncoding RawShapeCode where
  encode code :=
    (listBitEncoding (listBitEncoding natBitEncoding)).encode
      code.serialise
  decode bits := do
    let fields ←
      (listBitEncoding (listBitEncoding natBitEncoding)).decode bits
    deserialise fields
  decode_encode code := by
    simp

@[simp]
theorem bitEncoding_encode (code : RawShapeCode) :
    bitEncoding.encode code =
      (listBitEncoding (listBitEncoding natBitEncoding)).encode
        code.serialise :=
  rfl

/-- Exact encoded length of raw half-edge tables in the nested-list
format. -/
@[simp]
theorem bitEncoding_size (code : RawShapeCode) :
    bitEncoding.size code =
      2 * listEncodingTokenCount
        (listBitEncoding natBitEncoding) code.serialise := by
  change
    (listBitEncoding (listBitEncoding natBitEncoding)).size
        code.serialise =
      2 * listEncodingTokenCount
        (listBitEncoding natBitEncoding) code.serialise
  exact
    listBitEncoding_size (listBitEncoding natBitEncoding)
      code.serialise

/-- Number of natural-number table entries, including the four scalar
fields, but before framing overhead. -/
def itemCount (code : RawShapeCode) : ℕ :=
  4 + code.attach.length + code.pairing.length +
    code.arity.length + code.boundaryFlag.length +
    (code.portFlag.map List.length).sum

/-- Whether one raw attachment entry denotes an in-bounds vertex or
boundary. Even entries encode vertices and odd entries encode boundaries. -/
def attachmentEntryInBounds (code : RawShapeCode) (entry : ℕ) : Prop :=
  (entry % 2 = 0 ∧ entry / 2 < code.vertexCount) ∨
    (entry % 2 = 1 ∧ entry / 2 < code.boundaryCount)

/-- The arity and port rows agree and every prospective port flag is in
bounds. -/
def portRowsWellSized (code : RawShapeCode) : Prop :=
  ∀ entry ∈ code.arity.zip code.portFlag,
    entry.2.length = entry.1 ∧
      ∀ flag ∈ entry.2, flag < code.flagCount

/-- First-stage structural validation of unchecked shape tables.

This predicate checks all table lengths and numeric bounds. It intentionally
does not yet check pairing involution, attachment completeness, or port
uniqueness; those belong to the dependent second validation stage. -/
structure TablesWellSized (code : RawShapeCode) : Prop where
  /-- One attachment entry per prospective flag. -/
  attachLength : code.attach.length = code.flagCount
  /-- Every attachment entry has the declared tag and bound. -/
  attachBounds :
    ∀ entry ∈ code.attach, attachmentEntryInBounds code entry
  /-- One in-bounds partner per prospective flag. -/
  pairingTable :
    code.pairing.length = code.flagCount ∧
      ∀ flag ∈ code.pairing, flag < code.flagCount
  /-- One arity and one port row per prospective vertex. -/
  vertexTables :
    code.arity.length = code.vertexCount ∧
      code.portFlag.length = code.vertexCount
  /-- Port row lengths and entries agree with the arity table. -/
  portRows : portRowsWellSized code
  /-- One in-bounds flag per prospective boundary position. -/
  boundaryTable :
    code.boundaryFlag.length = code.boundaryCount ∧
      ∀ flag ∈ code.boundaryFlag, flag < code.flagCount

/-- First-stage raw-table validation is decidable by finite computation. -/
instance instDecidableTablesWellSized (code : RawShapeCode) :
    Decidable code.TablesWellSized := by
  letI : DecidablePred (attachmentEntryInBounds code) :=
    fun entry => by
      unfold attachmentEntryInBounds
      infer_instance
  letI : Decidable (portRowsWellSized code) := by
    unfold portRowsWellSized
    infer_instance
  apply decidable_of_iff (
    code.attach.length = code.flagCount ∧
    (∀ entry ∈ code.attach, attachmentEntryInBounds code entry) ∧
    (code.pairing.length = code.flagCount ∧
      ∀ flag ∈ code.pairing, flag < code.flagCount) ∧
    (code.arity.length = code.vertexCount ∧
      code.portFlag.length = code.vertexCount) ∧
    portRowsWellSized code ∧
    (code.boundaryFlag.length = code.boundaryCount ∧
      ∀ flag ∈ code.boundaryFlag, flag < code.flagCount))
  constructor
  · rintro ⟨hattachLength, hattachBounds, hpairing, hvertices,
      hports, hboundary⟩
    exact
      { attachLength := hattachLength
        attachBounds := hattachBounds
        pairingTable := hpairing
        vertexTables := hvertices
        portRows := hports
        boundaryTable := hboundary }
  · intro h
    exact
      ⟨h.attachLength, h.attachBounds, h.pairingTable,
        h.vertexTables, h.portRows, h.boundaryTable⟩

/-- The serialisation has eight fixed outer fields followed by one entry per
prospective port table. -/
@[simp]
theorem serialise_length (code : RawShapeCode) :
    code.serialise.length = 8 + code.portFlag.length := by
  simp [serialise]
  omega

end RawShapeCode

end Undec.Core.Holant.Diagram
