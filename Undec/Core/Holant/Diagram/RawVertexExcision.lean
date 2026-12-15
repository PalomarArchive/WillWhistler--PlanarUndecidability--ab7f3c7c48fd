module

public import Undec.Core.Holant.Diagram.RawEncoding
public import Undec.Core.Holant.Encoding.IndexRemoval
public import Mathlib.Data.List.GetD
public import Mathlib.Data.List.Indexes

/-!
# Raw vertex excision

This module defines vertex excision directly on unchecked natural-number
diagram tables.  It fixes the proof-free syntax used by later
raw/dependent correctness and parser proofs:

- flags, pairing, and circles are retained;
- the selected arity and port row are deleted;
- surviving vertex attachment tags are compressed by `compressOne`;
- flags at the selected vertex become new boundary flags, appended in the
  selected port-row order.

The constructor is total on malformed inputs.  Its selected port row
defaults to the empty list, and `List.idxOf` gives a fixed position even
when an inconsistent attachment names a flag absent from that row.
Semantic correctness, parser preservation, effectivity, encoded size, and
bit-machine time are separate modules.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.RawShapeCode

open Undec.Core.Holant.Encoding.IndexRemoval

/-- Stable proof-free input format for raw vertex excision. -/
abbrev ExciseVertexInput := RawShapeCode × ℕ

/-- The selected raw ordered port row, defaulting to empty for an
out-of-range vertex request. -/
def vertexPortRow (code : RawShapeCode) (removedVertex : ℕ) :
    List ℕ :=
  code.portFlag.getD removedVertex []

/-- Transform one attachment entry during raw vertex excision.

The flag index is needed only when an attachment names the removed vertex:
its first occurrence in the selected ordered port row determines the new
appended boundary position. -/
def exciseAttachment
    (code : RawShapeCode) (removedVertex flag entry : ℕ) : ℕ :=
  if entry % 2 = 0 then
    if entry / 2 = removedVertex then
      2 * (code.boundaryCount +
        (code.vertexPortRow removedVertex).idxOf flag) + 1
    else
      2 * compressOne removedVertex (entry / 2)
  else
    entry

/-- Canonical raw-table excision of one named vertex. -/
def exciseVertex
    (code : RawShapeCode) (removedVertex : ℕ) : RawShapeCode :=
  let removedPorts := code.vertexPortRow removedVertex
  { flagCount := code.flagCount
    vertexCount := code.vertexCount - 1
    boundaryCount := code.boundaryCount + removedPorts.length
    attach :=
      code.attach.mapIdx
        (code.exciseAttachment removedVertex)
    pairing := code.pairing
    arity := eraseOne code.arity removedVertex
    portFlag := eraseOne code.portFlag removedVertex
    boundaryFlag := code.boundaryFlag ++ removedPorts
    circles := code.circles }

/-- Unary form of raw vertex excision on its stable external input type. -/
def exciseVertexFromInput
    (input : ExciseVertexInput) : RawShapeCode :=
  input.1.exciseVertex input.2

@[simp]
theorem exciseVertexFromInput_apply
    (code : RawShapeCode) (removedVertex : ℕ) :
    exciseVertexFromInput (code, removedVertex) =
      code.exciseVertex removedVertex :=
  rfl

@[simp]
theorem exciseVertex_flagCount
    (code : RawShapeCode) (removedVertex : ℕ) :
    (code.exciseVertex removedVertex).flagCount =
      code.flagCount :=
  rfl

@[simp]
theorem exciseVertex_vertexCount
    (code : RawShapeCode) (removedVertex : ℕ) :
    (code.exciseVertex removedVertex).vertexCount =
      code.vertexCount - 1 :=
  rfl

@[simp]
theorem exciseVertex_boundaryCount
    (code : RawShapeCode) (removedVertex : ℕ) :
    (code.exciseVertex removedVertex).boundaryCount =
      code.boundaryCount +
        (code.vertexPortRow removedVertex).length :=
  rfl

@[simp]
theorem exciseVertex_circles
    (code : RawShapeCode) (removedVertex : ℕ) :
    (code.exciseVertex removedVertex).circles =
      code.circles :=
  rfl

/-- An in-bounds selected port-row lookup returns the actual row. -/
theorem vertexPortRow_eq_getElem
    (code : RawShapeCode) (hsize : code.TablesWellSized)
    {removedVertex : ℕ}
    (hremoved : removedVertex < code.vertexCount) :
    code.vertexPortRow removedVertex =
      code.portFlag[removedVertex]'(by
        rw [hsize.vertexTables.2]
        exact hremoved) := by
  have htable : removedVertex < code.portFlag.length := by
    rw [hsize.vertexTables.2]
    exact hremoved
  exact
    List.getD_eq_getElem
      (l := code.portFlag) (d := []) htable

/-- On first-stage-valid tables, the selected port row has the declared
arity. -/
theorem vertexPortRow_length
    (code : RawShapeCode) (hsize : code.TablesWellSized)
    {removedVertex : ℕ}
    (hremoved : removedVertex < code.vertexCount) :
    (code.vertexPortRow removedVertex).length =
      code.arity[removedVertex]'(by
        rw [hsize.vertexTables.1]
        exact hremoved) := by
  have harity : removedVertex < code.arity.length := by
    rw [hsize.vertexTables.1]
    exact hremoved
  have hports : removedVertex < code.portFlag.length := by
    rw [hsize.vertexTables.2]
    exact hremoved
  have hzip :
      removedVertex <
        (code.arity.zip code.portFlag).length := by
    simp only [List.length_zip]
    rw [hsize.vertexTables.1,
      hsize.vertexTables.2]
    simpa using hremoved
  have hrow :=
    hsize.portRows
      ((code.arity.zip code.portFlag)[removedVertex]'hzip)
      (List.getElem_mem hzip)
  rw [List.getElem_zip] at hrow
  rw [code.vertexPortRow_eq_getElem hsize hremoved]
  exact hrow.1

/-- Under first-stage table bounds and an in-range selected vertex, every
raw table has its intended exact output length. -/
theorem exciseVertex_tableLengths
    (code : RawShapeCode) (hsize : code.TablesWellSized)
    {removedVertex : ℕ}
    (hremoved : removedVertex < code.vertexCount) :
    (code.exciseVertex removedVertex).attach.length =
        code.attach.length ∧
      (code.exciseVertex removedVertex).pairing.length =
        code.pairing.length ∧
      (code.exciseVertex removedVertex).arity.length =
        code.arity.length - 1 ∧
      (code.exciseVertex removedVertex).portFlag.length =
        code.portFlag.length - 1 ∧
      (code.exciseVertex removedVertex).boundaryFlag.length =
        code.boundaryFlag.length +
          (code.vertexPortRow removedVertex).length := by
  have harity : removedVertex < code.arity.length := by
    rw [hsize.vertexTables.1]
    exact hremoved
  have hports : removedVertex < code.portFlag.length := by
    rw [hsize.vertexTables.2]
    exact hremoved
  simp [exciseVertex,
    length_eraseOne code.arity harity,
    length_eraseOne code.portFlag hports]

/-- Valid raw vertex excision removes exactly one table item: the selected
arity entry.  The selected port row is moved, without duplication, to the
boundary table. -/
theorem exciseVertex_itemCount_add_one
    (code : RawShapeCode) (hsize : code.TablesWellSized)
    {removedVertex : ℕ}
    (hremoved : removedVertex < code.vertexCount) :
    (code.exciseVertex removedVertex).itemCount + 1 =
      code.itemCount := by
  obtain ⟨hattach, hpairing, harity, hports, hboundary⟩ :=
    code.exciseVertex_tableLengths hsize hremoved
  unfold itemCount
  rw [hattach, hpairing, harity, hboundary]
  simp only [exciseVertex]
  have hportSum :
      ((eraseOne code.portFlag removedVertex).map
          List.length).sum +
        (code.vertexPortRow removedVertex).length =
      (code.portFlag.map List.length).sum := by
    rw [← eraseOne_map List.length]
    rw [code.vertexPortRow_eq_getElem hsize hremoved]
    have hremovedMap :
        removedVertex <
          (code.portFlag.map List.length).length := by
      simpa [hsize.vertexTables.2] using hremoved
    simpa [code.vertexPortRow_eq_getElem hsize hremoved] using
      sum_eraseOne_add_getElem
        (code.portFlag.map List.length) hremovedMap
  have harityPositive : 1 ≤ code.arity.length := by
    rw [hsize.vertexTables.1]
    omega
  omega

end Undec.Core.Holant.Diagram.RawShapeCode
