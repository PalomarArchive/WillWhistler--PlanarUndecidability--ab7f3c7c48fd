module

public import Undec.Core.Holant.Diagram.RawEncoding
public import Undec.Core.Holant.Encoding.IndexRemoval
public import Mathlib.Data.List.GetD

/-!
# Raw pair gluing

This module defines pair gluing directly on unchecked natural-number diagram
tables.  It fixes the concrete syntax which later correctness and effectivity
modules must audit:

- the two named boundary rows and their two boundary flags are deleted in
  increasing survivor order;
- surviving boundary and flag indices are compressed by
  `IndexRemoval.compressTwo`;
- distinct incident edges are rewired through their far endpoints;
- an edge directly joining the removed boundary flags becomes one free
  circle.

The constructor is total on malformed inputs by using zero as the default for
out-of-range table lookup.  The theorems in this file assert only exact
structural growth under explicit first-stage bounds and distinctness
hypotheses.  Parser preservation, semantic correctness, proof-level
effectivity, and bit-machine time belong to separate modules.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.RawShapeCode

open Undec.Core.Holant.Encoding.IndexRemoval

/-- Stable proof-free input format for raw pair gluing: a raw diagram and
the ordered pair of boundary positions to glue. -/
abbrev GluePairInput := RawShapeCode × (ℕ × ℕ)

/-- Raw flag index stored at a boundary position, defaulting to zero on a
malformed out-of-range request. -/
def boundaryFlagIndex (code : RawShapeCode) (boundary : ℕ) : ℕ :=
  code.boundaryFlag.getD boundary 0

/-- Raw partner index stored at a flag position, defaulting to zero on a
malformed out-of-range request. -/
def partnerIndex (code : RawShapeCode) (flag : ℕ) : ℕ :=
  code.pairing.getD flag 0

/-- Reindex one raw attachment after deleting two boundary positions.
Vertex tags are unchanged; odd boundary tags are compressed. -/
def compressBoundaryAttachment
    (firstBoundary secondBoundary entry : ℕ) : ℕ :=
  if entry % 2 = 0 then
    entry
  else
    2 * compressTwo firstBoundary secondBoundary (entry / 2) + 1

/-- Boundary-tag compression never increases its raw natural-number
payload, including on malformed attachment codes. -/
theorem compressBoundaryAttachment_le
    (firstBoundary secondBoundary entry : ℕ) :
    compressBoundaryAttachment
        firstBoundary secondBoundary entry ≤ entry := by
  unfold compressBoundaryAttachment
  split
  · exact Nat.le_refl _
  · have hmod : entry % 2 = 1 := by omega
    have hdecomp := Nat.mod_add_div entry 2
    have hcompress :
        compressTwo firstBoundary secondBoundary (entry / 2) ≤
          entry / 2 :=
      compressTwo_le _ _ _
    omega

/-- Rewire one old partner index through the far endpoints of the two
removed boundary edges. -/
def rewirePartner
    (firstFlag secondFlag firstFar secondFar partner : ℕ) : ℕ :=
  if partner = firstFlag then
    secondFar
  else if partner = secondFlag then
    firstFar
  else
    partner

/-- Canonical raw-table pair gluing at two named boundary positions. -/
def gluePair
    (code : RawShapeCode)
    (firstBoundary secondBoundary : ℕ) : RawShapeCode :=
  let firstFlag := code.boundaryFlagIndex firstBoundary
  let secondFlag := code.boundaryFlagIndex secondBoundary
  let firstFar := code.partnerIndex firstFlag
  let secondFar := code.partnerIndex secondFlag
  { flagCount := code.flagCount - 2
    vertexCount := code.vertexCount
    boundaryCount := code.boundaryCount - 2
    attach :=
      (eraseTwo code.attach firstFlag secondFlag).map
        (compressBoundaryAttachment firstBoundary secondBoundary)
    pairing :=
      (eraseTwo
          (code.pairing.map
            (rewirePartner firstFlag secondFlag firstFar secondFar))
          firstFlag secondFlag).map
        (compressTwo firstFlag secondFlag)
    arity := code.arity
    portFlag :=
      code.portFlag.map
        (List.map (compressTwo firstFlag secondFlag))
    boundaryFlag :=
      (eraseTwo code.boundaryFlag firstBoundary secondBoundary).map
        (compressTwo firstFlag secondFlag)
    circles :=
      if firstFar = secondFlag then code.circles + 1
      else code.circles }

/-- Unary form of canonical raw pair gluing on its stable external input
type.  Effectivity and representation-size theorems use this exact function,
so their endpoints cannot silently disagree about argument order. -/
def gluePairFromInput (input : GluePairInput) : RawShapeCode :=
  input.1.gluePair input.2.1 input.2.2

@[simp]
theorem gluePairFromInput_apply
    (code : RawShapeCode) (firstBoundary secondBoundary : ℕ) :
    gluePairFromInput
        (code, (firstBoundary, secondBoundary)) =
      code.gluePair firstBoundary secondBoundary :=
  rfl

@[simp]
theorem gluePair_flagCount
    (code : RawShapeCode) (firstBoundary secondBoundary : ℕ) :
    (code.gluePair firstBoundary secondBoundary).flagCount =
      code.flagCount - 2 :=
  rfl

@[simp]
theorem gluePair_vertexCount
    (code : RawShapeCode) (firstBoundary secondBoundary : ℕ) :
    (code.gluePair firstBoundary secondBoundary).vertexCount =
      code.vertexCount :=
  rfl

@[simp]
theorem gluePair_boundaryCount
    (code : RawShapeCode) (firstBoundary secondBoundary : ℕ) :
    (code.gluePair firstBoundary secondBoundary).boundaryCount =
      code.boundaryCount - 2 :=
  rfl

/-- A first-stage-valid boundary lookup returns an in-bounds flag index. -/
theorem boundaryFlagIndex_lt
    (code : RawShapeCode) (hsize : code.TablesWellSized)
    {boundary : ℕ} (hboundary : boundary < code.boundaryCount) :
    code.boundaryFlagIndex boundary < code.flagCount := by
  have htable : boundary < code.boundaryFlag.length := by
    rw [hsize.boundaryTable.1]
    exact hboundary
  rw [boundaryFlagIndex,
    List.getD_eq_getElem (l := code.boundaryFlag) (d := 0) htable]
  exact
    hsize.boundaryTable.2 code.boundaryFlag[boundary]
      (List.getElem_mem htable)

/-- A first-stage-valid partner lookup at an in-bounds flag returns another
in-bounds flag. -/
theorem partnerIndex_lt
    (code : RawShapeCode) (hsize : code.TablesWellSized)
    {flag : ℕ} (hflag : flag < code.flagCount) :
    code.partnerIndex flag < code.flagCount := by
  have htable : flag < code.pairing.length := by
    rw [hsize.pairingTable.1]
    exact hflag
  rw [partnerIndex,
    List.getD_eq_getElem (l := code.pairing) (d := 0) htable]
  exact
    hsize.pairingTable.2 code.pairing[flag]
      (List.getElem_mem htable)

/-- Under first-stage table bounds and distinct selected boundary flags,
every table length changes by its intended exact amount. -/
theorem gluePair_tableLengths
    (code : RawShapeCode) (hsize : code.TablesWellSized)
    {firstBoundary secondBoundary : ℕ}
    (hfirstBoundary : firstBoundary < code.boundaryCount)
    (hsecondBoundary : secondBoundary < code.boundaryCount)
    (hboundariesDistinct : firstBoundary ≠ secondBoundary)
    (hflagsDistinct :
      code.boundaryFlagIndex firstBoundary ≠
        code.boundaryFlagIndex secondBoundary) :
    (code.gluePair firstBoundary secondBoundary).attach.length =
        code.attach.length - 2 ∧
      (code.gluePair firstBoundary secondBoundary).pairing.length =
        code.pairing.length - 2 ∧
      (code.gluePair firstBoundary secondBoundary).arity.length =
        code.arity.length ∧
      (code.gluePair firstBoundary secondBoundary).portFlag.length =
        code.portFlag.length ∧
      (code.gluePair firstBoundary secondBoundary).boundaryFlag.length =
        code.boundaryFlag.length - 2 := by
  have hfirstFlag :=
    boundaryFlagIndex_lt code hsize hfirstBoundary
  have hsecondFlag :=
    boundaryFlagIndex_lt code hsize hsecondBoundary
  have hfirstAttach :
      code.boundaryFlagIndex firstBoundary < code.attach.length := by
    rw [hsize.attachLength]
    exact hfirstFlag
  have hsecondAttach :
      code.boundaryFlagIndex secondBoundary < code.attach.length := by
    rw [hsize.attachLength]
    exact hsecondFlag
  have hfirstPairing :
      code.boundaryFlagIndex firstBoundary < code.pairing.length := by
    rw [hsize.pairingTable.1]
    exact hfirstFlag
  have hsecondPairing :
      code.boundaryFlagIndex secondBoundary < code.pairing.length := by
    rw [hsize.pairingTable.1]
    exact hsecondFlag
  have hfirstBoundaryTable :
      firstBoundary < code.boundaryFlag.length := by
    rw [hsize.boundaryTable.1]
    exact hfirstBoundary
  have hsecondBoundaryTable :
      secondBoundary < code.boundaryFlag.length := by
    rw [hsize.boundaryTable.1]
    exact hsecondBoundary
  constructor
  · simp only [gluePair, List.length_map]
    exact
      length_eraseTwo code.attach hfirstAttach hsecondAttach
        hflagsDistinct
  constructor
  · simp only [gluePair, List.length_map]
    simpa using
      length_eraseTwo
        (code.pairing.map
          (rewirePartner
            (code.boundaryFlagIndex firstBoundary)
            (code.boundaryFlagIndex secondBoundary)
            (code.partnerIndex
              (code.boundaryFlagIndex firstBoundary))
            (code.partnerIndex
              (code.boundaryFlagIndex secondBoundary))))
        (by simpa using hfirstPairing)
        (by simpa using hsecondPairing)
        hflagsDistinct
  constructor
  · rfl
  constructor
  · simp [gluePair]
  · simp only [gluePair, List.length_map]
    exact
      length_eraseTwo code.boundaryFlag
        hfirstBoundaryTable hsecondBoundaryTable
        hboundariesDistinct

/-- Raw pair gluing deletes exactly six table entries: two attachment rows,
two pairing rows, and two boundary-flag rows.  Port and arity payloads are
preserved. -/
theorem gluePair_itemCount_add_six
    (code : RawShapeCode) (hsize : code.TablesWellSized)
    {firstBoundary secondBoundary : ℕ}
    (hfirstBoundary : firstBoundary < code.boundaryCount)
    (hsecondBoundary : secondBoundary < code.boundaryCount)
    (hboundariesDistinct : firstBoundary ≠ secondBoundary)
    (hflagsDistinct :
      code.boundaryFlagIndex firstBoundary ≠
        code.boundaryFlagIndex secondBoundary) :
    (code.gluePair firstBoundary secondBoundary).itemCount + 6 =
      code.itemCount := by
  obtain ⟨hattach, hpairing, harity, hports, hboundary⟩ :=
    gluePair_tableLengths code hsize hfirstBoundary hsecondBoundary
      hboundariesDistinct hflagsDistinct
  unfold itemCount
  rw [hattach, hpairing, harity, hboundary]
  simp only [gluePair, List.map_map]
  have hportSums :
      (code.portFlag.map
          (List.length ∘
            List.map
              (compressTwo
                (code.boundaryFlagIndex firstBoundary)
                (code.boundaryFlagIndex secondBoundary)))).sum =
        (code.portFlag.map List.length).sum := by
    simp [Function.comp_def]
  rw [hportSums]
  have hfirstFlag :=
    boundaryFlagIndex_lt code hsize hfirstBoundary
  have hsecondFlag :=
    boundaryFlagIndex_lt code hsize hsecondBoundary
  have hattachAtLeast :
      2 ≤ code.attach.length := by
    rw [hsize.attachLength]
    omega
  have hpairingAtLeast :
      2 ≤ code.pairing.length := by
    rw [hsize.pairingTable.1]
    simpa [hsize.attachLength] using hattachAtLeast
  have hboundaryAtLeast :
      2 ≤ code.boundaryFlag.length := by
    rw [hsize.boundaryTable.1]
    omega
  omega

end Undec.Core.Holant.Diagram.RawShapeCode
