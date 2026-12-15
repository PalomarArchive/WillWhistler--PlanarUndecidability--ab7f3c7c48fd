module

public import Undec.Core.Holant.Bridge.ChallengePaletteClosedRecoveryStart
public import Undec.Core.Holant.Encoding.FiniteSigmaEnumeration
public import Undec.Core.Holant.Statement.RawCodeSizeUpper

/-!
# Reify a closed side-tagged code as ordered bipartite rows

The false-side ordered ports name edges. The matching identifies the
true-side port with the same edge name. Each surviving vertex becomes one
row with its original palette label. The row's port list reverses the
shape's physical order, matching `closedPaletteSignature` and the direct
statement-to-shape encoding. The row and edge enumerations and matching
search are executable Lean definitions. Their polynomial-time bit-machine
implementation is proved in `ChallengePaletteRawRecoveryOfficialMachine`.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Diagram

/-- Enumerate the vertices of one colour in increasing numeric order. -/
def labelledSideVertexEquiv
    (code : LabelledCode (fun _ => Bool × ℕ)) (side : Bool) :
    {vertex : Fin code.shape.vertexCount //
      labelledVertexSide code vertex = side} ≃
      Fin (Fintype.card
        {vertex : Fin code.shape.vertexCount //
          labelledVertexSide code vertex = side}) := by
  exact (Fintype.orderIsoFinOfCardEq
    {vertex : Fin code.shape.vertexCount //
      labelledVertexSide code vertex = side} rfl).symm.toEquiv

/-- Ordered row of a false-side vertex, using its own ports as edge names
in the statement's reversed physical port convention. -/
def recoverFalseRow
    (code : LabelledCode (fun _ => Bool × ℕ))
    (vertex : {vertex : Fin code.shape.vertexCount //
      labelledVertexSide code vertex = false}) :
    Row (code.shape.bipartiteEdgeCount (labelledVertexSide code)) where
  label := (code.signatureCode vertex.val).2
  ports := List.ofFn fun port : Fin (code.shape.arity vertex.val) =>
    (code.shape.leftEdgeNumbering (labelledVertexSide code))
      ⟨vertex, Fin.rev port⟩

/-- Ordered row of a true-side vertex; the inverse matching gives the
same edge names as on the false side. -/
def recoverTrueRow
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (hclosed : code.shape.boundaryCount = 0)
    (hbipartite : BipartiteEdges code)
    (vertex : {vertex : Fin code.shape.vertexCount //
      labelledVertexSide code vertex = true}) :
    Row (code.shape.bipartiteEdgeCount (labelledVertexSide code)) where
  label := (code.signatureCode vertex.val).2
  ports := List.ofFn fun port : Fin (code.shape.arity vertex.val) =>
    (code.shape.rightEdgeNumbering hwell
      (labelledVertexSide code) hclosed hbipartite)
      ⟨vertex, Fin.rev port⟩

/-- An explicit finite `RawCode` built from a closed bipartite labelled
shape. Vertices remain on their tagged sides; their within-side order is
the chosen finite enumeration. -/
def recoverClosedRawCode
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (hclosed : code.shape.boundaryCount = 0)
    (hbipartite : BipartiteEdges code) : RawCode where
  edgeCount := code.shape.bipartiteEdgeCount (labelledVertexSide code)
  left := List.ofFn fun index : Fin (Fintype.card
      {vertex : Fin code.shape.vertexCount //
        labelledVertexSide code vertex = false}) =>
    recoverFalseRow code
      ((labelledSideVertexEquiv code false).symm index)
  right := List.ofFn fun index : Fin (Fintype.card
      {vertex : Fin code.shape.vertexCount //
        labelledVertexSide code vertex = true}) =>
    recoverTrueRow code hwell hclosed hbipartite
      ((labelledSideVertexEquiv code true).symm index)

/-- A recovered false-side row/port position is exactly one edge name. -/
def recoveredFalsePositionEquiv
    (code : LabelledCode (fun _ => Bool × ℕ)) :
    (Σ index : Fin (Fintype.card
        {vertex : Fin code.shape.vertexCount //
          labelledVertexSide code vertex = false}),
      Fin (code.shape.arity
        ((labelledSideVertexEquiv code false).symm index).val)) ≃
      Fin (code.shape.bipartiteEdgeCount (labelledVertexSide code)) :=
  ((Equiv.sigmaCongrRight (fun _row => Fin.revPerm)).trans
    ((labelledSideVertexEquiv code false).symm.sigmaCongrLeft
      (β := fun vertex => Fin (code.shape.arity vertex.val)))).trans
      (code.shape.leftEdgeNumbering (labelledVertexSide code))

/-- A recovered true-side row/port position is exactly one edge name. -/
def recoveredTruePositionEquiv
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (hclosed : code.shape.boundaryCount = 0)
    (hbipartite : BipartiteEdges code) :
    (Σ index : Fin (Fintype.card
        {vertex : Fin code.shape.vertexCount //
          labelledVertexSide code vertex = true}),
      Fin (code.shape.arity
        ((labelledSideVertexEquiv code true).symm index).val)) ≃
      Fin (code.shape.bipartiteEdgeCount (labelledVertexSide code)) :=
  ((Equiv.sigmaCongrRight (fun _row => Fin.revPerm)).trans
    ((labelledSideVertexEquiv code true).symm.sigmaCongrLeft
      (β := fun vertex => Fin (code.shape.arity vertex.val)))).trans
      (code.shape.rightEdgeNumbering hwell
        (labelledVertexSide code) hclosed hbipartite)

/-- Recovered false-side rows use an existing palette entry at the exact
arity of their ordered port list. -/
theorem recoverFalseRow_valid
    {K : Type} {d : ℕ} (palette : Palette K d)
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hsupported : PaletteSupported palette code)
    (vertex : {vertex : Fin code.shape.vertexCount //
      labelledVertexSide code vertex = false}) :
    (recoverFalseRow code vertex).Valid palette.left := by
  obtain ⟨index, hindex, harity⟩ :
      ∃ index : Fin palette.left.length,
        index.val = (code.signatureCode vertex.val).2 ∧
          (palette.left.get index).arity =
            code.shape.arity vertex.val := by
    have hside : (code.signatureCode vertex.val).1 = false :=
      vertex.property
    have hvalid := hsupported vertex.val
    unfold PaletteLabelValid at hvalid
    rw [hside] at hvalid
    simp [paletteSide] at hvalid
    exact hvalid
  have hlabel :
      (recoverFalseRow code vertex).label < palette.left.length := by
    change (code.signatureCode vertex.val).2 < palette.left.length
    rw [← hindex]
    exact index.isLt
  refine ⟨hlabel, ?_⟩
  have hlen : (recoverFalseRow code vertex).ports.length =
      code.shape.arity vertex.val := by
    change (List.ofFn fun port : Fin (code.shape.arity vertex.val) =>
      (code.shape.leftEdgeNumbering (labelledVertexSide code))
        ⟨vertex, Fin.rev port⟩).length = _
    exact List.length_ofFn
  have hsame :
      (⟨(recoverFalseRow code vertex).label, hlabel⟩ :
        Fin palette.left.length) = index :=
    Fin.ext hindex.symm
  rw [hlen]
  rw [hsame]
  exact harity.symm

/-- Recovered true-side rows use an existing palette entry at the exact
arity of their ordered port list. -/
theorem recoverTrueRow_valid
    {K : Type} {d : ℕ} (palette : Palette K d)
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (hclosed : code.shape.boundaryCount = 0)
    (hbipartite : BipartiteEdges code)
    (hsupported : PaletteSupported palette code)
    (vertex : {vertex : Fin code.shape.vertexCount //
      labelledVertexSide code vertex = true}) :
    (recoverTrueRow code hwell hclosed hbipartite vertex).Valid
      palette.right := by
  obtain ⟨index, hindex, harity⟩ :
      ∃ index : Fin palette.right.length,
        index.val = (code.signatureCode vertex.val).2 ∧
          (palette.right.get index).arity =
            code.shape.arity vertex.val := by
    have hside : (code.signatureCode vertex.val).1 = true :=
      vertex.property
    have hvalid := hsupported vertex.val
    unfold PaletteLabelValid at hvalid
    rw [hside] at hvalid
    simp [paletteSide] at hvalid
    exact hvalid
  have hlabel :
      (recoverTrueRow code hwell hclosed hbipartite vertex).label <
        palette.right.length := by
    change (code.signatureCode vertex.val).2 < palette.right.length
    rw [← hindex]
    exact index.isLt
  refine ⟨hlabel, ?_⟩
  have hlen :
      (recoverTrueRow code hwell hclosed hbipartite vertex).ports.length =
        code.shape.arity vertex.val := by
    change (List.ofFn fun port : Fin (code.shape.arity vertex.val) =>
      (code.shape.rightEdgeNumbering hwell
        (labelledVertexSide code) hclosed hbipartite)
        ⟨vertex, Fin.rev port⟩).length = _
    exact List.length_ofFn
  have hsame :
      (⟨(recoverTrueRow code hwell hclosed hbipartite vertex).label,
          hlabel⟩ : Fin palette.right.length) = index :=
    Fin.ext hindex.symm
  rw [hlen]
  rw [hsame]
  exact harity.symm

/-- Every recovered false-side row has a valid source-palette label and
matching arity. -/
theorem recoverClosedRawCode_leftRowsValid
    {K : Type} {d : ℕ} (palette : Palette K d)
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (hclosed : code.shape.boundaryCount = 0)
    (hbipartite : BipartiteEdges code)
    (hsupported : PaletteSupported palette code) :
    ∀ row ∈ (recoverClosedRawCode code hwell hclosed hbipartite).left,
      row.Valid palette.left := by
  intro row hmem
  change row ∈ List.ofFn
    (fun index => recoverFalseRow code
      ((labelledSideVertexEquiv code false).symm index)) at hmem
  obtain ⟨index, hrow⟩ := List.mem_ofFn.mp hmem
  rw [← hrow]
  exact recoverFalseRow_valid palette code hsupported _

/-- Every recovered true-side row has a valid source-palette label and
matching arity. -/
theorem recoverClosedRawCode_rightRowsValid
    {K : Type} {d : ℕ} (palette : Palette K d)
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (hclosed : code.shape.boundaryCount = 0)
    (hbipartite : BipartiteEdges code)
    (hsupported : PaletteSupported palette code) :
    ∀ row ∈ (recoverClosedRawCode code hwell hclosed hbipartite).right,
      row.Valid palette.right := by
  intro row hmem
  change row ∈ List.ofFn
    (fun index => recoverTrueRow code hwell hclosed hbipartite
      ((labelledSideVertexEquiv code true).symm index)) at hmem
  obtain ⟨index, hrow⟩ := List.mem_ofFn.mp hmem
  rw [← hrow]
  exact recoverTrueRow_valid palette code hwell hclosed
    hbipartite hsupported _

/-- Each recovered edge name occurs once among false-side ports. -/
theorem recoverClosedRawCode_leftIncidence
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (hclosed : code.shape.boundaryCount = 0)
    (hbipartite : BipartiteEdges code)
    (edge : Fin (recoverClosedRawCode code hwell hclosed hbipartite).edgeCount) :
    (sidePorts (recoverClosedRawCode code hwell hclosed hbipartite).left).count
      edge = 1 := by
  let arity : Fin (Fintype.card
      {vertex : Fin code.shape.vertexCount //
        labelledVertexSide code vertex = false}) → ℕ :=
    fun index => code.shape.arity
      ((labelledSideVertexEquiv code false).symm index).val
  have hcount :=
    Undec.Core.Holant.Encoding.count_flatten_of_sigma_equiv
      arity (recoveredFalsePositionEquiv code) edge
  have hnumbering
      (row : Fin (Fintype.card
        {vertex : Fin code.shape.vertexCount //
          labelledVertexSide code vertex = false}))
      (port : Fin (arity row)) :
      (recoveredFalsePositionEquiv code) ⟨row, port⟩ =
        (code.shape.leftEdgeNumbering (labelledVertexSide code))
          ⟨(labelledSideVertexEquiv code false).symm row,
            Fin.rev port⟩ := rfl
  have hports :
      sidePorts (recoverClosedRawCode code hwell hclosed hbipartite).left =
        (List.ofFn fun row : Fin (Fintype.card
            {vertex : Fin code.shape.vertexCount //
              labelledVertexSide code vertex = false}) =>
          List.ofFn fun port : Fin (arity row) =>
            (recoveredFalsePositionEquiv code) ⟨row, port⟩).flatten := by
    simp [sidePorts, recoverClosedRawCode, recoverFalseRow,
      arity, hnumbering, List.flatMap, List.map_ofFn,
      Function.comp_def]
  rw [hports]
  exact hcount

/-- Each recovered edge name occurs once among true-side ports. -/
theorem recoverClosedRawCode_rightIncidence
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (hclosed : code.shape.boundaryCount = 0)
    (hbipartite : BipartiteEdges code)
    (edge : Fin (recoverClosedRawCode code hwell hclosed hbipartite).edgeCount) :
    (sidePorts (recoverClosedRawCode code hwell hclosed hbipartite).right).count
      edge = 1 := by
  let arity : Fin (Fintype.card
      {vertex : Fin code.shape.vertexCount //
        labelledVertexSide code vertex = true}) → ℕ :=
    fun index => code.shape.arity
      ((labelledSideVertexEquiv code true).symm index).val
  have hcount :=
    Undec.Core.Holant.Encoding.count_flatten_of_sigma_equiv
      arity (recoveredTruePositionEquiv code
        hwell hclosed hbipartite) edge
  have hnumbering
      (row : Fin (Fintype.card
        {vertex : Fin code.shape.vertexCount //
          labelledVertexSide code vertex = true}))
      (port : Fin (arity row)) :
      (recoveredTruePositionEquiv code hwell hclosed hbipartite)
          ⟨row, port⟩ =
        (code.shape.rightEdgeNumbering hwell
          (labelledVertexSide code) hclosed hbipartite)
          ⟨(labelledSideVertexEquiv code true).symm row,
            Fin.rev port⟩ := rfl
  have hports :
      sidePorts (recoverClosedRawCode code hwell hclosed hbipartite).right =
        (List.ofFn fun row : Fin (Fintype.card
            {vertex : Fin code.shape.vertexCount //
              labelledVertexSide code vertex = true}) =>
          List.ofFn fun port : Fin (arity row) =>
            (recoveredTruePositionEquiv code hwell hclosed hbipartite)
              ⟨row, port⟩).flatten := by
    simp [sidePorts, recoverClosedRawCode, recoverTrueRow,
      arity, hnumbering, List.flatMap, List.map_ofFn,
      Function.comp_def]
  rw [hports]
  exact hcount

/-- A closed, well-formed and colour-consistent labelled code recovers a
well-formed statement input. This includes isolated vertices, parallel
edges, disconnected shapes, and empty shapes. -/
theorem recoverClosedRawCode_wellFormed
    {K : Type} {d : ℕ} (palette : Palette K d)
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (hclosed : code.shape.boundaryCount = 0)
    (hconsistent : PaletteColorConsistent palette code) :
    (recoverClosedRawCode code hwell hclosed
      hconsistent.2).WellFormed palette := by
  exact ⟨recoverClosedRawCode_leftRowsValid palette code
      hwell hclosed hconsistent.2 hconsistent.1,
    recoverClosedRawCode_rightRowsValid palette code
      hwell hclosed hconsistent.2 hconsistent.1,
    recoverClosedRawCode_leftIncidence code
      hwell hclosed hconsistent.2,
    recoverClosedRawCode_rightIncidence code
      hwell hclosed hconsistent.2⟩

/-- A closed certified planar palette code therefore has a well-formed
`RawCode` reification. Planarity and value preservation of this reification
are separate bridge obligations. -/
theorem PalettePlaneCode.recoveredRawCode_wellFormed
    {K : Type} {d : ℕ} (palette : Palette K d)
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hcode : PalettePlaneCode palette code)
    (hclosed : code.shape.boundaryCount = 0) :
    (recoverClosedRawCode code hcode.wellFormed hclosed
      hcode.colorConsistent.2).WellFormed palette :=
  recoverClosedRawCode_wellFormed palette code
    hcode.wellFormed hclosed hcode.colorConsistent

/-- Recovery preserves the number of side-tagged vertices on each side.
Nullary vertices remain rows even though they contribute no ports. -/
theorem recoverClosedRawCode_rowCounts
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (hclosed : code.shape.boundaryCount = 0)
    (hbipartite : BipartiteEdges code) :
    (recoverClosedRawCode code hwell hclosed hbipartite).left.length =
        Fintype.card {vertex : Fin code.shape.vertexCount //
          labelledVertexSide code vertex = false} ∧
      (recoverClosedRawCode code hwell hclosed hbipartite).right.length =
        Fintype.card {vertex : Fin code.shape.vertexCount //
          labelledVertexSide code vertex = true} := by
  simp [recoverClosedRawCode]

/-- The total number of recovered rows equals the original vertex count. -/
theorem recoverClosedRawCode_totalRows
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (hclosed : code.shape.boundaryCount = 0)
    (hbipartite : BipartiteEdges code) :
    (recoverClosedRawCode code hwell hclosed hbipartite).left.length +
      (recoverClosedRawCode code hwell hclosed hbipartite).right.length =
        code.shape.vertexCount := by
  obtain ⟨hleft, hright⟩ := recoverClosedRawCode_rowCounts
    code hwell hclosed hbipartite
  rw [hleft, hright]
  exact code.shape.sideVertexCards_add (labelledVertexSide code)

/-- The recovered row lists each edge exactly once per side, so both
flattened port tables have exactly the recovered edge count. -/
theorem recoverClosedRawCode_portCounts
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (hclosed : code.shape.boundaryCount = 0)
    (hbipartite : BipartiteEdges code) :
    (sidePorts
      (recoverClosedRawCode code hwell hclosed hbipartite).left).length =
        (recoverClosedRawCode code hwell hclosed hbipartite).edgeCount ∧
      (sidePorts
      (recoverClosedRawCode code hwell hclosed hbipartite).right).length =
        (recoverClosedRawCode code hwell hclosed hbipartite).edgeCount := by
  constructor
  · exact Undec.Core.Holant.Encoding.length_eq_of_fin_count_one _
      (recoverClosedRawCode_leftIncidence code hwell hclosed hbipartite)
  · exact Undec.Core.Holant.Encoding.length_eq_of_fin_count_one _
      (recoverClosedRawCode_rightIncidence code hwell hclosed hbipartite)

/-- Recovery stores one port entry for each original flag. -/
theorem recoverClosedRawCode_totalPortCount
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (hclosed : code.shape.boundaryCount = 0)
    (hbipartite : BipartiteEdges code) :
    (sidePorts
      (recoverClosedRawCode code hwell hclosed hbipartite).left).length +
      (sidePorts
      (recoverClosedRawCode code hwell hclosed hbipartite).right).length =
        code.shape.flagCount := by
  obtain ⟨hleft, hright⟩ := recoverClosedRawCode_portCounts
    code hwell hclosed hbipartite
  rw [hleft, hright]
  have hflags := code.shape.flagCount_eq_two_mul_bipartiteEdgeCount
    hwell (labelledVertexSide code) hclosed hbipartite
  change code.shape.flagCount =
    2 * (recoverClosedRawCode code hwell hclosed hbipartite).edgeCount
    at hflags
  omega

/-- For a fixed palette, the official serialized recovery output has a
quadratic structural bound in the original numeric shape's vertex and
flag counts. This is an output-size bound, not yet a TM2 runtime proof. -/
theorem recoverClosedRawCode_encode_length_le
    {K : Type} {d : ℕ} (palette : Palette K d)
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (hclosed : code.shape.boundaryCount = 0)
    (hconsistent : PaletteColorConsistent palette code) :
    (encodeRawCode
      (recoverClosedRawCode code hwell hclosed hconsistent.2)).length ≤
      9 + code.shape.flagCount +
        (7 + max palette.left.length palette.right.length) *
          code.shape.vertexCount +
        (code.shape.flagCount + 1) * code.shape.flagCount := by
  let raw := recoverClosedRawCode code hwell hclosed hconsistent.2
  have hraw := recoverClosedRawCode_wellFormed palette code
    hwell hclosed hconsistent
  have hleft : ∀ row ∈ raw.left,
      row.label ≤ max palette.left.length palette.right.length := by
    intro row hrow
    obtain ⟨hlabel, _⟩ := hraw.1 row hrow
    exact (Nat.le_of_lt hlabel).trans
      (Nat.le_max_left _ _)
  have hright : ∀ row ∈ raw.right,
      row.label ≤ max palette.left.length palette.right.length := by
    intro row hrow
    obtain ⟨hlabel, _⟩ := hraw.2.1 row hrow
    exact (Nat.le_of_lt hlabel).trans
      (Nat.le_max_right _ _)
  have hsize := encodeRawCode_length_le_structure raw
    (max palette.left.length palette.right.length) hleft hright
  have hrows := recoverClosedRawCode_totalRows
    code hwell hclosed hconsistent.2
  have hports := recoverClosedRawCode_totalPortCount
    code hwell hclosed hconsistent.2
  have hedge : raw.edgeCount ≤ code.shape.flagCount :=
    code.shape.bipartiteEdgeCount_le_flagCount
      hwell (labelledVertexSide code)
  have hproduct :
      (raw.edgeCount + 1) * code.shape.flagCount ≤
        (code.shape.flagCount + 1) * code.shape.flagCount :=
    Nat.mul_le_mul_right _ (Nat.add_le_add_right hedge 1)
  change raw.left.length + raw.right.length =
    code.shape.vertexCount at hrows
  change (sidePorts raw.left).length +
    (sidePorts raw.right).length = code.shape.flagCount at hports
  rw [hrows, hports] at hsize
  change (encodeRawCode raw).length ≤ _
  omega

/-- The recovered Boolean `RawCode` word has a quadratic bound in the
direct labelled-code input size, with constants fixed by the palette. -/
theorem recoverClosedRawCode_bitSize_le
    {K : Type} {d : ℕ} (palette : Palette K d)
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (hclosed : code.shape.boundaryCount = 0)
    (hconsistent : PaletteColorConsistent palette code) :
    rawCodeBitEncoding.size
        (recoverClosedRawCode code hwell hclosed hconsistent.2) ≤
      8 * (9 + closedLabelledBitEncoding.size code +
        (7 + max palette.left.length palette.right.length) *
          closedLabelledBitEncoding.size code +
        (closedLabelledBitEncoding.size code + 1) *
          closedLabelledBitEncoding.size code) := by
  let raw := recoverClosedRawCode code hwell hclosed hconsistent.2
  let inputSize := closedLabelledBitEncoding.size code
  have hraw := rawCodeBitEncoding_size_le_encodeRawCode_length raw
  have hstruct := recoverClosedRawCode_encode_length_le
    palette code hwell hclosed hconsistent
  have htable := code.shape.tableItemCount_le_bitEncoding_size
  have hshape : ShapeCode.bitEncoding.size code.shape ≤ inputSize := by
    change ShapeCode.bitEncoding.size code.shape ≤
      (LabelledCode.bitEncoding closedVertexLabelEncoding).size code
    rw [LabelledCode.bitEncoding_size]
    omega
  have hflag : code.shape.flagCount ≤ inputSize := by omega
  have hvertex : code.shape.vertexCount ≤ inputSize := by omega
  have hrows :
      (7 + max palette.left.length palette.right.length) *
          code.shape.vertexCount ≤
        (7 + max palette.left.length palette.right.length) * inputSize :=
    Nat.mul_le_mul_left _ hvertex
  have hports :
      (code.shape.flagCount + 1) * code.shape.flagCount ≤
        (inputSize + 1) * inputSize :=
    Nat.mul_le_mul (Nat.add_le_add_right hflag 1) hflag
  change rawCodeBitEncoding.size raw ≤ _
  change (encodeRawCode raw).length ≤ _ at hstruct
  dsimp [inputSize] at hrows hports
  omega

end Undec.Core.Holant.Bridge
