module

public import Undec.Core.Holant.Bridge.ChallengePaletteRawRecoveryRankRows
public import Undec.Core.Holant.Bridge.ChallengeClosedPortTableUniform
public import Undec.Core.Holant.Complexity.Structured.IndexedRetainedWordRow
public import Undec.Core.Holant.Complexity.Structured.FramedListFilter

/-!
# Ordered recovered vertex rows

An indexed framed-row machine retains the source labels, pairing table and
false-side flags. It visits every physical vertex row, including empty port
rows, attaches its original side and palette label, and converts its flags to
reversed edge ranks. Filtering and erasing side tags gives each complete
flat row family. The final two equalities identify those families with the
statement's dependent `RawCode` recovery after flattening bounded indices.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge
open Undec.Core.Holant
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Diagram
open Undec.Core.Holant.Statement
open Undec.Core.Holant.Bridge.ClosedPortTableUniform

local notation "rowEncoding" =>
  listBitEncoding natBitEncoding
local notation "labelsEncoding" =>
  listBitEncoding recoveryLabelEncoding
local notation "tablesEncoding" =>
  prodBitEncoding rowEncoding rowEncoding
local notation "rowContextEncoding" =>
  prodBitEncoding labelsEncoding tablesEncoding
local notation "indexedRowEncoding" =>
  prodBitEncoding natBitEncoding rowEncoding
local notation "taggedFlatRowEncoding" =>
  prodBitEncoding boolBitEncoding flatRowEncoding

/-- Attach the original vertex label and recover its reversed edge-rank row. -/
def taggedRankRowByTables
    (labels : List (Bool × ℕ))
    (pairing falseFlags : List ℕ) (index : ℕ) (row : List ℕ) :
    Bool × FlatRow :=
  let label := labels[index]?.getD (false, 0)
  (label.1, (label.2,
    rankPortRowByTables label.1 pairing falseFlags row))

/-- A standard client for one indexed physical vertex row. -/
noncomputable def taggedRankRowClient :
    Program
      ((List (Bool × ℕ) × (List ℕ × List ℕ)) × (ℕ × List ℕ))
      (Bool × FlatRow)
      (prodBitEncoding rowContextEncoding indexedRowEncoding)
      taggedFlatRowEncoding := by
  let inputEncoding := prodBitEncoding rowContextEncoding indexedRowEncoding
  let context : Program _ _ inputEncoding rowContextEncoding :=
    projectFirst rowContextEncoding indexedRowEncoding
  let indexed : Program _ _ inputEncoding indexedRowEncoding :=
    projectSecond rowContextEncoding indexedRowEncoding
  let labels : Program _ _ inputEncoding labelsEncoding :=
    (projectFirst labelsEncoding tablesEncoding).comp context
  let tables : Program _ _ inputEncoding tablesEncoding :=
    (projectSecond labelsEncoding tablesEncoding).comp context
  let index : Program _ _ inputEncoding natBitEncoding :=
    (projectFirst natBitEncoding rowEncoding).comp indexed
  let row : Program _ _ inputEncoding rowEncoding :=
    (projectSecond natBitEncoding rowEncoding).comp indexed
  let label : Program _ _ inputEncoding recoveryLabelEncoding :=
    (selectFramedListGetD recoveryLabelEncoding (false, 0)).comp
      (index.fanout labels)
  let side : Program _ _ inputEncoding boolBitEncoding :=
    (projectFirst boolBitEncoding natBitEncoding).comp label
  let labelIndex : Program _ _ inputEncoding natBitEncoding :=
    (projectSecond boolBitEncoding natBitEncoding).comp label
  let ranks : Program _ _ inputEncoding rowEncoding :=
    rankPortRowProgram.comp ((side.fanout tables).fanout row)
  exact (side.fanout (labelIndex.fanout ranks)).transport
    (fun input => taggedRankRowByTables input.1.1
      input.1.2.1 input.1.2.2 input.2.1 input.2.2)
    (fun _ => rfl)

/-- Apply the vertex-row client in physical vertex order. -/
def taggedRankRowsByTables
    (labels : List (Bool × ℕ)) (pairing falseFlags : List ℕ)
    (rows : List (List ℕ)) : List (Bool × FlatRow) :=
  rows.mapIdx fun index row =>
    taggedRankRowByTables labels pairing falseFlags index row

noncomputable def taggedRankRowsProgram :
    Program
      ((List (Bool × ℕ) × (List ℕ × List ℕ)) × List (List ℕ))
      (List (Bool × FlatRow))
      (prodBitEncoding rowContextEncoding (listBitEncoding rowEncoding))
      (listBitEncoding taggedFlatRowEncoding) :=
  (indexedRetainedWordRow taggedRankRowClient).transport
    (fun input => taggedRankRowsByTables input.1.1
      input.1.2.1 input.1.2.2 input.2)
    (fun input => by
      rw [indexedRetainedWordRow_run]
      rfl)

/-- Keep one side's rows and erase their Boolean tags. -/
def sideRankRowsByTables (side : Bool)
    (labels : List (Bool × ℕ)) (pairing falseFlags : List ℕ)
    (rows : List (List ℕ)) : List FlatRow :=
  ((taggedRankRowsByTables labels pairing falseFlags rows).filter
    (fun entry => entry.1 == side)).map Prod.snd

noncomputable def sideRankRowsProgram (side : Bool) :
    Program
      ((List (Bool × ℕ) × (List ℕ × List ℕ)) × List (List ℕ))
      (List FlatRow)
      (prodBitEncoding rowContextEncoding (listBitEncoding rowEncoding))
      (listBitEncoding flatRowEncoding) := by
  let hasSide : Program (Bool × FlatRow) Bool
        taggedFlatRowEncoding boolBitEncoding :=
    (ofFiniteDomain boolBitEncoding boolBitEncoding
      (fun tag => tag == side)).comp
      (projectFirst boolBitEncoding flatRowEncoding)
  exact ((mapFramedList (projectSecond boolBitEncoding flatRowEncoding)).comp
    ((filterFramedList (hasSide)).comp
      taggedRankRowsProgram)).transport
        (fun input => sideRankRowsByTables side input.1.1
          input.1.2.1 input.1.2.2 input.2)
        (fun input => by
          simp only [Program.comp_run, mapFramedList_run,
            filterFramedList_run, taggedRankRowsProgram,
            Program.transport_run]
          rfl)

/-- Exact output at a false-side source vertex. -/
theorem taggedRankRowByTables_falseVertex
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (vertex : {vertex : Fin code.shape.vertexCount //
      labelledVertexSide code vertex = false}) :
    taggedRankRowByTables (List.ofFn code.signatureCode)
      (labelledPairingTable code) (falseSidePortFlags code)
      vertex.val.val
      ((List.ofFn (code.shape.portFlag vertex.val)).map Fin.val) =
        (false, flattenRow (recoverFalseRow code vertex)) := by
  have hside : (code.signatureCode vertex.val).1 = false :=
    vertex.property
  simp [taggedRankRowByTables, flattenRow, hside]
  constructor
  · rfl
  · simpa only [List.map_ofFn] using
      rankPortRowByTables_falseVertex code hwell vertex

/-- Exact output at a true-side source vertex. -/
theorem taggedRankRowByTables_trueVertex
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (hclosed : code.shape.boundaryCount = 0)
    (hbipartite : code.shape.IsBipartite (labelledVertexSide code))
    (vertex : {vertex : Fin code.shape.vertexCount //
      labelledVertexSide code vertex = true}) :
    taggedRankRowByTables (List.ofFn code.signatureCode)
      (labelledPairingTable code) (falseSidePortFlags code)
      vertex.val.val
      ((List.ofFn (code.shape.portFlag vertex.val)).map Fin.val) =
        (true, flattenRow (recoverTrueRow code hwell hclosed
          hbipartite vertex)) := by
  have hside : (code.signatureCode vertex.val).1 = true :=
    vertex.property
  simp [taggedRankRowByTables, flattenRow, hside]
  constructor
  · rfl
  · simpa only [List.map_ofFn] using
      rankPortRowByTables_trueVertex code hwell hclosed hbipartite vertex

private noncomputable def flatLabelRowsProgram :
    Program (ShapeCode × List (Bool × ℕ)) (List (Bool × ℕ))
      (LabelledCode.flatEncoding recoveryLabelEncoding)
      labelsEncoding :=
  projectSecond ShapeCode.rawBackedBitEncoding labelsEncoding

/-- Project the source vertex labels from a raw-backed labelled code. -/
noncomputable def labelledSourceLabelsProgram :
    Program (LabelledCode (fun _ => Bool × ℕ))
      (List (Bool × ℕ)) closedLabelledRawBackedBitEncoding
      labelsEncoding where
  run := fun code => List.ofFn code.signatureCode
  outputSize := by
    exact PolynomialOutputSize.transport_encoding
        (inputMap := LabelledCode.flat (Bool × ℕ))
        (function := fun code : LabelledCode (fun _ => Bool × ℕ) =>
          List.ofFn code.signatureCode)
        (fun code =>
          LabelledCode.rawBacked_encode_eq_flat recoveryLabelEncoding code)
        (fun _ => rfl)
        flatLabelRowsProgram.outputSize
  polytime := by
    exact PolytimeComputable.transport_encoding
        (inputMap := LabelledCode.flat (Bool × ℕ))
        (function := fun code : LabelledCode (fun _ => Bool × ℕ) =>
          List.ofFn code.signatureCode)
        (fun code =>
          LabelledCode.rawBacked_encode_eq_flat recoveryLabelEncoding code)
        (fun _ => rfl)
        flatLabelRowsProgram.polytime

private noncomputable def flatPhysicalVertexRowsProgram :
    Program (ShapeCode × List (Bool × ℕ)) (List (List ℕ))
      (LabelledCode.flatEncoding recoveryLabelEncoding)
      (listBitEncoding rowEncoding) :=
  shapePortRowsProgram.comp
    (projectFirst ShapeCode.rawBackedBitEncoding labelsEncoding)

/-- Project all physical vertex rows, including nullary rows. -/
noncomputable def labelledPhysicalVertexRowsProgram :
    Program (LabelledCode (fun _ => Bool × ℕ))
      (List (List ℕ)) closedLabelledRawBackedBitEncoding
      (listBitEncoding rowEncoding) where
  run := fun code => (RawShapeCode.ofShapeCode code.shape).portFlag
  outputSize := by
    exact PolynomialOutputSize.transport_encoding
        (inputMap := LabelledCode.flat (Bool × ℕ))
        (function := fun code : LabelledCode (fun _ => Bool × ℕ) =>
          (RawShapeCode.ofShapeCode code.shape).portFlag)
        (fun code =>
          LabelledCode.rawBacked_encode_eq_flat recoveryLabelEncoding code)
        (fun _ => rfl)
        flatPhysicalVertexRowsProgram.outputSize
  polytime := by
    exact PolytimeComputable.transport_encoding
        (inputMap := LabelledCode.flat (Bool × ℕ))
        (function := fun code : LabelledCode (fun _ => Bool × ℕ) =>
          (RawShapeCode.ofShapeCode code.shape).portFlag)
        (fun code =>
          LabelledCode.rawBacked_encode_eq_flat recoveryLabelEncoding code)
        (fun _ => rfl)
        flatPhysicalVertexRowsProgram.polytime

/-- The complete tagged row list computed from one typed source code. -/
def taggedRankRowsCode
    (code : LabelledCode (fun _ => Bool × ℕ)) :
    List (Bool × FlatRow) :=
  taggedRankRowsByTables (List.ofFn code.signatureCode)
    (labelledPairingTable code) (falseSidePortFlags code)
    (RawShapeCode.ofShapeCode code.shape).portFlag

noncomputable def taggedRankRowsCodeProgram :
    Program (LabelledCode (fun _ => Bool × ℕ))
      (List (Bool × FlatRow))
      closedLabelledRawBackedBitEncoding
      (listBitEncoding taggedFlatRowEncoding) :=
  (taggedRankRowsProgram.comp
    (((labelledSourceLabelsProgram.fanout
      (labelledPairingTableProgram.fanout
        falseSidePortFlagsProgram))).fanout
      labelledPhysicalVertexRowsProgram)).transport
        taggedRankRowsCode (fun _ => rfl)

/-- Recovered flat rows on one tagged side. -/
def sideRankRowsCode (side : Bool)
    (code : LabelledCode (fun _ => Bool × ℕ)) : List FlatRow :=
  sideRankRowsByTables side (List.ofFn code.signatureCode)
    (labelledPairingTable code) (falseSidePortFlags code)
    (RawShapeCode.ofShapeCode code.shape).portFlag

noncomputable def sideRankRowsCodeProgram (side : Bool) :
    Program (LabelledCode (fun _ => Bool × ℕ))
      (List FlatRow) closedLabelledRawBackedBitEncoding
      (listBitEncoding flatRowEncoding) :=
  (sideRankRowsProgram side).comp
    (((labelledSourceLabelsProgram.fanout
      (labelledPairingTableProgram.fanout
        falseSidePortFlagsProgram))).fanout
      labelledPhysicalVertexRowsProgram) |>.transport
        (sideRankRowsCode side) (fun _ => rfl)

/-- The finite side enumeration is the increasing filtered vertex list. -/
theorem sideVertexValues_eq_filter (side : Bool)
    (code : LabelledCode (fun _ => Bool × ℕ)) :
    (List.ofFn fun index : Fin (Fintype.card
      {vertex : Fin code.shape.vertexCount //
        labelledVertexSide code vertex = side}) =>
      ((labelledSideVertexEquiv code side).symm index).val) =
      (List.ofFn fun vertex : Fin code.shape.vertexCount => vertex).filter
        (fun vertex => labelledVertexSide code vertex == side) := by
  let iso := (Fintype.orderIsoFinOfCardEq
    {vertex : Fin code.shape.vertexCount //
      labelledVertexSide code vertex = side} rfl)
  have hleft :
      (List.ofFn fun index : Fin (Fintype.card
        {vertex : Fin code.shape.vertexCount //
          labelledVertexSide code vertex = side}) =>
        ((labelledSideVertexEquiv code side).symm index).val).Pairwise
          (· < ·) := by
    rw [List.pairwise_ofFn]
    intro first second hlt
    exact (iso.strictMono hlt)
  have hright :
      ((List.ofFn fun vertex : Fin code.shape.vertexCount => vertex).filter
        (fun vertex => labelledVertexSide code vertex == side)).Pairwise
          (· < ·) := by
    apply List.Pairwise.filter
    rw [List.pairwise_ofFn]
    intro first second hlt
    exact hlt
  apply hleft.eq_of_mem_iff hright
  intro vertex
  simp only [List.mem_ofFn, List.mem_filter]
  constructor
  · rintro ⟨index, rfl⟩
    simp [((labelledSideVertexEquiv code side).symm index).property]
  · intro h
    have hside : labelledVertexSide code vertex = side := by
      simpa using h.2
    let selected : {vertex : Fin code.shape.vertexCount //
      labelledVertexSide code vertex = side} := ⟨vertex, hside⟩
    refine ⟨(labelledSideVertexEquiv code side) selected, ?_⟩
    simp [selected]

/-- Indexed row traversal visits every source vertex exactly once. -/
theorem taggedRankRowsCode_eq_ofFn
    (code : LabelledCode (fun _ => Bool × ℕ)) :
    taggedRankRowsCode code =
      List.ofFn (fun vertex : Fin code.shape.vertexCount =>
        taggedRankRowByTables (List.ofFn code.signatureCode)
          (labelledPairingTable code) (falseSidePortFlags code)
          vertex.val
          ((List.ofFn (code.shape.portFlag vertex)).map Fin.val)) := by
  unfold taggedRankRowsCode taggedRankRowsByTables
  change (List.ofFn (fun vertex : Fin code.shape.vertexCount =>
      (List.ofFn (code.shape.portFlag vertex)).map Fin.val)).mapIdx
      (fun index row => taggedRankRowByTables
        (List.ofFn code.signatureCode) (labelledPairingTable code)
        (falseSidePortFlags code) index row) = _
  rw [List.mapIdx_eq_ofFn]
  simp

/-- The produced tag at every source vertex is its source side. -/
theorem taggedRankRowByTables_vertexSide
    (code : LabelledCode (fun _ => Bool × ℕ))
    (vertex : Fin code.shape.vertexCount) :
    (taggedRankRowByTables (List.ofFn code.signatureCode)
      (labelledPairingTable code) (falseSidePortFlags code)
      vertex.val ((List.ofFn (code.shape.portFlag vertex)).map Fin.val)).1 =
        labelledVertexSide code vertex := by
  simp [taggedRankRowByTables, labelledVertexSide]

private theorem filterMappedRows
    {α β γ : Type} (values : List α) (f : α → β)
    (predicate : β → Bool) (project : β → γ) :
    ((values.map f).filter predicate).map project =
      (values.filter (fun value => predicate (f value))).map
        (fun value => project (f value)) := by
  induction values with
  | nil => rfl
  | cons value values ih =>
      cases h : predicate (f value) <;> simp [h, ih]

/-- Side filtering can be performed before attaching recovered rows. -/
theorem sideRankRowsCode_eq_filterVertices (side : Bool)
    (code : LabelledCode (fun _ => Bool × ℕ)) :
    sideRankRowsCode side code =
      ((List.ofFn fun vertex : Fin code.shape.vertexCount => vertex).filter
        (fun vertex => labelledVertexSide code vertex == side)).map
        (fun vertex =>
          (taggedRankRowByTables (List.ofFn code.signatureCode)
            (labelledPairingTable code) (falseSidePortFlags code)
            vertex.val
            ((List.ofFn (code.shape.portFlag vertex)).map Fin.val)).2) := by
  change ((taggedRankRowsCode code).filter
      (fun entry => entry.1 == side)).map Prod.snd = _
  rw [taggedRankRowsCode_eq_ofFn]
  have hmap :
      (List.ofFn fun vertex : Fin code.shape.vertexCount =>
        taggedRankRowByTables (List.ofFn code.signatureCode)
          (labelledPairingTable code) (falseSidePortFlags code)
          vertex.val ((List.ofFn (code.shape.portFlag vertex)).map Fin.val)) =
      (List.ofFn fun vertex : Fin code.shape.vertexCount => vertex).map
        (fun vertex => taggedRankRowByTables (List.ofFn code.signatureCode)
          (labelledPairingTable code) (falseSidePortFlags code)
          vertex.val ((List.ofFn (code.shape.portFlag vertex)).map Fin.val)) := by
    simp [List.map_ofFn, Function.comp_def]
  rw [hmap]
  rw [filterMappedRows]
  simp only [taggedRankRowByTables_vertexSide]

/-- The complete false-side flat row family is the statement recovery. -/
theorem sideRankRowsCode_false_eq_recovered
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (hclosed : code.shape.boundaryCount = 0)
    (hbipartite : code.shape.IsBipartite (labelledVertexSide code)) :
    sideRankRowsCode false code =
      (recoverClosedRawCode code hwell hclosed hbipartite).left.map
        flattenRow := by
  rw [sideRankRowsCode_eq_filterVertices]
  rw [← sideVertexValues_eq_filter false code]
  simp only [List.map_ofFn]
  change _ = (List.ofFn fun index : Fin (Fintype.card
      {vertex : Fin code.shape.vertexCount //
        labelledVertexSide code vertex = false}) =>
      recoverFalseRow code
        ((labelledSideVertexEquiv code false).symm index)).map flattenRow
  rw [List.map_ofFn]
  apply List.ofFn_inj.mpr
  funext index
  simpa only [Function.comp_def, List.map_ofFn] using
    congrArg Prod.snd
      (taggedRankRowByTables_falseVertex code hwell
        ((labelledSideVertexEquiv code false).symm index))

/-- The complete true-side flat row family is the statement recovery. -/
theorem sideRankRowsCode_true_eq_recovered
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (hclosed : code.shape.boundaryCount = 0)
    (hbipartite : code.shape.IsBipartite (labelledVertexSide code)) :
    sideRankRowsCode true code =
      (recoverClosedRawCode code hwell hclosed hbipartite).right.map
        flattenRow := by
  rw [sideRankRowsCode_eq_filterVertices]
  rw [← sideVertexValues_eq_filter true code]
  simp only [List.map_ofFn]
  change _ = (List.ofFn fun index : Fin (Fintype.card
      {vertex : Fin code.shape.vertexCount //
        labelledVertexSide code vertex = true}) =>
      recoverTrueRow code hwell hclosed hbipartite
        ((labelledSideVertexEquiv code true).symm index)).map flattenRow
  rw [List.map_ofFn]
  apply List.ofFn_inj.mpr
  funext index
  simpa only [Function.comp_def, List.map_ofFn] using
    congrArg Prod.snd
      (taggedRankRowByTables_trueVertex code hwell hclosed hbipartite
        ((labelledSideVertexEquiv code true).symm index))

end Undec.Core.Holant.Bridge
