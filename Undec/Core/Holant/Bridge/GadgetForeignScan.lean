module

public import Undec.Core.Holant.Bridge.GadgetSubstitutionCount
public import Undec.Core.Holant.Bridge.ChallengeClosedRawBackedSize
public import Undec.Core.Holant.Diagram.CodeLabelledDisjointUnionMachine
public import Undec.Core.Holant.Complexity.Structured.FramedListMap
public import Undec.Core.Holant.Complexity.Structured.FramedListFirstIndex
public import Undec.Core.Holant.Complexity.Structured.Natural
public import Undec.Core.Holant.Complexity.Structured.Conditional

/-!
# Finding the first adjoined palette label

For a fixed base palette, foreignness is a comparison with one of two
constant list lengths. The machine maps that test over the ordered label
list and returns its first true position, or the list length when absent.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Encoding

local notation "paletteLabelEncoding" =>
  prodBitEncoding boolBitEncoding natBitEncoding

/-- A uniform fixed-palette TM2 test for whether one side-and-index label
lies beyond the source palette. -/
noncomputable def foreignLabelProgram
    {K : Type} {d : ℕ} (palette : Palette K d) :
    Program (Bool × ℕ) Bool
      paletteLabelEncoding boolBitEncoding := by
  let index := projectSecond boolBitEncoding natBitEncoding
  let leftBound := constant paletteLabelEncoding natBitEncoding
    palette.left.length
  let rightBound := constant paletteLabelEncoding natBitEncoding
    palette.right.length
  let leftValid := lessThan.comp (index.fanout leftBound)
  let rightValid := lessThan.comp (index.fanout rightBound)
  let side := projectFirst boolBitEncoding natBitEncoding
  let valid := (selectByBool boolBitEncoding).comp
    (side.fanout (rightValid.fanout leftValid))
  let negate := ofFiniteDomain boolBitEncoding boolBitEncoding Bool.not
  exact (negate.comp valid).transport
    (fun label => decide (IsForeignLabel palette label))
    (fun label => by
      rcases label with ⟨tag, number⟩
      cases tag
      · simp [negate, valid, side, leftValid, rightValid,
          index, leftBound, rightBound, IsForeignLabel,
          paletteSide]
        by_cases h : number < palette.left.length
        · have hnot : ¬palette.left.length ≤ number := by omega
          simp [h, hnot]
        · have hle : palette.left.length ≤ number := by omega
          simp [h, hle]
      · simp [negate, valid, side, leftValid, rightValid,
          index, leftBound, rightBound, IsForeignLabel,
          paletteSide]
        by_cases h : number < palette.right.length
        · have hnot : ¬palette.right.length ≤ number := by omega
          simp [h, hnot]
        · have hle : palette.right.length ≤ number := by omega
          simp [h, hle])

@[simp]
theorem foreignLabelProgram_run
    {K : Type} {d : ℕ} (palette : Palette K d)
    (label : Bool × ℕ) :
    (foreignLabelProgram palette).run label =
      decide (IsForeignLabel palette label) :=
  rfl

/-- The first physical position of a foreign label, using the list
length as a sentinel when no foreign label occurs. -/
def firstForeignLabelIndex
    {K : Type} {d : ℕ} (palette : Palette K d)
    (labels : List (Bool × ℕ)) : ℕ :=
  (labels.map (fun label => decide (IsForeignLabel palette label))).idxOf true

/-- A standard polynomial-time scanner for the first foreign label in
an ordinary framed side-and-index list. -/
noncomputable def firstForeignLabelProgram
    {K : Type} {d : ℕ} (palette : Palette K d) :
    Program (List (Bool × ℕ)) ℕ
      (listBitEncoding paletteLabelEncoding) natBitEncoding := by
  let marked := mapFramedList (foreignLabelProgram palette)
  let target := constant (listBitEncoding paletteLabelEncoding)
    boolBitEncoding true
  let paired := target.fanout marked
  exact (firstIndexFramedList boolBitEncoding).comp paired |>.transport
    (firstForeignLabelIndex palette)
    (fun _ => rfl)

@[simp]
theorem firstForeignLabelProgram_run
    {K : Type} {d : ℕ} (palette : Palette K d)
    (labels : List (Bool × ℕ)) :
    (firstForeignLabelProgram palette).run labels =
      firstForeignLabelIndex palette labels :=
  rfl

/-- The sentinel is avoided exactly when some list entry is foreign. -/
theorem firstForeignLabelIndex_lt_length_iff
    {K : Type} {d : ℕ} (palette : Palette K d)
    (labels : List (Bool × ℕ)) :
    firstForeignLabelIndex palette labels < labels.length ↔
      ∃ label ∈ labels, IsForeignLabel palette label := by
  have hlen : (labels.map
      (fun label => decide (IsForeignLabel palette label))).length =
        labels.length := by simp
  unfold firstForeignLabelIndex
  rw [← hlen, List.idxOf_lt_length_iff]
  simp [List.mem_map]

/-- When the scanner returns a genuine index, that entry is foreign. -/
theorem firstForeignLabelIndex_get
    {K : Type} {d : ℕ} (palette : Palette K d)
    (labels : List (Bool × ℕ))
    (hindex : firstForeignLabelIndex palette labels < labels.length) :
    IsForeignLabel palette
      (labels.get ⟨firstForeignLabelIndex palette labels, hindex⟩) := by
  let marks := labels.map
    (fun label => decide (IsForeignLabel palette label))
  have hmarks : marks.get
      ⟨firstForeignLabelIndex palette labels, by simpa [marks] using hindex⟩ =
        true := by
    exact List.idxOf_get (by simpa [firstForeignLabelIndex, marks] using hindex)
  have hselected :
      decide (IsForeignLabel palette
        (labels.get ⟨firstForeignLabelIndex palette labels, hindex⟩)) =
          true := by
    simpa [marks, List.get_eq_getElem] using hmarks
  exact of_decide_eq_true hselected

/-- The source-side labels in physical vertex order. -/
def paletteLabels
    (code : Undec.Core.Holant.Diagram.LabelledCode
      (fun _ => Bool × ℕ)) : List (Bool × ℕ) :=
  List.ofFn code.signatureCode

private noncomputable def flatLabelProjection :
    Program (Undec.Core.Holant.Diagram.ShapeCode × List (Bool × ℕ))
      (List (Bool × ℕ))
      (Undec.Core.Holant.Diagram.LabelledCode.flatEncoding
        paletteLabelEncoding)
      (listBitEncoding paletteLabelEncoding) :=
  projectSecond Undec.Core.Holant.Diagram.ShapeCode.rawBackedBitEncoding
    (listBitEncoding paletteLabelEncoding)

private theorem rawBacked_encode_eq_flatLabels
    (code : Undec.Core.Holant.Diagram.LabelledCode
      (fun _ => Bool × ℕ)) :
    (Undec.Core.Holant.Diagram.LabelledCode.flatEncoding
      paletteLabelEncoding).encode
        (Undec.Core.Holant.Diagram.LabelledCode.flat (Bool × ℕ) code) =
      closedLabelledRawBackedBitEncoding.encode code := by
  change (Undec.Core.Holant.Diagram.LabelledCode.flatEncoding
      paletteLabelEncoding).encode
        (Undec.Core.Holant.Diagram.LabelledCode.flat (Bool × ℕ) code) =
    (Undec.Core.Holant.Diagram.LabelledCode.rawBackedBitEncoding
      (fun _ => paletteLabelEncoding)).encode code
  exact Undec.Core.Holant.Diagram.LabelledCode.rawBacked_encode_eq_flat
    paletteLabelEncoding code

/-- A standard TM2 projects the physical ordered labels directly from
the raw-backed labelled-code word. -/
noncomputable def paletteLabelsCodeProgram :
    Program (Undec.Core.Holant.Diagram.LabelledCode
      (fun _ => Bool × ℕ))
      (List (Bool × ℕ))
      closedLabelledRawBackedBitEncoding
      (listBitEncoding paletteLabelEncoding) where
  run := paletteLabels
  outputSize := by
    exact PolynomialOutputSize.transport_encoding
        (inputMap := Undec.Core.Holant.Diagram.LabelledCode.flat (Bool × ℕ))
        (function := paletteLabels)
        rawBacked_encode_eq_flatLabels
        (fun _ => rfl)
        flatLabelProjection.outputSize
  polytime := by
    exact PolytimeComputable.transport_encoding
        (inputMap := Undec.Core.Holant.Diagram.LabelledCode.flat (Bool × ℕ))
        (function := paletteLabels)
        rawBacked_encode_eq_flatLabels
        (fun _ => rfl)
        flatLabelProjection.polytime

/-- The full raw-backed code scanner returns the first foreign physical
vertex index or the vertex count sentinel. -/
noncomputable def firstForeignVertexProgram
    {K : Type} {d : ℕ} (palette : Palette K d) :
    Program (Undec.Core.Holant.Diagram.LabelledCode
      (fun _ => Bool × ℕ)) ℕ
      closedLabelledRawBackedBitEncoding natBitEncoding :=
  (firstForeignLabelProgram palette).comp paletteLabelsCodeProgram

@[simp]
theorem firstForeignVertexProgram_run
    {K : Type} {d : ℕ} (palette : Palette K d)
    (code : Undec.Core.Holant.Diagram.LabelledCode
      (fun _ => Bool × ℕ)) :
    (firstForeignVertexProgram palette).run code =
      firstForeignLabelIndex palette (paletteLabels code) :=
  rfl

@[simp]
theorem paletteLabels_length
    (code : Undec.Core.Holant.Diagram.LabelledCode
      (fun _ => Bool × ℕ)) :
    (paletteLabels code).length = code.shape.vertexCount := by
  simp [paletteLabels]

/-- A positive foreign count makes the fixed scanner return an actual
physical vertex of the code, and that vertex has a foreign label. -/
theorem firstForeignLabelIndex_of_count_pos
    {K : Type} {d : ℕ} (palette : Palette K d)
    (code : Undec.Core.Holant.Diagram.LabelledCode
      (fun _ => Bool × ℕ))
    (hpositive : 0 < foreignVertexCount palette code) :
    ∃ hindex : firstForeignLabelIndex palette (paletteLabels code) <
        code.shape.vertexCount,
      IsForeignLabel palette
        (code.signatureCode
          ⟨firstForeignLabelIndex palette (paletteLabels code), hindex⟩) := by
  obtain ⟨vertex, hforeign⟩ :=
    exists_foreign_vertex_of_count_pos palette code hpositive
  have hmem : code.signatureCode vertex ∈ paletteLabels code := by
    exact List.mem_ofFn.mpr ⟨vertex, rfl⟩
  have hindex : firstForeignLabelIndex palette (paletteLabels code) <
      code.shape.vertexCount := by
    rw [← paletteLabels_length]
    exact (firstForeignLabelIndex_lt_length_iff palette
      (paletteLabels code)).mpr ⟨_, hmem, hforeign⟩
  refine ⟨hindex, ?_⟩
  have hselected := firstForeignLabelIndex_get palette
    (paletteLabels code) (by simpa using hindex)
  simpa [paletteLabels] using hselected

/-- On a code with a foreign occurrence, the TM2 scanner's output is a
valid vertex index and its selected label is foreign. -/
theorem firstForeignVertexProgram_selected
    {K : Type} {d : ℕ} (palette : Palette K d)
    (code : Undec.Core.Holant.Diagram.LabelledCode
      (fun _ => Bool × ℕ))
    (hpositive : 0 < foreignVertexCount palette code) :
    ∃ hindex : (firstForeignVertexProgram palette).run code <
        code.shape.vertexCount,
      IsForeignLabel palette
        (code.signatureCode
          ⟨(firstForeignVertexProgram palette).run code, hindex⟩) := by
  simpa only [firstForeignVertexProgram_run] using
    firstForeignLabelIndex_of_count_pos palette code hpositive

/-- The scanner's physical index packaged with its proven range bound.
Only the range proof uses choice; its numeric value is the TM2 output. -/
noncomputable def firstForeignVertex
    {K : Type} {d : ℕ} (palette : Palette K d)
    (code : Undec.Core.Holant.Diagram.LabelledCode
      (fun _ => Bool × ℕ))
    (hpositive : 0 < foreignVertexCount palette code) :
    Fin code.shape.vertexCount :=
  ⟨(firstForeignVertexProgram palette).run code,
    Classical.choose
      (firstForeignVertexProgram_selected palette code hpositive)⟩

/-- The actual vertex selected by the scanner is foreign. -/
theorem firstForeignVertex_foreign
    {K : Type} {d : ℕ} (palette : Palette K d)
    (code : Undec.Core.Holant.Diagram.LabelledCode
      (fun _ => Bool × ℕ))
    (hpositive : 0 < foreignVertexCount palette code) :
    IsForeignLabel palette
      (code.signatureCode
        (firstForeignVertex palette code hpositive)) := by
  exact Classical.choose_spec
    (firstForeignVertexProgram_selected palette code hpositive)

end Undec.Core.Holant.Bridge
