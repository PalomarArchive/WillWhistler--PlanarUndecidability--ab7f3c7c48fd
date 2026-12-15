module

public import Undec.Core.Holant.Complexity.Structured.FramedListFilter
public import Undec.Core.Holant.Complexity.Structured.FramedListEnumerate
public import Undec.Core.Holant.Bridge.ChallengeClosedRawBackedSize
public import Undec.Core.Holant.Bridge.ChallengeClosedLabelsUniform
public import Undec.Core.Holant.Diagram.CodeLabelledDisjointUnionMachine

/-!
# Polynomial-time side partition of labelled-code vertices

The raw-backed encoding of a fixed-label numeric code is byte-identical to
a raw shape paired with its framed vertex-label list. The machine projects
that list, enumerates physical vertex positions, and filters by the Boolean
side tag without changing order. This is the vertex-partition stage of
closed RawCode recovery; edge numbering and row construction are separate.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant
open Undec.Core.Holant.Diagram
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

abbrev recoveryLabelEncoding : BitEncoding (Bool × ℕ) :=
  ClosedLabelsUniform.labelEncoding

abbrev recoveryIndexedLabelEncoding : BitEncoding (ℕ × (Bool × ℕ)) :=
  prodBitEncoding natBitEncoding recoveryLabelEncoding

/-- Test whether an indexed vertex label belongs to one side. -/
noncomputable def indexedLabel_hasSide (side : Bool) :
    Program (ℕ × (Bool × ℕ)) Bool
      recoveryIndexedLabelEncoding boolBitEncoding :=
  (ofFiniteDomain boolBitEncoding boolBitEncoding
    (fun tag => tag == side)).comp
    ((projectFirst boolBitEncoding natBitEncoding).comp
      (projectSecond natBitEncoding recoveryLabelEncoding))

@[simp] theorem indexedLabel_hasSide_run (side : Bool)
    (entry : ℕ × (Bool × ℕ)) :
    (indexedLabel_hasSide side).run entry =
      (entry.2.1 == side) := rfl

/-- Enumerate and retain the positions on one side of a flat label list. -/
noncomputable def sidePositionsListProgram (side : Bool) :
    Program (List (Bool × ℕ)) (List (ℕ × (Bool × ℕ)))
      (listBitEncoding recoveryLabelEncoding)
      (listBitEncoding recoveryIndexedLabelEncoding) :=
  (filterFramedList (indexedLabel_hasSide side)).comp
    (enumerateFramedList recoveryLabelEncoding)

@[simp] theorem sidePositionsListProgram_run (side : Bool)
    (labels : List (Bool × ℕ)) :
    (sidePositionsListProgram side).run labels =
      (labels.mapIdx fun index label => (index, label)).filter
        (fun entry => entry.2.1 == side) := by
  simp [sidePositionsListProgram]
  congr 1

/-- The vertex positions and labels on one side, in their source order. -/
def orderedSideVertices (side : Bool)
    (code : LabelledCode (fun _ => Bool × ℕ)) :
    List (ℕ × (Bool × ℕ)) :=
  ((List.ofFn code.signatureCode).mapIdx
    fun index label => (index, label)).filter
      (fun entry => entry.2.1 == side)

/-- The machine's zero-based positions are exactly the source code's `Fin`
vertex positions. -/
theorem orderedSideVertices_eq_ofFn (side : Bool)
    (code : LabelledCode (fun _ => Bool × ℕ)) :
    orderedSideVertices side code =
      (List.ofFn fun vertex : Fin code.shape.vertexCount =>
        (vertex.val, code.signatureCode vertex)).filter
          (fun entry => entry.2.1 == side) := by
  simp [orderedSideVertices, List.mapIdx_eq_ofFn]

/-- A retained entry names an actual vertex with the selected side tag. -/
theorem orderedSideVertices_mem_iff (side : Bool)
    (code : LabelledCode (fun _ => Bool × ℕ))
    (entry : ℕ × (Bool × ℕ)) :
    entry ∈ orderedSideVertices side code ↔
      (∃ vertex : Fin code.shape.vertexCount,
        entry = (vertex.val, code.signatureCode vertex)) ∧
      entry.2.1 = side := by
  rw [orderedSideVertices_eq_ofFn]
  simp [List.mem_filter, List.mem_ofFn]
  intro _
  constructor
  · rintro ⟨vertex, hvertex⟩
    exact ⟨vertex, hvertex.symm⟩
  · rintro ⟨vertex, hvertex⟩
    exact ⟨vertex, hvertex.symm⟩

/-- The two filtered output lists partition all original vertices, including
vertices of arity zero. -/
theorem orderedSideVertices_totalLength
    (code : LabelledCode (fun _ => Bool × ℕ)) :
    (orderedSideVertices false code).length +
      (orderedSideVertices true code).length =
        code.shape.vertexCount := by
  simp only [orderedSideVertices_eq_ofFn]
  let entries : List (ℕ × (Bool × ℕ)) :=
    List.ofFn fun vertex : Fin code.shape.vertexCount =>
      (vertex.val, code.signatureCode vertex)
  change (entries.filter (fun entry => entry.2.1 == false)).length +
      (entries.filter (fun entry => entry.2.1 == true)).length =
        code.shape.vertexCount
  have hlength : entries.length = code.shape.vertexCount := by
    simp [entries]
  have hpart (rows : List (ℕ × (Bool × ℕ))) :
      (rows.filter (fun entry => entry.2.1 == false)).length +
        (rows.filter (fun entry => entry.2.1 == true)).length =
          rows.length := by
    induction rows with
    | nil => rfl
    | cons entry rows ih =>
        cases h : entry.2.1 <;> simp [h] at ih ⊢ <;> omega
  exact (hpart entries).trans hlength

/-- No source vertex is repeated within a side partition. -/
theorem orderedSideVertices_nodup (side : Bool)
    (code : LabelledCode (fun _ => Bool × ℕ)) :
    (orderedSideVertices side code).Nodup := by
  rw [orderedSideVertices_eq_ofFn]
  apply List.Nodup.filter
  apply List.nodup_ofFn_ofInjective
  intro first second heq
  apply Fin.ext
  exact congrArg Prod.fst heq

/-- Retained vertices appear in strictly increasing original index order. -/
theorem orderedSideVertices_sorted (side : Bool)
    (code : LabelledCode (fun _ => Bool × ℕ)) :
    (orderedSideVertices side code).Pairwise
      (fun first second => first.1 < second.1) := by
  rw [orderedSideVertices_eq_ofFn]
  apply List.Pairwise.filter
  rw [List.pairwise_ofFn]
  intro first second hlt
  exact hlt

private noncomputable def sidePositionsFlatProgram (side : Bool) :
    Program (ShapeCode × List (Bool × ℕ))
      (List (ℕ × (Bool × ℕ)))
      (LabelledCode.flatEncoding recoveryLabelEncoding)
      (listBitEncoding recoveryIndexedLabelEncoding) :=
  (sidePositionsListProgram side).comp
    (projectSecond ShapeCode.rawBackedBitEncoding
      (listBitEncoding recoveryLabelEncoding))

private theorem sidePositions_flat_code (side : Bool)
    (code : LabelledCode (fun _ => Bool × ℕ)) :
    (sidePositionsFlatProgram side).run
      (LabelledCode.flat (Bool × ℕ) code) =
        orderedSideVertices side code := by
  exact sidePositionsListProgram_run side
    (List.ofFn code.signatureCode)

private theorem rawBacked_encode_eq_flatLabels
    (code : LabelledCode (fun _ => Bool × ℕ)) :
    (LabelledCode.flatEncoding recoveryLabelEncoding).encode
      (LabelledCode.flat (Bool × ℕ) code) =
        closedLabelledRawBackedBitEncoding.encode code := by
  change (LabelledCode.flatEncoding recoveryLabelEncoding).encode
      (LabelledCode.flat (Bool × ℕ) code) =
    (LabelledCode.rawBackedBitEncoding
      (fun _ => recoveryLabelEncoding)).encode code
  exact LabelledCode.rawBacked_encode_eq_flat recoveryLabelEncoding code

/-- A standard polynomial-time TM2 computes the ordered side-specific
vertex list directly from raw-backed labelled-code bytes. -/
noncomputable def sidePositionsCodeProgram (side : Bool) :
    Program (LabelledCode (fun _ => Bool × ℕ))
      (List (ℕ × (Bool × ℕ)))
      closedLabelledRawBackedBitEncoding
      (listBitEncoding recoveryIndexedLabelEncoding) where
  run := orderedSideVertices side
  outputSize := by
    exact PolynomialOutputSize.transport_encoding
        (inputMap := LabelledCode.flat (Bool × ℕ))
        (function := orderedSideVertices side)
        rawBacked_encode_eq_flatLabels
        (fun code => congrArg
          (listBitEncoding recoveryIndexedLabelEncoding).encode
          (sidePositions_flat_code side code))
        (sidePositionsFlatProgram side).outputSize
  polytime := by
    exact PolytimeComputable.transport_encoding
        (inputMap := LabelledCode.flat (Bool × ℕ))
        (function := orderedSideVertices side)
        rawBacked_encode_eq_flatLabels
        (fun code => congrArg
          (listBitEncoding recoveryIndexedLabelEncoding).encode
          (sidePositions_flat_code side code))
        (sidePositionsFlatProgram side).polytime

/-- Both side partitions are polynomial-time under the exact raw-backed
labelled-code representation used by the gadget constructors. -/
theorem orderedSideVertices_polytime (side : Bool) :
    PolytimeComputable closedLabelledRawBackedBitEncoding
      (listBitEncoding recoveryIndexedLabelEncoding)
      (orderedSideVertices side) :=
  (sidePositionsCodeProgram side).polytime

/-- Run the two side partitions together, retaining the order within each
vertex class. -/
noncomputable def orderedVertexPartitionProgram :
    Program (LabelledCode (fun _ => Bool × ℕ))
      (List (ℕ × (Bool × ℕ)) × List (ℕ × (Bool × ℕ)))
      closedLabelledRawBackedBitEncoding
      (prodBitEncoding
        (listBitEncoding recoveryIndexedLabelEncoding)
        (listBitEncoding recoveryIndexedLabelEncoding)) :=
  (sidePositionsCodeProgram false).fanout
    (sidePositionsCodeProgram true)

@[simp] theorem orderedVertexPartitionProgram_run
    (code : LabelledCode (fun _ => Bool × ℕ)) :
    orderedVertexPartitionProgram.run code =
      (orderedSideVertices false code,
        orderedSideVertices true code) := rfl

end Undec.Core.Holant.Bridge
