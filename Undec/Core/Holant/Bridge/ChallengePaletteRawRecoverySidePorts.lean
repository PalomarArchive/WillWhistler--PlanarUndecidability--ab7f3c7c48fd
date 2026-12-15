module

public import Undec.Core.Holant.Bridge.ChallengePaletteRawRecoveryPortEnumeration
public import Undec.Core.Holant.Bridge.ChallengePaletteClosedRecoveryStart
public import Undec.Core.Holant.Complexity.Structured.FramedListFilter
public import Undec.Core.Holant.Complexity.Structured.FramedListSelect
public import Undec.Core.Holant.Complexity.Structured.RetainedWordRow

/-!
# Side-specific physical port frames

Each physical port already has a vertex index. A retained-row machine carries
the labelled vertex table while visiting the port frames, looks up the side
tag at that index, and filters the tagged frames. The lookup is total on
arbitrary lists; for typed codes, the source-index theorem proves it reads
the actual vertex label. No arity or vertex count controls a traversal.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge
open Undec.Core.Holant
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Diagram

local notation "labelsEncoding" =>
  listBitEncoding recoveryLabelEncoding
local notation "portFrameEncoding" =>
  prodBitEncoding natBitEncoding
    (prodBitEncoding natBitEncoding natBitEncoding)
local notation "taggedPortFrameEncoding" =>
  prodBitEncoding boolBitEncoding portFrameEncoding

/-- Attach each port frame's vertex-side tag from a flat label list. -/
def taggedPhysicalPortFrames
    (labels : List (Bool × ℕ))
    (frames : List (ℕ × (ℕ × ℕ))) :
    List (Bool × (ℕ × (ℕ × ℕ))) :=
  frames.map fun frame =>
    ((labels[frame.1]?.getD (false, 0)).1, frame)

/-- A standard TM2 client for one side lookup with the label list retained. -/
noncomputable def tagPortFrameClient :
    Program
      (List (Bool × ℕ) × (ℕ × (ℕ × ℕ)))
      (Bool × (ℕ × (ℕ × ℕ)))
      (prodBitEncoding labelsEncoding portFrameEncoding)
      taggedPortFrameEncoding :=
  let inputEncoding := prodBitEncoding labelsEncoding portFrameEncoding
  let frame : Program _ _ inputEncoding portFrameEncoding :=
    projectSecond labelsEncoding portFrameEncoding
  let vertexIndex : Program _ _ inputEncoding natBitEncoding :=
    (projectFirst natBitEncoding
      (prodBitEncoding natBitEncoding natBitEncoding)).comp frame
  let labels : Program _ _ inputEncoding labelsEncoding :=
    projectFirst labelsEncoding portFrameEncoding
  let side : Program _ _ inputEncoding boolBitEncoding :=
    (projectFirst boolBitEncoding natBitEncoding).comp
      ((selectFramedListGetD recoveryLabelEncoding (false, 0)).comp
        (vertexIndex.fanout labels))
  side.fanout frame

/-- Tag every supplied port frame with the side of its vertex. -/
noncomputable def tagPortFramesProgram :
    Program
      (List (Bool × ℕ) × List (ℕ × (ℕ × ℕ)))
      (List (Bool × (ℕ × (ℕ × ℕ))))
      (prodBitEncoding labelsEncoding
        (listBitEncoding portFrameEncoding))
      (listBitEncoding taggedPortFrameEncoding) :=
  (retainedWordRow tagPortFrameClient).transport
    (fun input => taggedPhysicalPortFrames input.1 input.2)
    (fun _ => rfl)

noncomputable def sideTaggedPortFramePredicate (side : Bool) :
    Program (Bool × (ℕ × (ℕ × ℕ))) Bool
      taggedPortFrameEncoding boolBitEncoding :=
  (ofFiniteDomain boolBitEncoding boolBitEncoding
    (fun tag => tag == side)).comp
      (projectFirst boolBitEncoding portFrameEncoding)

/-- Keep the port frames belonging to the requested side. -/
def sidePhysicalPortFrames (side : Bool)
    (labels : List (Bool × ℕ))
    (frames : List (ℕ × (ℕ × ℕ))) :
    List (ℕ × (ℕ × ℕ)) :=
  ((taggedPhysicalPortFrames labels frames).filter
    (fun entry => entry.1 == side)).map Prod.snd

/-- The ordered physical ports of one side of a typed labelled shape. -/
def orderedSidePhysicalPortFrames (side : Bool)
    (code : LabelledCode (fun _ => Bool × ℕ)) :
    List (ℕ × (ℕ × ℕ)) :=
  sidePhysicalPortFrames side (List.ofFn code.signatureCode)
    (orderedPhysicalPortFrames code)

/-- Tagging and projecting is extensionally an order-preserving filter. -/
theorem sidePhysicalPortFrames_eq_filter (side : Bool)
    (labels : List (Bool × ℕ))
    (frames : List (ℕ × (ℕ × ℕ))) :
    sidePhysicalPortFrames side labels frames =
      frames.filter (fun frame =>
        (labels[frame.1]?.getD (false, 0)).1 == side) := by
  induction frames with
  | nil => rfl
  | cons frame frames ih =>
      dsimp [sidePhysicalPortFrames, taggedPhysicalPortFrames] at ih ⊢
      cases h : ((labels[frame.1]?.getD (false, 0)).1 == side) <;>
        simp [h, ih]

/-- For a typed vertex, the flat label lookup reads its actual side. -/
theorem sourcePortSideLookup
    (code : LabelledCode (fun _ => Bool × ℕ))
    (vertex : Fin code.shape.vertexCount) :
    ((List.ofFn code.signatureCode)[vertex.val]?.getD (false, 0)).1 =
      labelledVertexSide code vertex := by
  simp [labelledVertexSide]

/-- The retained frames are exactly the source ports on the requested side. -/
theorem orderedSidePhysicalPortFrames_mem_iff
    (side : Bool) (code : LabelledCode (fun _ => Bool × ℕ))
    (entry : ℕ × (ℕ × ℕ)) :
    entry ∈ orderedSidePhysicalPortFrames side code ↔
      ∃ vertex : Fin code.shape.vertexCount,
        ∃ port : Fin (code.shape.arity vertex),
          entry = (vertex.val, (port.val,
            (code.shape.portFlag vertex port).val)) ∧
          labelledVertexSide code vertex = side := by
  rw [orderedSidePhysicalPortFrames, sidePhysicalPortFrames_eq_filter]
  simp only [List.mem_filter, orderedPhysicalPortFrames_mem_iff]
  constructor
  · rintro ⟨⟨vertex, port, rfl⟩, hside⟩
    refine ⟨vertex, port, rfl, ?_⟩
    simpa [sourcePortSideLookup code vertex,
      labelledVertexSide] using hside
  · rintro ⟨vertex, port, rfl, hside⟩
    constructor
    · exact ⟨vertex, port, rfl⟩
    · simpa [sourcePortSideLookup code vertex,
        labelledVertexSide] using hside

/-- The two side filters partition every supplied physical port frame,
including frames after empty vertex rows. -/
theorem sidePhysicalPortFrames_totalLength
    (labels : List (Bool × ℕ))
    (frames : List (ℕ × (ℕ × ℕ))) :
    (sidePhysicalPortFrames false labels frames).length +
      (sidePhysicalPortFrames true labels frames).length =
        frames.length := by
  rw [sidePhysicalPortFrames_eq_filter,
    sidePhysicalPortFrames_eq_filter]
  let tag (frame : ℕ × (ℕ × ℕ)) :=
    (labels[frame.1]?.getD (false, 0)).1
  change (frames.filter (fun frame => tag frame == false)).length +
    (frames.filter (fun frame => tag frame == true)).length =
      frames.length
  induction frames with
  | nil => rfl
  | cons frame frames ih =>
      cases h : tag frame <;> simp [h] at ih ⊢ <;> omega

/-- On a typed code, the two side lists account for the full source arity
sum. -/
theorem orderedSidePhysicalPortFrames_totalLength
    (code : LabelledCode (fun _ => Bool × ℕ)) :
    (orderedSidePhysicalPortFrames false code).length +
      (orderedSidePhysicalPortFrames true code).length =
        ∑ vertex : Fin code.shape.vertexCount,
          code.shape.arity vertex := by
  exact (sidePhysicalPortFrames_totalLength
    (List.ofFn code.signatureCode)
    (orderedPhysicalPortFrames code)).trans
      (orderedPhysicalPortFrames_length code)

/-- Side filtering on an explicit label list and port-frame list. -/
noncomputable def sidePortFramesFlatProgram (side : Bool) :
    Program
      (List (Bool × ℕ) × List (ℕ × (ℕ × ℕ)))
      (List (ℕ × (ℕ × ℕ)))
      (prodBitEncoding labelsEncoding
        (listBitEncoding portFrameEncoding))
      (listBitEncoding portFrameEncoding) :=
  ((mapFramedList (projectSecond boolBitEncoding portFrameEncoding)).comp
    ((filterFramedList (sideTaggedPortFramePredicate side)).comp
      tagPortFramesProgram)).transport
        (fun input => sidePhysicalPortFrames side input.1 input.2)
        (fun input => by
          simp [sidePhysicalPortFrames, sideTaggedPortFramePredicate,
            taggedPhysicalPortFrames, tagPortFrameClient,
            tagPortFramesProgram]
          rfl)

private noncomputable def flatSidePortFramesProgram (side : Bool) :
    Program (ShapeCode × List (Bool × ℕ))
      (List (ℕ × (ℕ × ℕ)))
      (LabelledCode.flatEncoding recoveryLabelEncoding)
      (listBitEncoding portFrameEncoding) :=
  let inputEncoding := LabelledCode.flatEncoding recoveryLabelEncoding
  let labels : Program _ _ inputEncoding labelsEncoding :=
    projectSecond ShapeCode.rawBackedBitEncoding labelsEncoding
  let shape : Program _ _ inputEncoding ShapeCode.rawBackedBitEncoding :=
    projectFirst ShapeCode.rawBackedBitEncoding labelsEncoding
  (sidePortFramesFlatProgram side).comp
    (labels.fanout (shapePhysicalPortPositionsProgram.comp shape))

private theorem flatSidePortFramesProgram_run (side : Bool)
    (code : LabelledCode (fun _ => Bool × ℕ)) :
    (flatSidePortFramesProgram side).run
        (LabelledCode.flat (Bool × ℕ) code) =
      orderedSidePhysicalPortFrames side code := by
  change sidePhysicalPortFrames side
    (List.ofFn code.signatureCode)
    ((enumerateNestedFramedList natBitEncoding).run
      (RawShapeCode.ofShapeCode code.shape).portFlag) = _
  rw [enumerateNestedFramedList_run]
  rfl

/-- The side-port filter on the exact raw-backed labelled-code bytes. -/
noncomputable def sidePortFramesCodeProgram (side : Bool) :
    Program (LabelledCode (fun _ => Bool × ℕ))
      (List (ℕ × (ℕ × ℕ)))
      closedLabelledRawBackedBitEncoding
      (listBitEncoding portFrameEncoding) where
  run := orderedSidePhysicalPortFrames side
  outputSize := by
    exact PolynomialOutputSize.transport_encoding
      (inputMap := LabelledCode.flat (Bool × ℕ))
      (function := orderedSidePhysicalPortFrames side)
      (fun code =>
        LabelledCode.rawBacked_encode_eq_flat recoveryLabelEncoding code)
      (fun code => congrArg _ (flatSidePortFramesProgram_run side code))
      (flatSidePortFramesProgram side).outputSize
  polytime := by
    exact PolytimeComputable.transport_encoding
      (inputMap := LabelledCode.flat (Bool × ℕ))
      (function := orderedSidePhysicalPortFrames side)
      (fun code =>
        LabelledCode.rawBacked_encode_eq_flat recoveryLabelEncoding code)
      (fun code => congrArg _ (flatSidePortFramesProgram_run side code))
      (flatSidePortFramesProgram side).polytime

theorem orderedSidePhysicalPortFrames_polytime (side : Bool) :
    PolytimeComputable closedLabelledRawBackedBitEncoding
      (listBitEncoding portFrameEncoding)
      (orderedSidePhysicalPortFrames side) :=
  (sidePortFramesCodeProgram side).polytime

theorem orderedSidePhysicalPortFrames_polynomialOutputSize (side : Bool) :
    PolynomialOutputSize closedLabelledRawBackedBitEncoding
      (listBitEncoding portFrameEncoding)
      (orderedSidePhysicalPortFrames side) :=
  (sidePortFramesCodeProgram side).outputSize

end Undec.Core.Holant.Bridge
