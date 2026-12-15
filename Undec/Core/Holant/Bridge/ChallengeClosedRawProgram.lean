module

public import Undec.Core.Holant.Bridge.ChallengeClosedAttachmentUniform
public import Undec.Core.Holant.Bridge.ChallengeClosedReadyFields
public import Undec.Core.Holant.Complexity.Structured.FramedListSingleton

/-!
# One standard machine for the closed raw record

Each field machine emits a framed row. Fixed-field nested-list append then
serialises the unchecked record exactly as `RawShapeCode.bitEncoding` does.
The attachment and pairing candidates are total on malformed inputs and
agree with the intended closed record under unit incidence.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge.ClosedRawProgram

open Undec.Core.Holant
open Undec.Core.Holant.Statement
open Undec.Core.Holant.Diagram
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

abbrev rowEncoding : BitEncoding (List ℕ) :=
  listBitEncoding natBitEncoding

abbrev rowsEncoding : BitEncoding (List (List ℕ)) :=
  listBitEncoding rowEncoding

/-- The total candidate differs from the proof-free formula only when
malformed port counts prevent the frame-driven lists from having `2e`
entries. -/
noncomputable def candidateShape (code : RawCode) : RawShapeCode :=
  { closedRawShape code with
    attach := ClosedAttachmentUniform.attachmentFromPortFrames code
    pairing := ClosedPairingUniform.pairingFromPortFrames code }

theorem candidateShape_eq_closedRawShape (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1) :
    candidateShape code = closedRawShape code := by
  simp [candidateShape,
    ClosedAttachmentUniform.attachmentFromPortFrames_eq_closedRawShape
      code hleft hright,
    ClosedPairingUniform.pairingFromPortFrames_eq_closedRawShape
      code hleft hright]

/-- A field already produced as a row becomes one outer record frame. -/
noncomputable def wrapRow
    (field : Program RawCode (List ℕ)
      rawCodeBitEncoding rowEncoding) :
    Program RawCode (List (List ℕ))
      rawCodeBitEncoding rowsEncoding :=
  (singletonFramedList rowEncoding).comp field

/-- A scalar field becomes a singleton inner row and one outer frame. -/
noncomputable def wrapScalar
    (field : Program RawCode ℕ
      rawCodeBitEncoding natBitEncoding) :
    Program RawCode (List (List ℕ))
      rawCodeBitEncoding rowsEncoding :=
  wrapRow ((singletonFramedList natBitEncoding).comp field)

/-- Join two certified record fragments in their stated field order. -/
noncomputable def appendFields
    (first second : Program RawCode (List (List ℕ))
      rawCodeBitEncoding rowsEncoding) :
    Program RawCode (List (List ℕ))
      rawCodeBitEncoding rowsEncoding :=
  (appendFramedList rowEncoding).comp
    (first.fanout second)

@[simp] theorem appendFields_run
    (first second : Program RawCode (List (List ℕ))
      rawCodeBitEncoding rowsEncoding)
    (code : RawCode) :
    (appendFields first second).run code =
      first.run code ++ second.run code :=
  rfl

noncomputable def flagField :
    Program RawCode (List (List ℕ))
      rawCodeBitEncoding rowsEncoding :=
  wrapScalar ClosedCountsUniform.flagCountProgram

noncomputable def vertexField :
    Program RawCode (List (List ℕ))
      rawCodeBitEncoding rowsEncoding :=
  wrapScalar ClosedCountsUniform.vertexCountProgram

noncomputable def zeroField :
    Program RawCode (List (List ℕ))
      rawCodeBitEncoding rowsEncoding :=
  constant rawCodeBitEncoding rowsEncoding [[0]]

noncomputable def attachField :
    Program RawCode (List (List ℕ))
      rawCodeBitEncoding rowsEncoding :=
  wrapRow ClosedAttachmentUniform.program

noncomputable def pairingField :
    Program RawCode (List (List ℕ))
      rawCodeBitEncoding rowsEncoding :=
  wrapRow ClosedPairingUniform.program

noncomputable def arityField :
    Program RawCode (List (List ℕ))
      rawCodeBitEncoding rowsEncoding :=
  wrapRow ClosedArityUniform.program

noncomputable def emptyField :
    Program RawCode (List (List ℕ))
      rawCodeBitEncoding rowsEncoding :=
  constant rawCodeBitEncoding rowsEncoding [[]]

/-- Eight fixed fields followed by the variable-length vertex-port rows. -/
noncomputable def serialiseProgram :
    Program RawCode (List (List ℕ))
      rawCodeBitEncoding rowsEncoding :=
  appendFields
    (appendFields
      (appendFields
        (appendFields
          (appendFields
            (appendFields
              (appendFields
                (appendFields flagField vertexField)
                zeroField)
              zeroField)
            attachField)
          pairingField)
        arityField)
      emptyField)
    ClosedPortTableUniform.program

theorem serialiseProgram_run (code : RawCode) :
    serialiseProgram.run code =
      (candidateShape code).serialise := by
  unfold serialiseProgram
  rw [appendFields_run]
  simp [candidateShape,
    RawShapeCode.serialise, flagField, vertexField,
    zeroField, attachField, pairingField,
    arityField, emptyField, wrapScalar, wrapRow,
    closedRawShape]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The final raw shape encoding is byte-for-byte its nested-list
serialisation. This transports the same machine witness to the record
type without a new parser. -/
noncomputable def shapeProgram :
    Program RawCode RawShapeCode
      rawCodeBitEncoding RawShapeCode.bitEncoding where
  run := candidateShape
  outputSize :=
    PolynomialOutputSize.transport_encoding
      (inputMap := id)
      (function := candidateShape)
      (fun _ => rfl)
      (fun code => by
        rw [serialiseProgram_run]
        rfl)
      serialiseProgram.outputSize
  polytime :=
    PolytimeComputable.transport_encoding
      (inputMap := id)
      (function := candidateShape)
      (fun _ => rfl)
      (fun code => by
        rw [serialiseProgram_run]
        rfl)
      serialiseProgram.polytime

theorem candidateShape_polytime :
    PolytimeComputable rawCodeBitEncoding
      RawShapeCode.bitEncoding candidateShape :=
  shapeProgram.polytime

/-- Pair the complete raw shape with its side-tagged palette labels. -/
noncomputable def labelledProgram :
    Program RawCode (RawShapeCode × List (Bool × ℕ))
      rawCodeBitEncoding closedRawOutputFieldsEncoding :=
  shapeProgram.fanout ClosedLabelsUniform.program

/-- The canonical bytes emitted by the complete total constructor. -/
noncomputable def candidateWord (code : RawCode) : List Bool :=
  closedRawOutputFieldsEncoding.encode
    (candidateShape code, closedRawLabelRows code)

/-- The same standard machine can expose its output as an ordinary bit
string because `bitstringEncoding` is the identity on bytes. -/
noncomputable def wordProgram :
    Program RawCode (List Bool)
      rawCodeBitEncoding bitstringEncoding where
  run := candidateWord
  outputSize :=
    PolynomialOutputSize.transport_encoding
      (rawFunction := labelledProgram.run)
      (rawOutputEncoding := closedRawOutputFieldsEncoding)
      (inputMap := id)
      (function := candidateWord)
      (fun _ => rfl)
      (fun _ => rfl)
      labelledProgram.outputSize
  polytime :=
    PolytimeComputable.transport_encoding
      (rawFunction := labelledProgram.run)
      (rawOutputEncoding := closedRawOutputFieldsEncoding)
      (inputMap := id)
      (function := candidateWord)
      (fun _ => rfl)
      (fun _ => rfl)
      labelledProgram.polytime

theorem candidateWord_eq_closedRawBackedLabelledWord
    (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1) :
    candidateWord code = closedRawBackedLabelledWord code := by
  unfold candidateWord
  rw [candidateShape_eq_closedRawShape code hleft hright]
  exact (closedRawBackedLabelledWord_eq_product code).symm

theorem candidateWord_polytime :
    PolytimeComputable rawCodeBitEncoding
      bitstringEncoding candidateWord :=
  wordProgram.polytime

end Undec.Core.Holant.Bridge.ClosedRawProgram
