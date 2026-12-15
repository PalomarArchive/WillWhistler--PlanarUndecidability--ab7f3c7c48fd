module

public import Undec.Core.Holant.Complexity.Structured.RawPairGlueEntries

/-!
# Framed row programs for raw pair gluing

Each changed table is assembled from explicit finite, polynomial-time
programs for list erasure and retained-context maps.  The inputs expose the
two removed boundary positions, the two removed flags, and, for pairing,
the far endpoints.  These programs are total on malformed tables.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.Structured

open Undec.Core.Holant.Diagram.RawShapeCode
open Undec.Core.Holant.Encoding.IndexRemoval

local notation "indexPairEncoding" =>
  prodBitEncoding natBitEncoding natBitEncoding

local notation "natRowEncoding" =>
  listBitEncoding natBitEncoding

local notation "compressTwoIndex" =>
  Undec.Core.Holant.Encoding.IndexRemoval.compressTwo

/-- Compress every surviving flag index in one framed row. -/
noncomputable def compressTwoRowProgram :
    Program ((ℕ × ℕ) × List ℕ) (List ℕ)
      (prodBitEncoding indexPairEncoding natRowEncoding)
      natRowEncoding :=
  retainedWordRow compressTwo

@[simp]
theorem compressTwoRowProgram_run
    (first second : ℕ) (entries : List ℕ) :
    compressTwoRowProgram.run
        ((first, second), entries) =
      entries.map (compressTwoIndex first second) :=
  rfl

/-- Compress every flag index in every framed vertex port row. -/
noncomputable def compressTwoTableProgram :
    Program ((ℕ × ℕ) × List (List ℕ))
      (List (List ℕ))
      (prodBitEncoding indexPairEncoding
        (listBitEncoding natRowEncoding))
      (listBitEncoding natRowEncoding) :=
  retainedWordRow compressTwoRowProgram

@[simp]
theorem compressTwoTableProgram_run
    (first second : ℕ)
    (rows : List (List ℕ)) :
    compressTwoTableProgram.run
        ((first, second), rows) =
      rows.map (List.map (compressTwoIndex first second)) :=
  rfl

/-- The boundary and flag positions needed to update either the attachment
table or the ordered boundary-flag table. -/
abbrev pairGlueRowContext :=
  (ℕ × ℕ) × (ℕ × ℕ)

abbrev pairGlueRowContextEncoding :
    BitEncoding pairGlueRowContext :=
  prodBitEncoding indexPairEncoding indexPairEncoding

abbrev pairGlueRowInput :=
  pairGlueRowContext × List ℕ

abbrev pairGlueRowInputEncoding :
    BitEncoding pairGlueRowInput :=
  prodBitEncoding pairGlueRowContextEncoding natRowEncoding

/-- Delete both selected flag rows and compress the surviving boundary
attachment tags. -/
noncomputable def glueAttachmentRowProgram :
    Program pairGlueRowInput (List ℕ)
      pairGlueRowInputEncoding natRowEncoding := by
  let context :=
    projectFirst pairGlueRowContextEncoding natRowEncoding
  let entries :=
    projectSecond pairGlueRowContextEncoding natRowEncoding
  let boundaries :=
    (projectFirst indexPairEncoding indexPairEncoding).comp
      context
  let flags :=
    (projectSecond indexPairEncoding indexPairEncoding).comp
      context
  let erased :=
    (eraseTwoFramedList natBitEncoding).comp
      (flags.fanout entries)
  exact
    (compressBoundaryAttachmentRowProgram.comp
      (boundaries.fanout erased)).transport
        (fun input =>
          (eraseTwo input.2 input.1.2.1 input.1.2.2).map
            (compressBoundaryAttachment
              input.1.1.1 input.1.1.2))
        (fun input => by
          rcases input with
            ⟨⟨⟨b1, b2⟩, ⟨f1, f2⟩⟩, values⟩
          simp [context, entries, boundaries, flags, erased])

@[simp]
theorem glueAttachmentRowProgram_run
    (b1 b2 f1 f2 : ℕ)
    (entries : List ℕ) :
    glueAttachmentRowProgram.run
        (((b1, b2), (f1, f2)), entries) =
      (eraseTwo entries f1 f2).map
        (compressBoundaryAttachment b1 b2) :=
  rfl

/-- Delete both boundary rows and compress their surviving flag indices. -/
noncomputable def glueBoundaryRowProgram :
    Program pairGlueRowInput (List ℕ)
      pairGlueRowInputEncoding natRowEncoding := by
  let context :=
    projectFirst pairGlueRowContextEncoding natRowEncoding
  let entries :=
    projectSecond pairGlueRowContextEncoding natRowEncoding
  let boundaries :=
    (projectFirst indexPairEncoding indexPairEncoding).comp
      context
  let flags :=
    (projectSecond indexPairEncoding indexPairEncoding).comp
      context
  let erased :=
    (eraseTwoFramedList natBitEncoding).comp
      (boundaries.fanout entries)
  exact
    (compressTwoRowProgram.comp
      (flags.fanout erased)).transport
        (fun input =>
          (eraseTwo input.2 input.1.1.1 input.1.1.2).map
            (compressTwoIndex input.1.2.1 input.1.2.2))
        (fun input => by
          rcases input with
            ⟨⟨⟨b1, b2⟩, ⟨f1, f2⟩⟩, values⟩
          simp [context, entries, boundaries, flags, erased])

@[simp]
theorem glueBoundaryRowProgram_run
    (b1 b2 f1 f2 : ℕ)
    (entries : List ℕ) :
    glueBoundaryRowProgram.run
        (((b1, b2), (f1, f2)), entries) =
      (eraseTwo entries b1 b2).map
        (compressTwoIndex f1 f2) :=
  rfl

/-- Rewire all partners, delete the two selected flag rows, and compress
every surviving partner index. -/
noncomputable def gluePairingRowProgram :
    Program
      (pairGlueRewireContext × List ℕ)
      (List ℕ)
      (prodBitEncoding pairGlueRewireContextEncoding
        natRowEncoding)
      natRowEncoding := by
  let context :=
    projectFirst pairGlueRewireContextEncoding natRowEncoding
  let entries :=
    projectSecond pairGlueRewireContextEncoding natRowEncoding
  let flags :=
    (projectFirst indexPairEncoding indexPairEncoding).comp
      context
  let rewired := rewirePartnerRowProgram
  let erased :=
    (eraseTwoFramedList natBitEncoding).comp
      (flags.fanout rewired)
  exact
    (compressTwoRowProgram.comp
      (flags.fanout erased)).transport
        (fun input =>
          (eraseTwo
              (input.2.map
                (rewirePartner
                  input.1.1.1 input.1.1.2
                  input.1.2.1 input.1.2.2))
              input.1.1.1 input.1.1.2).map
            (compressTwoIndex input.1.1.1 input.1.1.2))
        (fun input => by
          rcases input with
            ⟨⟨⟨f1, f2⟩, ⟨r1, r2⟩⟩, values⟩
          simp [context, flags, rewired, erased])

@[simp]
theorem gluePairingRowProgram_run
    (f1 f2 r1 r2 : ℕ)
    (entries : List ℕ) :
    gluePairingRowProgram.run
        (((f1, f2), (r1, r2)), entries) =
      (eraseTwo
          (entries.map (rewirePartner f1 f2 r1 r2))
          f1 f2).map
        (compressTwoIndex f1 f2) :=
  rfl

end Undec.Core.Holant.Complexity.Structured
