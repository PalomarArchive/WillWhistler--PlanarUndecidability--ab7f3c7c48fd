module

public import Undec.Core.Holant.Diagram.CodeLabelledOrientedInsertion

/-!
# Standard-bit program for oriented labelled insertion

The constructor composes the finite TM2s for selected-vertex excision,
boundary reversal, disjoint union and complete interface gluing. The input
also carries the two layout counts consumed by the glue machine; the
decoder checks that both agree with the selected host shape. A finite
product-routing network
reorders the joined shape, counts and opaque vertex-label list into the
valid interface-fold input word.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.LabelledCode

open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

private def countPairEncoding : BitEncoding (ℕ × ℕ) :=
  prodBitEncoding natBitEncoding natBitEncoding

private noncomputable def rawInsertionInputEncoding {α : Type}
    (encoding : BitEncoding α) :
    BitEncoding
      ((ValidVertexExcisionInput α × LabelledCode (fun _ => α)) ×
        (ℕ × ℕ)) :=
  prodBitEncoding
    (prodBitEncoding
      (validVertexExcisionInputBitEncoding encoding)
      (rawBackedBitEncoding (fun _ => encoding)))
    countPairEncoding

/-- The raw product word for a valid insertion carries both layout counts
next to the valid host excision and the unrestricted gadget code. -/
private def rawInsertionOfValid {α : Type}
    (input : ValidOrientedInsertionInput α) :
    ((ValidVertexExcisionInput α × LabelledCode (fun _ => α)) ×
      (ℕ × ℕ)) :=
  ((input.hostExcision, input.gadget),
    (input.host.shape.boundaryCount,
      input.host.shape.arity input.removed))

/-- Check every structural condition represented by the raw insertion word
and reconstruct the certified input when they all hold. -/
private def decodeRawInsertion {α : Type} :
    ((ValidVertexExcisionInput α × LabelledCode (fun _ => α)) ×
      (ℕ × ℕ)) → Option (ValidOrientedInsertionInput α)
  | ((hostInput, gadget), (outer, arity)) =>
    if hgadget : gadget.shape.WellFormed then
      if hinterface : gadget.shape.boundaryCount =
          hostInput.code.shape.arity hostInput.removed then
        if outer = hostInput.code.shape.boundaryCount then
          if arity =
              hostInput.code.shape.arity hostInput.removed then
            some
              { host := hostInput.code
                gadget := gadget
                hostWellFormed := hostInput.wellFormed
                gadgetWellFormed := hgadget
                removed := hostInput.removed
                interfaceEq := hinterface }
          else none
        else none
      else none
    else none

private theorem decodeRawInsertion_ofValid {α : Type}
    (input : ValidOrientedInsertionInput α) :
    decodeRawInsertion (rawInsertionOfValid input) = some input := by
  rcases input with
    ⟨host, gadget, hhost, hgadget, removed, hinterface⟩
  unfold decodeRawInsertion rawInsertionOfValid
    ValidOrientedInsertionInput.hostExcision
  simp only [dite_eq_left hgadget, dite_eq_left hinterface]
  rfl

private theorem decodeRawInsertion_encode {α : Type}
    (encoding : BitEncoding α)
    (input : ValidOrientedInsertionInput α) :
    ((rawInsertionInputEncoding encoding).decode
      ((rawInsertionInputEncoding encoding).encode
        (rawInsertionOfValid input))).bind decodeRawInsertion =
      some input := by
  rw [(rawInsertionInputEncoding encoding).decode_encode]
  exact decodeRawInsertion_ofValid input

/-- The encoding uses the existing valid-excision word, the gadget word,
and the two checked layout counts. Its decoder checks the gadget shape,
interface width, outer-boundary count and selected vertex arity. -/
@[no_expose]
noncomputable def validOrientedInsertionInputBitEncoding {α : Type}
    (encoding : BitEncoding α) :
    BitEncoding (ValidOrientedInsertionInput α) where
  encode input :=
    (rawInsertionInputEncoding encoding).encode
      (rawInsertionOfValid input)
  decode bits :=
    ((rawInsertionInputEncoding encoding).decode bits).bind
      decodeRawInsertion
  decode_encode := decodeRawInsertion_encode encoding

/-- The public encoded fields of a valid oriented insertion are the
raw-backed host shape, selected numeric vertex, complete host-label
row, gadget, and two layout counts. This exposes the exact machine
input word to source-paid clients without unfolding private decoders. -/
theorem validOrientedInsertionInputBitEncoding_encode {α : Type}
    (encoding : BitEncoding α)
    (input : ValidOrientedInsertionInput α) :
    (validOrientedInsertionInputBitEncoding encoding).encode input =
      (prodBitEncoding
        (prodBitEncoding
          (prodBitEncoding
            (prodBitEncoding ShapeCode.rawBackedBitEncoding
              natBitEncoding)
            (listBitEncoding encoding))
          (rawBackedBitEncoding (fun _ => encoding)))
        (prodBitEncoding natBitEncoding natBitEncoding)).encode
          (((((input.host.shape, input.removed.val),
            List.ofFn input.host.signatureCode),
            input.gadget),
            (input.host.shape.boundaryCount,
              input.host.shape.arity input.removed))) := by
  rfl

/-- Cut the selected host vertex, reverse the gadget boundary, then take
their labelled disjoint union. All three steps are finite TM2 programs. -/
private noncomputable def joinedInsertionProgram {α : Type}
    (encoding : BitEncoding α) :
    Program
      (ValidVertexExcisionInput α × LabelledCode (fun _ => α))
      (LabelledCode (fun _ => α))
      (prodBitEncoding
        (validVertexExcisionInputBitEncoding encoding)
        (rawBackedBitEncoding (fun _ => encoding)))
      (rawBackedBitEncoding (fun _ => encoding)) :=
  (disjointUnionConstantProgramRawBacked encoding).comp
    ((exciseConstantProgramRawBacked encoding).parallel
      (reverseBoundaryConstantProgramRawBacked encoding))

/-- Reinterpret a dependent constant-type table as a vertex-label list.
The bitstrings are exactly equal, so the identity TM2 suffices. -/
private noncomputable def flattenWithCountsProgram {α : Type}
    (encoding : BitEncoding α) :
    Program
      (LabelledCode (fun _ => α) × (ℕ × ℕ))
      ((ShapeCode × List α) × (ℕ × ℕ))
      (prodBitEncoding
        (rawBackedBitEncoding (fun _ => encoding)) countPairEncoding)
      (prodBitEncoding (flatEncoding encoding) countPairEncoding) where
  run input := (flat α input.1, input.2)
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := id)
      (function := fun input : LabelledCode (fun _ => α) × (ℕ × ℕ) =>
        (flat α input.1, input.2))
      (raw :=
        (Program.identity
          (prodBitEncoding
            (rawBackedBitEncoding (fun _ => encoding))
            countPairEncoding)).outputSize)
    · intro input
      rfl
    · intro input
      rcases input with ⟨code, counts⟩
      simp only [prodBitEncoding_encode, rawBacked_encode_eq_flat,
        Program.identity_run, id_eq]
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := id)
      (function := fun input : LabelledCode (fun _ => α) × (ℕ × ℕ) =>
        (flat α input.1, input.2))
      (raw :=
        (Program.identity
          (prodBitEncoding
            (rawBackedBitEncoding (fun _ => encoding))
            countPairEncoding)).polytime)
    · intro input
      rfl
    · intro input
      rcases input with ⟨code, counts⟩
      simp only [prodBitEncoding_encode, rawBacked_encode_eq_flat,
        Program.identity_run, id_eq]

/-- Route the joined shape, two counts and labels to the valid-fold word. -/
private noncomputable def routeFlatCountsProgram {α : Type}
    (encoding : BitEncoding α) :
    Program
      ((ShapeCode × List α) × (ℕ × ℕ))
      ((ShapeCode × (ℕ × ℕ)) × List α)
      (prodBitEncoding (flatEncoding encoding) countPairEncoding)
      (prodBitEncoding
        (prodBitEncoding ShapeCode.rawBackedBitEncoding countPairEncoding)
        (listBitEncoding encoding)) :=
  (associateLeftProduct ShapeCode.rawBackedBitEncoding
    countPairEncoding (listBitEncoding encoding)).comp
    (((swapProduct (listBitEncoding encoding) countPairEncoding).mapSecond
      ShapeCode.rawBackedBitEncoding).comp
      (associateRightProduct ShapeCode.rawBackedBitEncoding
        (listBitEncoding encoding) countPairEncoding))

/-- The raw finite machine for insertion preparation, before the checked
valid-input and valid-fold encodings are applied. -/
private noncomputable def rawPreparationProgram {α : Type}
    (encoding : BitEncoding α) :
    Program
      ((ValidVertexExcisionInput α × LabelledCode (fun _ => α)) ×
        (ℕ × ℕ))
      ((ShapeCode × (ℕ × ℕ)) × List α)
      (rawInsertionInputEncoding encoding)
      (prodBitEncoding
        (prodBitEncoding ShapeCode.rawBackedBitEncoding countPairEncoding)
        (listBitEncoding encoding)) :=
  (routeFlatCountsProgram encoding).comp
    ((flattenWithCountsProgram encoding).comp
      ((joinedInsertionProgram encoding).mapFirst countPairEncoding))

private theorem rawPreparationProgram_run {α : Type}
    (encoding : BitEncoding α)
    (input : ValidOrientedInsertionInput α) :
    (rawPreparationProgram encoding).run (rawInsertionOfValid input) =
      (((preparedOrientedUnion input).shape,
          (input.host.shape.boundaryCount,
            input.host.shape.arity input.removed)),
        List.ofFn (preparedOrientedUnion input).signatureCode) := by
  rfl

/-- Preparation of the complete valid interface is polynomial-time on a
finite standard two-tape machine. -/
noncomputable def prepareOrientedInsertionProgramRawBacked {α : Type}
    (encoding : BitEncoding α) :
    Program
      (ValidOrientedInsertionInput α)
      (ValidInterfaceGlueInput α)
      (validOrientedInsertionInputBitEncoding encoding)
      (validInterfaceGlueInputBitEncoding encoding) where
  run := prepareOrientedInsertion
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := rawInsertionOfValid)
      (function := prepareOrientedInsertion)
      (raw := (rawPreparationProgram encoding).outputSize)
    · intro input
      rfl
    · intro input
      rw [rawPreparationProgram_run]
      rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := rawInsertionOfValid)
      (function := prepareOrientedInsertion)
      (raw := (rawPreparationProgram encoding).polytime)
    · intro input
      rfl
    · intro input
      rw [rawPreparationProgram_run]
      rfl

/-- A finite standard two-tape polynomial-time machine for complete
oriented insertion of a fixed-type labelled gadget at a selected host
vertex. The machine consumes the explicit valid-input bit word and emits
the raw-backed labelled code. -/
noncomputable def insertOrientedConstantProgramRawBacked {α : Type}
    (encoding : BitEncoding α) :
    Program
      (ValidOrientedInsertionInput α)
      (LabelledCode (fun _ => α))
      (validOrientedInsertionInputBitEncoding encoding)
      (rawBackedBitEncoding (fun _ => encoding)) :=
  ((glueInterfaceConstantProgramRawBacked encoding).comp
    (prepareOrientedInsertionProgramRawBacked encoding)).transport
      insertOrientedConstant (fun _ => rfl)

end Undec.Core.Holant.Diagram.LabelledCode
