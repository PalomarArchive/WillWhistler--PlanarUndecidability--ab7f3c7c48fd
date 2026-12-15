module

public import Undec.Core.Holant.Diagram.CodeRawBackedGlueFoldSize
public import Undec.Core.Holant.Diagram.RawGlueFoldMachine
public import Undec.Core.Holant.Complexity.EncodingTransport

/-!
# Finite TM2 for valid dependent interface gluing

The exact input format is a raw-backed dependent shape, outer-boundary
count, and interface arity, with well-formedness and the flat boundary-count
equation checked by the decoder.  The latter equation ensures that the
original boundary-flag table physically contains at least `arity` entries.
The bounded raw machine therefore performs the complete specified fold,
and literal raw/dependent equality transports its finite TM2 witness.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.ShapeCode

/-- Decodable raw-backed representation of a valid interface code with its
two layout counts. -/
noncomputable def validInterfaceGlueInputBitEncoding :
    BitEncoding ValidInterfaceGlueInput := by
  classical
  exact
    { encode entry :=
        (prodBitEncoding rawBackedBitEncoding
          (prodBitEncoding natBitEncoding natBitEncoding)).encode
            (entry.input.code, (entry.outer, entry.arity))
      decode bits := do
        let (code, outer, arity) ←
          (prodBitEncoding rawBackedBitEncoding
            (prodBitEncoding natBitEncoding natBitEncoding)).decode bits
        if hwell : code.WellFormed then
          if hboundary : code.boundaryCount =
              interfaceBoundaryCount outer arity then
            some
              { outer := outer
                arity := arity
                input :=
                  { code := code
                    wellFormed := hwell
                    boundaryCount_eq := hboundary } }
          else none
        else none
      decode_encode entry := by
        rcases entry with
          ⟨outer, arity, ⟨code, hwell, hboundary⟩⟩
        simp [hwell, hboundary] }

/-- Exact raw input bytes for a valid dependent interface layout. -/
theorem rawBacked_glueInterface_input_encode
    (entry : ValidInterfaceGlueInput) :
    RawShapeCode.glueInterfaceInputBitEncoding.encode
        (RawShapeCode.ofShapeCode entry.input.code,
          (entry.outer, entry.arity)) =
      validInterfaceGlueInputBitEncoding.encode entry :=
  rfl

/-- A valid interface arity is bounded by the number of physical entries
in the raw boundary-flag table used as the machine's driver. -/
theorem interfaceArity_le_rawBoundaryRows
    (entry : ValidInterfaceGlueInput) :
    entry.arity ≤
      (RawShapeCode.ofShapeCode
        entry.input.code).boundaryFlag.length := by
  have htables :=
    RawShapeCode.ofShapeCode_tablesWellSized
      entry.input.code
  have hlen := htables.boundaryTable.1
  have hcount := entry.input.boundaryCount_eq
  change
    (RawShapeCode.ofShapeCode
      entry.input.code).boundaryFlag.length =
        entry.input.code.boundaryCount at hlen
  rw [hlen, hcount]
  unfold interfaceBoundaryCount
  omega

/-- The physically bounded raw program emits exactly the raw tables of
the valid dependent complete interface fold. -/
theorem rawBacked_glueInterface_output_encode
    (entry : ValidInterfaceGlueInput) :
    RawShapeCode.bitEncoding.encode
        (RawShapeCode.glueInterfaceBoundedProgram.run
          (RawShapeCode.ofShapeCode entry.input.code,
            (entry.outer, entry.arity))) =
      rawBackedBitEncoding.encode
        entry.input.glueInterface := by
  rw [RawShapeCode.glueInterfaceBoundedProgram_run
    _ _ _ (interfaceArity_le_rawBoundaryRows entry)]
  rw [rawBackedBitEncoding_encode,
    ← RawShapeCode.glueInterface_ofShapeCode
      entry.outer entry.arity entry.input]

/-- The complete valid dependent interface fold is computed by a finite
standard TM2 in polynomial time under exact raw-backed encodings. -/
theorem glueInterface_polytime_rawBacked :
    Undec.Core.Holant.Complexity.PolytimeComputable
      validInterfaceGlueInputBitEncoding rawBackedBitEncoding
      (fun entry : ValidInterfaceGlueInput =>
        entry.input.glueInterface) := by
  exact Undec.Core.Holant.Complexity.PolytimeComputable.transport_encoding
    (rawFunction := RawShapeCode.glueInterfaceBoundedProgram.run)
    (inputMap := fun entry : ValidInterfaceGlueInput =>
      (RawShapeCode.ofShapeCode entry.input.code,
        (entry.outer, entry.arity)))
    (function := fun entry : ValidInterfaceGlueInput =>
      entry.input.glueInterface)
    rawBacked_glueInterface_input_encode
    rawBacked_glueInterface_output_encode
    RawShapeCode.glueInterfaceBoundedProgram.polytime

/-- The same exact-byte transport supplies a uniform polynomial output
bound under the complete encoded input word. -/
theorem glueInterface_polynomialOutputSize_rawBackedInput :
    Undec.Core.Holant.Complexity.PolynomialOutputSize
      validInterfaceGlueInputBitEncoding rawBackedBitEncoding
      (fun entry : ValidInterfaceGlueInput =>
        entry.input.glueInterface) := by
  exact Undec.Core.Holant.Complexity.PolynomialOutputSize.transport_encoding
    (rawFunction := RawShapeCode.glueInterfaceBoundedProgram.run)
    (inputMap := fun entry : ValidInterfaceGlueInput =>
      (RawShapeCode.ofShapeCode entry.input.code,
        (entry.outer, entry.arity)))
    (function := fun entry : ValidInterfaceGlueInput =>
      entry.input.glueInterface)
    rawBacked_glueInterface_input_encode
    rawBacked_glueInterface_output_encode
    RawShapeCode.glueInterfaceBoundedProgram.outputSize

/-- Proof-carrying typed complete-fold program for gadget composition. -/
noncomputable def glueInterfaceProgramRawBacked :
    Undec.Core.Holant.Complexity.Structured.Program
      ValidInterfaceGlueInput ShapeCode
      validInterfaceGlueInputBitEncoding rawBackedBitEncoding where
  run entry := entry.input.glueInterface
  outputSize := glueInterface_polynomialOutputSize_rawBackedInput
  polytime := glueInterface_polytime_rawBacked

end Undec.Core.Holant.Diagram.ShapeCode
