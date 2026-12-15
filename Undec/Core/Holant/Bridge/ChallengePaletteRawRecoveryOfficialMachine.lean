module

public import Undec.Core.Holant.Bridge.ChallengePaletteRawRecoveryDependentMachine
public import Undec.Core.Holant.Bridge.ChallengePaletteRawRecoverySize
public import Undec.Core.Holant.Bridge.ChallengeOfficialOutputEncoding

/-!
# Official planar-input output of palette-code recovery

The flat recovery machine emits the dependent raw-code bits. The existing
serializer changes those bits to the statement's official three-bit
alphabet representation. The source carries the palette and plane
certificate needed to package the output as a valid `PlaneInput`.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge
open Undec.Core.Holant
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Statement
open Undec.Core.Holant.Bridge.ClosedPortTableUniform

theorem recoverClosedPaletteInput_polytime_rawBacked
    {d : ℕ} (P : Presentation d) :
    PolytimeComputable
      (closedPaletteCodeRawBackedBitEncoding P)
      (planeInputRawBackedBitEncoding P)
      (recoverClosedPaletteInput P) := by
  apply PolytimeComputable.transport_encoding
    (inputMap := fun input : ClosedPaletteCode P => input.val)
    (function := recoverClosedPaletteInput P)
    (raw := recoveredFlatCodeProgram.polytime)
  · intro input
    rfl
  · intro input
    change flatCodeEncoding.encode (recoveredFlatCodeByTables input.val) =
      rawCodeBitEncoding.encode (recoverClosedPaletteInput P input).val
    rw [recoveredFlatCodeByTables_eq_flattenCode input.val
      input.property.1.wellFormed input.property.2
      input.property.1.colorConsistent.2]
    exact flattenCode_encode_eq (recoverClosedPaletteInput P input).val

theorem recoverClosedPaletteInput_outputSize_rawBackedMachine
    {d : ℕ} (P : Presentation d) :
    PolynomialOutputSize
      (closedPaletteCodeRawBackedBitEncoding P)
      (planeInputRawBackedBitEncoding P)
      (recoverClosedPaletteInput P) := by
  apply PolynomialOutputSize.transport_encoding
    (inputMap := fun input : ClosedPaletteCode P => input.val)
    (function := recoverClosedPaletteInput P)
    (raw := recoveredFlatCodeProgram.outputSize)
  · intro input
    rfl
  · intro input
    change flatCodeEncoding.encode (recoveredFlatCodeByTables input.val) =
      rawCodeBitEncoding.encode (recoverClosedPaletteInput P input).val
    rw [recoveredFlatCodeByTables_eq_flattenCode input.val
      input.property.1.wellFormed input.property.2
      input.property.1.colorConsistent.2]
    exact flattenCode_encode_eq (recoverClosedPaletteInput P input).val

theorem recoverClosedPaletteInput_polytime_official
    {d : ℕ} (P : Presentation d) :
    PolytimeComputable
      (closedPaletteCodeRawBackedBitEncoding P)
      (planeInputBitEncoding P)
      (recoverClosedPaletteInput P) := by
  simpa only [Function.comp_def, id_eq] using
    (PolytimeComputable.comp
      (planeInput_rawBackedToOfficial_polytime P)
      (recoverClosedPaletteInput_polytime_rawBacked P)
      (recoverClosedPaletteInput_outputSize_rawBackedMachine P))

noncomputable def recoverClosedPaletteInputOfficialProgram
    {d : ℕ} (P : Presentation d) :
    Undec.Core.Holant.Complexity.Structured.Program
      (ClosedPaletteCode P) (PlaneInput P)
      (closedPaletteCodeRawBackedBitEncoding P)
      (planeInputBitEncoding P) where
  run := recoverClosedPaletteInput P
  outputSize := recoverClosedPaletteInput_polynomialOutputSize_rawBacked P
  polytime := recoverClosedPaletteInput_polytime_official P

end Undec.Core.Holant.Bridge
