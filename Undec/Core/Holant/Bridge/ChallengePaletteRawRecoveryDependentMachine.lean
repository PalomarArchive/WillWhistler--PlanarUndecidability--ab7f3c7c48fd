module

public import Undec.Core.Holant.Bridge.ChallengePaletteRawRecoveryFlatCode
public import Undec.Core.Holant.Encoding.Subtype

/-!
# Polynomial-time dependent RawCode recovery

Valid closed bipartite source codes carry their correctness proofs in a
subtype, encoded with the same bits as the underlying labelled code. The
flat-code machine computes the exact representation of statement recovery.
The existing byte equality for `RawCode` then transports its standard TM2
witness and polynomial output bound to the dependent output type.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge
open Undec.Core.Holant
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Diagram
open Undec.Core.Holant.Statement
open Undec.Core.Holant.Bridge.ClosedPortTableUniform

/-- Closed, well-formed, bipartite numeric codes, carrying their source
invariants but retaining exactly the underlying source-code bits. -/
abbrev RecoverableClosedCode :=
  {code : LabelledCode (fun _ => Bool × ℕ) //
    code.shape.WellFormed ∧
      code.shape.boundaryCount = 0 ∧
      BipartiteEdges code}

noncomputable def recoverableClosedCodeEncoding :
    BitEncoding RecoverableClosedCode :=
  BitEncoding.restrict closedLabelledRawBackedBitEncoding
    (fun code => code.shape.WellFormed ∧
      code.shape.boundaryCount = 0 ∧ BipartiteEdges code)

/-- Statement recovery as an exact function on valid closed sources. -/
def recoverClosedRawCodeOn (source : RecoverableClosedCode) :
    RawCode :=
  recoverClosedRawCode source.val source.property.1
    source.property.2.1 source.property.2.2

/-- The actual dependent `RawCode` serialization is computed by the same
standard polynomial-time machine as the flattened code. -/
theorem recoverClosedRawCodeOn_polytime :
    PolytimeComputable recoverableClosedCodeEncoding
      rawCodeBitEncoding recoverClosedRawCodeOn := by
  apply PolytimeComputable.transport_encoding
    (inputMap := fun source : RecoverableClosedCode => source.val)
    (function := recoverClosedRawCodeOn)
    (raw := recoveredFlatCodeProgram.polytime)
  · intro source
    rfl
  · intro source
    change flatCodeEncoding.encode (recoveredFlatCodeByTables source.val) = _
    rw [recoveredFlatCodeByTables_eq_flattenCode source.val
      source.property.1 source.property.2.1 source.property.2.2]
    exact flattenCode_encode_eq (recoverClosedRawCodeOn source)

theorem recoverClosedRawCodeOn_polynomialOutputSize :
    PolynomialOutputSize recoverableClosedCodeEncoding
      rawCodeBitEncoding recoverClosedRawCodeOn := by
  apply PolynomialOutputSize.transport_encoding
    (inputMap := fun source : RecoverableClosedCode => source.val)
    (function := recoverClosedRawCodeOn)
    (raw := recoveredFlatCodeProgram.outputSize)
  · intro source
    rfl
  · intro source
    change flatCodeEncoding.encode (recoveredFlatCodeByTables source.val) = _
    rw [recoveredFlatCodeByTables_eq_flattenCode source.val
      source.property.1 source.property.2.1 source.property.2.2]
    exact flattenCode_encode_eq (recoverClosedRawCodeOn source)

end Undec.Core.Holant.Bridge
