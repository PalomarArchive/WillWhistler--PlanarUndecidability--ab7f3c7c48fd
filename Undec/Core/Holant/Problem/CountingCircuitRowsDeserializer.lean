module

public import Undec.Core.Holant.Problem.CountingCircuitEncoding
public import Undec.Core.Holant.Problem.PlanarPottsSourceTableProgram
public import Undec.Core.Holant.Bridge.EncodedRecoveryProgram
public import Undec.Core.Holant.Complexity.Structured.FramedListMap

/-!
# Physical parser for the public nested circuit gate rows

Each gate is a bracketed list of three binary naturals. The existing
balanced-list scanner separates the outer rows, and the existing
natural-list parser recovers the canonical numeric frames within each.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.CircuitRowsDeserializer

open scoped Classical
open Undec.Core.Holant.Statement
open Undec.Core.Holant.Bridge
open Undec.Core.Holant.Complexity.Structured

/-- Bitized public word of a nested numeric circuit row table. -/
noncomputable abbrev bitizedRowsEncoding :
    BitEncoding (List (List ℕ)) :=
  bitizedEncoding
    (encodeList (encodeList encodeNat))
    SequentialBooleanCircuit.encodeRawGateRows_injective

/-- Checked parser from the bitized public row-table word to nested
canonical Boolean frames of binary naturals. -/
noncomputable def toCanonical :
    Program (List (List ℕ)) (List (List ℕ))
      bitizedRowsEncoding
      (listBitEncoding (listBitEncoding natBitEncoding)) :=
  ((mapFramedList Potts.bitizedNaturalListToFramed).comp
    (bitizedStatementListToFramedProgram
      (encodeList encodeNat)
      encodeNatList_injective
      SequentialBooleanCircuit.encodeRawGateRows_injective
      (fun row => wrapped_encodeList encodeNat row
        (by intro number _; exact bracketWord_encodeNat number)))).transport
    id (by intro rows; change rows.map id = rows; simp)

@[simp] theorem toCanonical_run (rows : List (List ℕ)) :
    toCanonical.run rows = rows := rfl

end Undec.Core.Holant.Problem.CircuitRowsDeserializer
