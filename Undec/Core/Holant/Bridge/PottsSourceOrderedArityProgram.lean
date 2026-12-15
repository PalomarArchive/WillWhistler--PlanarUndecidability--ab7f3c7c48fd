module

public import Undec.Core.Holant.Bridge.PottsSourceOrderedPresentation
public import Undec.Core.Holant.Source.MapOrderedRowsRawFields
public import Undec.Core.Holant.Complexity.Structured.FramedListMap
public import Undec.Core.Holant.Complexity.Structured.FramedListLength

/-!
# Source-paid arity and ordered-port tables

The ordered map-to-shape conversion stores both each vertex's degree
and its cyclic port row. The port rows already come from the official
source word; this standard TM2 measures their physical framed lengths
and pairs the degree row with the unchanged port table.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Problem
open Undec.Core.Holant.Source
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "NL" => listBitEncoding N
local notation "NLL" => listBitEncoding NL

noncomputable def pottsSourceOrderedArityProgram :
    Program PlanarPottsInput (List ℕ)
      pottsInputBitEncoding NL :=
  (mapFramedList (lengthFramedList N)).comp
    pottsSourceOrderedPortRowsProgram

@[simp] theorem pottsSourceOrderedArityProgram_run
    (input : PlanarPottsInput) :
    pottsSourceOrderedArityProgram.run input =
      (pottsSourceOrderedPortRowsProgram.run input).map List.length := by
  rfl

theorem pottsSourceOrderedArityProgram_certificate
    (input : PlanarPottsInput) :
    pottsSourceOrderedArityProgram.run input =
      (input.val.canonicalOrderedRowsCertificate input.property.1).rows.map
        List.length := by
  rw [pottsSourceOrderedArityProgram_run,
    pottsSourceOrderedPortRowsProgram_certificate]
  simp

/-- Both numerical fields consumed by the raw shape constructor. -/
noncomputable def pottsSourceOrderedPortFieldsProgram :
    Program PlanarPottsInput (List ℕ × List (List ℕ))
      pottsInputBitEncoding (prodBitEncoding NL NLL) :=
  pottsSourceOrderedArityProgram.fanout
    pottsSourceOrderedPortRowsProgram

theorem pottsSourceOrderedPortFieldsProgram_certificate
    (input : PlanarPottsInput) :
    pottsSourceOrderedPortFieldsProgram.run input =
      ((input.val.canonicalOrderedRowsCertificate input.property.1).rows.map
          List.length,
        (input.val.canonicalOrderedRowsCertificate input.property.1).rows.map
          (List.map Fin.val)) := by
  simp [pottsSourceOrderedPortFieldsProgram,
    pottsSourceOrderedPortRowsProgram_certificate]

/-- The two fields produced from the official source word are exactly
the raw-backed arity and port-flag fields of its certified closed shape. -/
theorem pottsSourceOrderedPortFieldsProgram_rawShape
    (input : PlanarPottsInput) :
    pottsSourceOrderedPortFieldsProgram.run input =
      ((Undec.Core.Holant.Diagram.RawShapeCode.ofShapeCode
        (pottsSourceOrderedPresentation input).toShapeCode).arity,
       (Undec.Core.Holant.Diagram.RawShapeCode.ofShapeCode
        (pottsSourceOrderedPresentation input).toShapeCode).portFlag) := by
  rw [pottsSourceOrderedPortFieldsProgram_certificate]
  rw [← MapOrderedRowsCertificate.rawShape_arity,
    ← MapOrderedRowsCertificate.rawShape_portFlag]
  rfl

end Undec.Core.Holant.Bridge
