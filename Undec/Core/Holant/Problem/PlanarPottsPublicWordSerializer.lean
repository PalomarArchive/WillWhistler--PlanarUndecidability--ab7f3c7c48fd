module

public import Undec.Core.Holant.Problem.PlanarPottsPendantWordSize
public import Undec.Core.Holant.Problem.CountingCircuitFieldsSerializer
public import Undec.Core.Holant.Problem.PlanarPottsSourceTableProgram

/-!
# Physical serializer for numbered planar Potts fields

The canonical framed pair `(dart count, concatenated numeric tables)`
is printed as exactly the official `PlanarPottsInput` word using the
existing natural/list encoders and pair punctuation machine. The input
tables can come from any checked planar-map construction.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Bridge
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "NL" => listBitEncoding N
local notation "B" => alphabetWordBitEncoding

/-- Standard polynomial-time TM2 serializer for public Potts fields. -/
noncomputable def publicFieldsWord :
    Program (ℕ × List ℕ) (List Alphabet)
      (prodBitEncoding N NL) B :=
  CircuitFieldsSerializer.pairWords.comp
    (CircuitFieldsSerializer.naturalWord.parallel
      CircuitFieldsSerializer.naturalListWord)

@[simp]
theorem publicFieldsWord_run (fields : ℕ × List ℕ) :
    publicFieldsWord.run fields =
      encodePair encodeNat (encodeList encodeNat) fields := by
  rcases fields with ⟨count, table⟩
  rfl

/-- On a certified input, the physical serializer emits its exact
official source word from its canonical framed fields. -/
theorem publicFieldsWord_input (input : PlanarPottsInput) :
    publicFieldsWord.run (numericPottsPublicFields input) =
      encodePlanarPottsInput input := by
  simp [numericPottsPublicFields,
    encodePlanarPottsInput, publicFieldsWord_run,
    numericPottsTables]

end Undec.Core.Holant.Problem.Potts
