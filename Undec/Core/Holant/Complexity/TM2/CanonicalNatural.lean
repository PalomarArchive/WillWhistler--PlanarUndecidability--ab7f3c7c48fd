module

public import Undec.Core.Holant.Complexity.EncodingTransport
public import Undec.Core.Holant.Complexity.Structured.Constant
public import Undec.Core.Holant.Complexity.Structured.ProductRouting
public import Undec.Core.Holant.Complexity.TM2.BinaryAddition

/-!
# Canonicalizing an arbitrary little-endian natural word

Raw record routers accept any Boolean word as a natural number, including
trailing zeroes.  The existing finite binary-adder normalizes its output.
Adding the empty word therefore supplies a finite polynomial-time converter
from the opaque word encoding to the canonical natural encoding.  The
construction uses only audited data routing and the raw adder.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2CanonicalNatural

open Undec.Core.Holant.Complexity.Structured

/-- Prepare `(word, [])` using finite structured machines. -/
noncomputable def pairZeroProgram :
    Program (List Bool) (List Bool × List Bool)
      bitstringEncoding
      (prodBitEncoding bitstringEncoding bitstringEncoding) :=
  (Program.identity bitstringEncoding).fanout
    (constant bitstringEncoding bitstringEncoding [])

@[simp]
theorem pairZeroProgram_run (word : List Bool) :
    pairZeroProgram.run word = (word, []) :=
  rfl

/-- The audited binary-adder machine, with zero incoming carry. -/
noncomputable def addZeroProgram :
    Program (List Bool × List Bool) (List Bool)
      (prodBitEncoding bitstringEncoding bitstringEncoding)
      bitstringEncoding where
  run := TM2BinaryAddition.sumWords false
  outputSize :=
    TM2BinaryAddition.sumWords_polynomialOutputSize false
  polytime :=
    TM2BinaryAddition.sumWords_polytime false

/-- A raw-word machine that returns the canonical binary word denoting
the input's little-endian value. -/
noncomputable def canonicalWordProgram :
    Program (List Bool) (List Bool)
      bitstringEncoding bitstringEncoding :=
  addZeroProgram.comp pairZeroProgram

theorem canonicalWordProgram_run (word : List Bool) :
    canonicalWordProgram.run word =
      natBitEncoding.encode (littleEndianValue word) := by
  simp only [canonicalWordProgram, Program.comp_run,
    pairZeroProgram_run, addZeroProgram,
    TM2BinaryAddition.sumWords]
  rw [binarySumWords_eq_encode]
  simp [littleEndianValue]

/-- Decoding an arbitrary little-endian word to a canonically encoded
natural is polynomial-time on one explicit finite TM2. -/
theorem littleEndianValue_polytime :
    PolytimeComputable
      bitstringEncoding natBitEncoding littleEndianValue := by
  exact Undec.Core.Holant.Complexity.PolytimeComputable.transport_encoding
    (fun word : List Bool => word)
    littleEndianValue
    (fun _ => rfl)
    (fun word => canonicalWordProgram_run word)
    canonicalWordProgram.polytime

/-- The canonical value occupies at most polynomially many input bits. -/
theorem littleEndianValue_polynomialOutputSize :
    PolynomialOutputSize
      bitstringEncoding natBitEncoding littleEndianValue := by
  exact Undec.Core.Holant.Complexity.PolynomialOutputSize.transport_encoding
    (fun word : List Bool => word)
    littleEndianValue
    (fun _ => rfl)
    (fun word => canonicalWordProgram_run word)
    canonicalWordProgram.outputSize

/-- Packaged converter for use in larger record routes. -/
noncomputable def valueProgram :
    Program (List Bool) ℕ
      bitstringEncoding natBitEncoding where
  run := littleEndianValue
  outputSize := littleEndianValue_polynomialOutputSize
  polytime := littleEndianValue_polytime

/-- Write a canonical natural as an opaque Boolean word.  The input and
output encodings use literally the same bits, so mathlib's identity TM2
is a complete implementation. -/
noncomputable def wordProgram :
    Program ℕ (List Bool)
      natBitEncoding bitstringEncoding where
  run := natBitEncoding.encode
  outputSize :=
    Undec.Core.Holant.Complexity.PolynomialOutputSize.transport_encoding
      (rawFunction := id)
      (fun value : ℕ => value)
      natBitEncoding.encode
      (fun _ => rfl)
      (fun _ => rfl)
      (Program.identity natBitEncoding).outputSize
  polytime :=
    Undec.Core.Holant.Complexity.PolytimeComputable.transport_encoding
      (rawFunction := id)
      (fun value : ℕ => value)
      natBitEncoding.encode
      (fun _ => rfl)
      (fun _ => rfl)
      (Program.identity natBitEncoding).polytime

end Undec.Core.Holant.Complexity.TM2CanonicalNatural
