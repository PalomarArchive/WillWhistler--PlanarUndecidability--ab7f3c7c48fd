module

public import Undec.Core.Holant.Complexity.Structured.UnaryBoundedConversion
public import Undec.Core.Holant.Complexity.TM2.BitListFramer

/-!
# Costed length of an arbitrary physical bit encoding

The existing finite bit-list framer is independent of the semantic
input type. It can frame the literal bits of any supplied encoding.
Mapping each resulting frame to a unit marker then returns the
physical bit length as a unary natural. This is the size test needed
for a later length-capped row-fold client.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.Structured

open Undec.Core.Holant
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.TM2BitListFramer

/-- Reframe an arbitrary input's literal encoded bit word as a
canonical framed Boolean list. The finite TM2 is the existing raw
bit-list framer. -/
noncomputable def frameEncodedBits
    {α : Type} (encoding : BitEncoding α) :
    Program α (List Bool) encoding
      (listBitEncoding boolBitEncoding) where
  run := encoding.encode
  outputSize := by
    refine ⟨4, 1, ?_⟩
    intro value
    change (listBitEncoding boolBitEncoding).size
      (encoding.encode value) ≤
        4 * (encoding.size value + 1) ^ 1
    rw [framedBoolList_size]
    simp [BitEncoding.size]
    omega
  polytime := by
    refine ⟨{
      tm := machine
      inputAlphabet := Equiv.refl Bool
      outputAlphabet := Equiv.refl Bool
      time := Polynomial.C 3 + Polynomial.C 2 * Polynomial.X
      outputsFun := ?_
    }⟩
    intro value
    unfold Turing.TM2OutputsInTime
    convert frameWord_evalsInTime (encoding.encode value) using 1 <;>
      simp; omega

@[simp] theorem frameEncodedBits_run
    {α : Type} (encoding : BitEncoding α) (value : α) :
    (frameEncodedBits encoding).run value =
      encoding.encode value :=
  rfl

/-- Standard TM2 returning the encoded bit length in unary. It
works for every canonical semantic input, independent of its shape. -/
noncomputable def physicalEncodingSizeUnary
    {α : Type} (encoding : BitEncoding α) :
    Program α ℕ encoding unaryNatBitEncoding :=
  (framedListLengthUnary boolBitEncoding).comp
    (frameEncodedBits encoding)

@[simp] theorem physicalEncodingSizeUnary_run
    {α : Type} (encoding : BitEncoding α) (value : α) :
    (physicalEncodingSizeUnary encoding).run value =
      encoding.size value := by
  simp [physicalEncodingSizeUnary, BitEncoding.size]

end Undec.Core.Holant.Complexity.Structured
