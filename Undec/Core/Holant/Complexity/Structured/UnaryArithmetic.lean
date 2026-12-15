module

public import Undec.Core.Holant.Complexity.Structured.UnaryRange
public import Undec.Core.Holant.Complexity.Structured.FramedListAppend
public import Undec.Core.Holant.Complexity.Structured.FramedListDropPrefix

/-!
# Arithmetic on input-paid unary dimensions

Unary addition is framed-list concatenation. The constructor below keeps
the exact public unary encoding at both ends; its running-time certificate
comes from the standard framed-list append machine.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.Structured

open Undec.Core.Holant
open Undec.Core.Holant.Complexity

private def markerInput (input : ℕ × ℕ) :
    List Unit × List Unit :=
  (List.replicate input.1 (), List.replicate input.2 ())

private theorem markerInput_encode (input : ℕ × ℕ) :
    (prodBitEncoding
      (listBitEncoding unitBitEncoding)
      (listBitEncoding unitBitEncoding)).encode
        (markerInput input) =
      (prodBitEncoding unaryNatBitEncoding
        unaryNatBitEncoding).encode input := by
  rfl

private theorem markerOutput_encode (input : ℕ × ℕ) :
    (listBitEncoding unitBitEncoding).encode
        ((appendFramedList unitBitEncoding).run
          (markerInput input)) =
      unaryNatBitEncoding.encode (input.1 + input.2) := by
  rw [appendFramedList_run]
  change (listBitEncoding unitBitEncoding).encode
      (List.replicate input.1 () ++ List.replicate input.2 ()) =
    (listBitEncoding unitBitEncoding).encode
      (List.replicate (input.1 + input.2) ())
  rw [← List.replicate_add]

/-- A standard two-tape machine adds two unary dimensions by concatenating
their physical marker lists. -/
noncomputable def addUnary :
    Program (ℕ × ℕ) ℕ
      (prodBitEncoding unaryNatBitEncoding unaryNatBitEncoding)
      unaryNatBitEncoding where
  run input := input.1 + input.2
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := markerInput)
      (function := fun input : ℕ × ℕ => input.1 + input.2)
      (raw := (appendFramedList unitBitEncoding).outputSize)
    · exact markerInput_encode
    · exact markerOutput_encode
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := markerInput)
      (function := fun input : ℕ × ℕ => input.1 + input.2)
      (raw := (appendFramedList unitBitEncoding).polytime)
    · exact markerInput_encode
    · exact markerOutput_encode

@[simp] theorem addUnary_run (first second : ℕ) :
    addUnary.run (first, second) = first + second :=
  rfl

/-- A standard two-tape unary predecessor removes one physical marker.
It returns zero on zero, as natural-number subtraction does. -/
noncomputable def predecessorUnary :
    Program ℕ ℕ unaryNatBitEncoding unaryNatBitEncoding where
  run value := value - 1
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := fun value : ℕ => List.replicate value ())
      (function := fun value : ℕ => value - 1)
      (raw := (dropPrefixFramedList unitBitEncoding 1).outputSize)
    · intro _; rfl
    · intro value
      simp [dropPrefixFramedList_run, List.drop_replicate]
      rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun value : ℕ => List.replicate value ())
      (function := fun value : ℕ => value - 1)
      (raw := (dropPrefixFramedList unitBitEncoding 1).polytime)
    · intro _; rfl
    · intro value
      simp [dropPrefixFramedList_run, List.drop_replicate]
      rfl

@[simp]
theorem predecessorUnary_run (value : ℕ) :
    predecessorUnary.run value = value - 1 :=
  rfl

end Undec.Core.Holant.Complexity.Structured
