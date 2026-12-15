module

public import Undec.Core.Holant.Complexity.Structured.FramedListRepeat
public import Undec.Core.Holant.Complexity.Structured.UnaryArithmetic
public import Undec.Core.Holant.Complexity.EncodingTransport

/-!
# Input-paid unary multiplication

The existing framed-list repeater duplicates a list once per unary
marker. Interpreting both the source and result as unit-marker lists
gives exact unary multiplication with a standard polynomial-time TM2.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.Structured

open Undec.Core.Holant
open Undec.Core.Holant.Complexity

private def unaryMulMarkerInput (pair : ℕ × ℕ) :
    List Unit × ℕ :=
  (List.replicate pair.1 (), pair.2)

private theorem unaryMulMarkerInput_encode (pair : ℕ × ℕ) :
    (prodBitEncoding (listBitEncoding unitBitEncoding)
      unaryNatBitEncoding).encode (unaryMulMarkerInput pair) =
    (prodBitEncoding unaryNatBitEncoding
      unaryNatBitEncoding).encode pair :=
  rfl

private theorem replicate_unit_flatten (first second : ℕ) :
    (List.replicate second (List.replicate first ())).flatten =
      List.replicate (first * second) () := by
  induction second with
  | zero => simp
  | succ second ih =>
      simp only [List.replicate_succ, List.flatten_cons, ih,
        Nat.mul_succ, List.replicate_add]
      rw [← List.replicate_add, ← List.replicate_add]
      congr 1
      omega

private theorem unaryMulMarkerOutput_encode (pair : ℕ × ℕ) :
    (listBitEncoding unitBitEncoding).encode
      ((repeatFramedListByUnary unitBitEncoding).run
        (unaryMulMarkerInput pair)) =
      unaryNatBitEncoding.encode (pair.1 * pair.2) := by
  rcases pair with ⟨first, second⟩
  simp only [unaryMulMarkerInput,
    repeatFramedListByUnary_run]
  rw [replicate_unit_flatten]
  rfl

/-- Multiply two input-paid unary naturals. -/
noncomputable def mulUnary :
    Program (ℕ × ℕ) ℕ
      (prodBitEncoding unaryNatBitEncoding unaryNatBitEncoding)
      unaryNatBitEncoding where
  run pair := pair.1 * pair.2
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := unaryMulMarkerInput)
      (function := fun pair : ℕ × ℕ => pair.1 * pair.2)
      (raw := (repeatFramedListByUnary unitBitEncoding).outputSize)
    · exact unaryMulMarkerInput_encode
    · exact unaryMulMarkerOutput_encode
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := unaryMulMarkerInput)
      (function := fun pair : ℕ × ℕ => pair.1 * pair.2)
      (raw := (repeatFramedListByUnary unitBitEncoding).polytime)
    · exact unaryMulMarkerInput_encode
    · exact unaryMulMarkerOutput_encode

@[simp] theorem mulUnary_run (first second : ℕ) :
    mulUnary.run (first, second) = first * second :=
  rfl

end Undec.Core.Holant.Complexity.Structured
