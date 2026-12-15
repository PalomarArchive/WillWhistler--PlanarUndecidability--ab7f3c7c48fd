module

public import Undec.Core.Holant.Complexity.Structured.UnaryMultiplication
public import Undec.Core.Holant.Complexity.Structured.PhysicalEncodingSize

/-!
# Costed unary polynomial budget from a physical source word

For fixed natural constants `c` and `e`, this standard TM2 prints
the unary value `c · (sourceBits + 1)^e` from any supplied canonical
bit encoding. A later application must separately prove that its
desired physical prefix height is at most this budget. The machine
does not certify that mathematical domination claim itself.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.Structured

open Undec.Core.Holant
open Undec.Core.Holant.Complexity

/-- Unary successor by appending one physical marker. -/
noncomputable def successorUnary :
    Program ℕ ℕ unaryNatBitEncoding unaryNatBitEncoding :=
  addUnary.comp
    ((Program.identity unaryNatBitEncoding).fanout
      (constant unaryNatBitEncoding unaryNatBitEncoding 1))

@[simp] theorem successorUnary_run (n : ℕ) :
    successorUnary.run n = n + 1 := by
  simp [successorUnary]

/-- Raise one unary natural to a fixed, compile-time exponent. -/
noncomputable def powerUnary : (exponent : ℕ) →
    Program ℕ ℕ unaryNatBitEncoding unaryNatBitEncoding
  | 0 => constant unaryNatBitEncoding unaryNatBitEncoding 1
  | exponent + 1 =>
      mulUnary.comp
        ((powerUnary exponent).fanout
          (Program.identity unaryNatBitEncoding))

@[simp] theorem powerUnary_run (exponent n : ℕ) :
    (powerUnary exponent).run n = n ^ exponent := by
  induction exponent with
  | zero => rfl
  | succ exponent ih =>
      simp [powerUnary, ih, pow_succ]

/-- Print the fixed monomial majorant in unary from a unary source
length. The exponent is fixed when constructing the finite machine. -/
noncomputable def unaryMonomialMajorant
    (constant exponent : ℕ) :
    Program ℕ ℕ unaryNatBitEncoding unaryNatBitEncoding :=
  mulUnary.comp
    ((Structured.constant unaryNatBitEncoding
        unaryNatBitEncoding constant).fanout
      ((powerUnary exponent).comp successorUnary))

@[simp] theorem unaryMonomialMajorant_run
    (constant exponent n : ℕ) :
    (unaryMonomialMajorant constant exponent).run n =
      constant * (n + 1) ^ exponent := by
  simp [unaryMonomialMajorant]

/-- Source-paid physical budget: `c · (encoded input bits + 1)^e`,
returned in unary by a standard polynomial-time TM2. The caller
chooses an encoding of the *complete* public/supplied source packet. -/
noncomputable def physicalMonomialBudget
    {α : Type} (encoding : BitEncoding α)
    (constant exponent : ℕ) :
    Program α ℕ encoding unaryNatBitEncoding :=
  (unaryMonomialMajorant constant exponent).comp
    (physicalEncodingSizeUnary encoding)

@[simp] theorem physicalMonomialBudget_run
    {α : Type} (encoding : BitEncoding α)
    (constant exponent : ℕ) (source : α) :
    (physicalMonomialBudget encoding constant exponent).run
        source =
      constant * (encoding.size source + 1) ^ exponent := by
  simp [physicalMonomialBudget]

end Undec.Core.Holant.Complexity.Structured
