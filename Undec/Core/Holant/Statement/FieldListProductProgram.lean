module

public import Undec.Core.Holant.Statement.CoordinateVariableProductSize
public import Undec.Core.Holant.Complexity.Structured.ThreadedListFold
public import Mathlib.Tactic

/-!
# Polynomial-time products in a fixed presented field

An input-length field product has a linear bit-height bound even though
one-step coordinate multiplication uses a bilinear rational formula. The
proof uses shared coordinate denominators for the entire list, then
licenses the standard framed-list TM2 fold.
-/

@[expose] public section

namespace Undec.Core.Holant.Statement

open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Complexity.TM2ThreadedListFold

variable {d : ℕ} (P : Presentation d)

private theorem foldl_mul_eq_consProd
    (entries : List P.K) (initial : P.K) :
    entries.foldl (fun state entry => state * entry) initial =
      (initial :: entries).prod := by
  induction entries generalizing initial with
  | nil => simp
  | cons entry entries ih =>
      simpa [List.foldl_cons, List.prod_cons, mul_assoc]
        using ih (initial * entry)

/-- An arbitrary prefix product fits a linear bound in the initial value
and the consumed framed entries. -/
theorem Presentation.fieldProductFold_size_le
    (initial : P.K) (entries : List P.K) :
    P.bitEncoding.size
        (entries.foldl (fun state entry => state * entry) initial) ≤
      P.variableProductCost *
        (P.bitEncoding.size initial + 1 +
          listEncodingTokenCount P.bitEncoding entries) := by
  rw [foldl_mul_eq_consProd]
  simpa only [listEncodingTokenCount] using
    P.variableListProduct_size_le (initial :: entries)

/-- Every prefix of the field product has polynomially bounded
coordinates uniformly in the complete input. -/
theorem Presentation.fieldProductStep_prefixBound :
    IntermediateStateSizeBound
      P.bitEncoding P.bitEncoding
      (fun input : P.K × P.K => input.1 * input.2)
      (monomialMajorant P.variableProductCost 1) := by
  intro initial entries consumed remaining hsplit
  have hprefix :
      listEncodingTokenCount P.bitEncoding consumed ≤
        listEncodingTokenCount P.bitEncoding entries := by
    have happend := listBitEncoding_size_append
      P.bitEncoding consumed remaining
    rw [← hsplit] at happend
    simp only [listBitEncoding_size] at happend
    have hremaining :
        1 ≤ listEncodingTokenCount P.bitEncoding remaining := by
      induction remaining with
      | nil => simp [listEncodingTokenCount]
      | cons entry remaining ih =>
          simp only [listEncodingTokenCount]
          omega
    omega
  have hstate := P.fieldProductFold_size_le initial consumed
  simp only [stateAfter] at hstate ⊢
  simp only [monomialMajorant_eval, pow_one,
    inputEncoding, prodBitEncoding_size,
    listBitEncoding_size] at ⊢
  have hcost := P.variableProductCost_pos
  nlinarith

/-- Standard polynomial-time fold for arbitrary field products. -/
noncomputable def Presentation.fieldProductFoldProgram :
    Program (P.K × List P.K) P.K
      (inputEncoding P.bitEncoding P.bitEncoding)
      P.bitEncoding :=
  threadedListFold P.bitEncoding P.bitEncoding
    P.multiplicationProgram P.variableProductCost 1
    P.fieldProductStep_prefixBound

/-- Product of any input-length list of presented-field values in
standard polynomial time. -/
noncomputable def Presentation.fieldListProduct :
    Program (List P.K) P.K
      (listBitEncoding P.bitEncoding) P.bitEncoding := by
  let E := listBitEncoding P.bitEncoding
  let initial := constant E P.bitEncoding 1
  let input := initial.fanout (Program.identity E)
  exact (P.fieldProductFoldProgram.comp input).transport
    List.prod
    (by
      intro entries
      change entries.foldl
        (fun state entry => state * entry) 1 = entries.prod
      simpa using foldl_mul_eq_consProd P entries 1)

@[simp] theorem Presentation.fieldListProduct_run
    (entries : List P.K) :
    P.fieldListProduct.run entries = entries.prod :=
  rfl

end Undec.Core.Holant.Statement
