module

public import Undec.Core.Holant.Bridge.GadgetCanonicalReduction
public import Undec.Core.Holant.Reduction.FiniteQueryComposition
public import Undec.Core.Holant.Complexity.Structured.FramedListSingleton
public import Undec.Core.Holant.Complexity.Structured.FramedListSelect
public import Undec.Core.Holant.Complexity.Structured.ProductRouting

/-!
# Gadget substitution as a finite-query reduction

The total substitution program gives one source-palette query and a
coefficient. This file exposes the exact reduction equation and Boolean
framed-list machines for its query and recovery functions. The recovery
function is defined on arbitrary answer lists using zero as the missing
first answer; correctness only concerns its actual singleton transcript.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Reduction.Exact

variable {d : ℕ} (P : Presentation d)
variable (newLeft newRight : List (Statement.Signature P.K d))
variable (family : FixedPaletteSubstitution P newLeft newRight)

local notation:max "extendedEncoding" P:arg newLeft:arg newRight:arg =>
  planeInputBitEncoding (Presentation.extend P newLeft newRight)

local notation:max "answerEncoding" P:arg =>
  listBitEncoding (valueBitEncoding P)

/-- Exactly one planar source-palette query, with the exact correction
coefficient applied by the recovery function. -/
noncomputable def gadgetFiniteQuery :
    FiniteQuery
      (planarHolantTarget (P.extend newLeft newRight))
      (planarHolantTarget P) where
  queries input :=
    [(gadgetSubstitutionProgram P newLeft newRight family).run input |>.1]
  recover input answers :=
    ((gadgetSubstitutionProgram
      P newLeft newRight family).run input).2 *
        (answers[0]?.getD (0 : P.K) : P.K)
  correct input := by
    change ((gadgetSubstitutionProgram
        P newLeft newRight family).run input).2 *
        planarHolantTarget P
          ((gadgetSubstitutionProgram
            P newLeft newRight family).run input).1 =
      holant (P.palette.extend newLeft newRight) input.val
    exact (gadgetSubstitutionProgram_value
      P newLeft newRight family input).symm

/-- The singleton query list is produced by standard framed-list machines
from the total substitution program. -/
noncomputable def gadgetFiniteQueryQueriesProgram :
    Program (PlaneInput (P.extend newLeft newRight))
      (List (PlaneInput P))
      (extendedEncoding P newLeft newRight)
      (listBitEncoding (planeInputBitEncoding P)) :=
  (singletonFramedList (planeInputBitEncoding P)).comp
    ((projectFirst (planeInputBitEncoding P)
      (valueBitEncoding P)).comp
        (gadgetSubstitutionProgram P newLeft newRight family))

@[simp]
theorem gadgetFiniteQueryQueriesProgram_run
    (input : PlaneInput (P.extend newLeft newRight)) :
    (gadgetFiniteQueryQueriesProgram
      P newLeft newRight family).run input =
        (gadgetFiniteQuery P newLeft newRight family).queries input :=
  rfl

/-- Multiply the queried answer by the original input's exact gadget
coefficient. A physical indexed-list selector handles every answer list. -/
noncomputable def gadgetFiniteQueryRecoveryProgram :
    Program
      (PlaneInput (P.extend newLeft newRight) × List P.K)
      P.K
      (prodBitEncoding
        (extendedEncoding P newLeft newRight)
        (answerEncoding P))
      (valueBitEncoding P) := by
  let E := extendedEncoding P newLeft newRight
  let A := answerEncoding P
  let I := prodBitEncoding E A
  let source : Program
      (PlaneInput (P.extend newLeft newRight) × List P.K)
      (PlaneInput (P.extend newLeft newRight)) I E :=
    projectFirst E A
  let answers : Program
      (PlaneInput (P.extend newLeft newRight) × List P.K)
      (List P.K) I A :=
    projectSecond E A
  let coefficient : Program
      (PlaneInput (P.extend newLeft newRight) × List P.K)
      P.K I (valueBitEncoding P) :=
    ((projectSecond (planeInputBitEncoding P)
      (valueBitEncoding P)).comp
        (gadgetSubstitutionProgram P newLeft newRight family)).comp
          source
  let firstAnswer : Program
      (PlaneInput (P.extend newLeft newRight) × List P.K)
      P.K I (valueBitEncoding P) :=
    (selectFramedListGetD (valueBitEncoding P) 0).comp
      ((constant I natBitEncoding 0).fanout answers)
  exact (bitizedFieldMultiplicationProgram P).comp
    (coefficient.fanout firstAnswer)

@[simp]
theorem gadgetFiniteQueryRecoveryProgram_run
    (input : PlaneInput (P.extend newLeft newRight) × List P.K) :
    (gadgetFiniteQueryRecoveryProgram
      P newLeft newRight family).run input =
        (gadgetFiniteQuery P newLeft newRight family).recover
          input.1 input.2 := by
  rcases input with ⟨source, answers⟩
  simp [gadgetFiniteQueryRecoveryProgram,
    gadgetFiniteQuery, selectFramedListGetD_run]

end Undec.Core.Holant.Bridge
