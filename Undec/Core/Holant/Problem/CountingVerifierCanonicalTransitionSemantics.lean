module

public import Undec.Core.Holant.Problem.CountingVerifierCanonicalInitialRelationSemantics
public import Undec.Core.Holant.Problem.CountingTM2TransitionRelationCircuit

/-!
# Semantic canonical transition target

The old fixed-machine one-step formula can be transported along the
canonical row-coordinate equivalence. This gives a precise semantic
target for a future direct physical transition printer. The
construction here makes no physical-printing or time claim.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.VerifierCanonicalTransitionSemantics

open scoped Classical
open Undec.Core.Holant.Problem.TM2FiniteBitCoding
open Undec.Core.Holant.Problem.TM2CanonicalBitIndex
open Undec.Core.Holant.Problem.VerifierCanonicalInitialBitStreams
open Undec.Core.Holant.Problem.VerifierCanonicalExplicitBitList
open Undec.Core.Holant.Problem.BooleanExpression

/-- Existing one-step formula, with each input read at its canonical
row coordinate. This definition is semantic; it does not itself give
a uniform source-to-formula machine. -/
noncomputable def stepBit
    (tm : Turing.FinTM2) (palette : Palette tm)
    (width : ℕ) (bit : BitIndex tm width) :
    BooleanExpression (palette.dimension width) :=
  (TM2TotalStepCircuit.totalStepFormula tm width bit).reindex
    (palette.oldToCanonical width)

theorem stepBit_eval
    (tm : Turing.FinTM2) (palette : Palette tm)
    (width : ℕ) (bit : BitIndex tm width)
    (first : Fin (palette.dimension width) → Bool) :
    (stepBit tm palette width bit).eval first =
      (TM2TotalStepCircuit.totalStepFormula tm width bit).eval
        (palette.toOld width first) := by
  rw [stepBit, reindex_eval]
  rfl

/-- One canonical pair-of-rows equation. -/
noncomputable def transitionBit
    (tm : Turing.FinTM2) (palette : Palette tm)
    (width : ℕ) (bit : BitIndex tm width) :
    BooleanExpression
      (palette.dimension width + palette.dimension width) :=
  equal
    ((stepBit tm palette width bit).reindex
      (Fin.castAdd (palette.dimension width)))
    (.input (Fin.natAdd (palette.dimension width)
      (palette.wire width bit)))

theorem transitionBit_eval
    (tm : Turing.FinTM2) (palette : Palette tm)
    (width : ℕ) (bit : BitIndex tm width)
    (first second : Fin (palette.dimension width) → Bool) :
    (transitionBit tm palette width bit).eval
        (Fin.append first second) =
      decide ((stepBit tm palette width bit).eval first =
        second (palette.wire width bit)) := by
  rw [transitionBit, equal_eval, reindex_eval]
  have hleft :
      Fin.append first second ∘
        Fin.castAdd (palette.dimension width) = first := by
    funext index
    exact Fin.append_left first second index
  rw [hleft]
  change decide (_ = Fin.append first second
    (Fin.natAdd (palette.dimension width)
      (palette.wire width bit))) = _
  rw [Fin.append_right]

/-- The canonical local transition relation in the explicit physical
bit order. -/
noncomputable def formula
    (tm : Turing.FinTM2) (palette : Palette tm)
    (width : ℕ) :
    BooleanExpression
      (palette.dimension width + palette.dimension width) :=
  bigAnd ((bitList tm palette width).map
    (transitionBit tm palette width))

theorem formula_eval_true_iff
    (tm : Turing.FinTM2) (palette : Palette tm)
    (width : ℕ)
    (first second : Fin (palette.dimension width) → Bool) :
    (formula tm palette width).eval
        (Fin.append first second) = true ↔
      ∀ bit : BitIndex tm width,
        (stepBit tm palette width bit).eval first =
          second (palette.wire width bit) := by
  rw [formula,
    VerifierCanonicalExplicitBitList.bigAnd_eval_true_iff]
  constructor
  · intro hall bit
    have hterm := hall bit
    rw [transitionBit_eval] at hterm
    exact of_decide_eq_true hterm
  · intro hall bit
    rw [transitionBit_eval]
    exact decide_eq_true (hall bit)

/-- Exact semantic equivalence with the existing relation after both
rows are transported back to their old chosen coordinates. -/
theorem formula_iff_old
    (tm : Turing.FinTM2) (palette : Palette tm)
    (width : ℕ)
    (first second : Fin (palette.dimension width) → Bool) :
    (formula tm palette width).eval
        (Fin.append first second) = true ↔
      (TM2TransitionRelationCircuit.transitionFormula tm width).eval
        (Fin.append (palette.toOld width first)
          (palette.toOld width second)) = true := by
  rw [formula_eval_true_iff,
    TM2TransitionRelationCircuit.transitionFormula_eval_true_iff]
  simp only [stepBit_eval,
    VerifierCanonicalInitialRelationSemantics.toOld_wire]

end Undec.Core.Holant.Problem.VerifierCanonicalTransitionSemantics
