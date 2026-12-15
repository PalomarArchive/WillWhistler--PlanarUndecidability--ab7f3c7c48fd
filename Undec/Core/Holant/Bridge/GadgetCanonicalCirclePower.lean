module

public import Undec.Core.Holant.Bridge.GadgetCanonicalCircleMachine

/-!
# Costed free-circle factor on canonical gadget inputs

Each physically selected circle marker contributes the fixed field value
of the domain size. The finite-vocabulary product fold computes their
exact product. This has polynomial output length because the marker list
is bounded by the original canonical host word.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Encoding

/-- The domain size as one certified fixed field weight. -/
def domainCircleWeight {d : ℕ} (P : Presentation d) :
    FiniteWeight P ({(d : P.K)} : Finset P.K) :=
  ⟨(d : P.K), by simp⟩

/-- Multiply one fixed domain-size factor for every physical marker. -/
noncomputable def domainCirclePowerProgram
    {d : ℕ} (P : Presentation d) :
    Program (List Unit) P.K
      (listBitEncoding unitBitEncoding)
      (valueBitEncoding P) :=
  (certifiedFiniteListProductProgram P
    ({(d : P.K)} : Finset P.K)).comp
      (mapFramedList
        (constant unitBitEncoding
          (finiteWeightEncoding P
            ({(d : P.K)} : Finset P.K))
          (domainCircleWeight P)))

@[simp]
theorem domainCirclePowerProgram_run
    {d : ℕ} (P : Presentation d)
    (markers : List Unit) :
    (domainCirclePowerProgram P).run markers =
      (d : P.K) ^ markers.length := by
  change ((markers.map (fun _ => domainCircleWeight P)).map
    Subtype.val).prod = _
  simp [domainCircleWeight]

/-- Compute the final circle factor from a canonical positive challenge
query using only input-paid marker frames. -/
noncomputable def positiveCanonicalCirclePowerProgram
    {d : ℕ} (P : Presentation d)
    (newLeft newRight : List (Statement.Signature P.K d))
    (family : FixedPaletteSubstitution P newLeft newRight)
    (bound : ℕ) :
    Program (PositiveCanonicalInput P newLeft newRight) P.K
      (positiveCanonicalInputBitEncoding P newLeft newRight)
      (valueBitEncoding P) :=
  (domainCirclePowerProgram P).comp
    (positiveCanonicalCircleMarkersProgram
      P newLeft newRight family bound)

/-- The output is precisely the factor for every final free circle. -/
theorem positiveCanonicalCirclePowerProgram_run
    {d : ℕ} (P : Presentation d)
    (newLeft newRight : List (Statement.Signature P.K d))
    (family : FixedPaletteSubstitution P newLeft newRight)
    (bound : ℕ)
    (hbound : family.StructuralBound P newLeft newRight bound)
    (input : PositiveCanonicalInput P newLeft newRight) :
    (positiveCanonicalCirclePowerProgram
      P newLeft newRight family bound).run input =
      (d : P.K) ^
        (positiveFactorFoldFinal P newLeft newRight family
          (positiveCanonicalHost P newLeft newRight input)).code.shape.circles := by
  rw [positiveCanonicalCirclePowerProgram, Program.comp_run,
    domainCirclePowerProgram_run,
    positiveCanonicalCircleMarkersProgram_length
      P newLeft newRight family bound hbound input]

end Undec.Core.Holant.Bridge
