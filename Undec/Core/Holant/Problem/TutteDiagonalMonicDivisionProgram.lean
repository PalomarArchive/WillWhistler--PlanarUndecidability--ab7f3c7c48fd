module

public import Undec.Core.Holant.Problem.TutteDiagonalMonicDivisionIter
public import Undec.Core.Holant.Complexity.Structured.CappedThreadFold
public import Undec.Core.Holant.Complexity.Structured.PhysicalMonomialBudget
public import Undec.Core.Holant.Complexity.Structured.UnaryBoundedSubtraction
public import Undec.Core.Holant.Complexity.Structured.FramedListSingleton
public import Undec.Core.Holant.Complexity.Structured.FramedListAppend
public import Undec.Core.Holant.Complexity.Structured.FramedList
public import Mathlib.Tactic

/-!
# Source-paid physical iteration of geometric-base division

The local client is the checked signed-coefficient subtraction program.
The coefficient-list frames supply a unary step count, and a source-paid
unary cap guards every intermediate state. This defines a standard-TM2
program on every input. The exactness theorem below exposes the remaining
arithmetic task as a concrete bound on all ordinary prefix states.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Complexity.TM2ThreadedListFold

local notation "N" => natBitEncoding
local notation "I" => intBitEncoding
local notation "IL" => listBitEncoding I
local notation "Packet" => prodBitEncoding N IL
local notation "StateEncoding" => prodBitEncoding Packet IL
local notation "U" => unaryNatBitEncoding
local notation "CappedEncoding" => prodBitEncoding U StateEncoding

/-- One costed state update retains the divisor degree, applies the
physical local division client, and prepends the emitted coefficient
to the reversed quotient accumulator. -/
noncomputable def diagonalMonicDivisionStateStepProgram :
    Program (((ℕ × List ℤ) × List ℤ) × Unit)
      ((ℕ × List ℤ) × List ℤ)
      (prodBitEncoding StateEncoding unitBitEncoding)
      StateEncoding := by
  let state : Program _ ((ℕ × List ℤ) × List ℤ) _ StateEncoding :=
    projectFirst StateEncoding unitBitEncoding
  let packet : Program _ (ℕ × List ℤ) _ Packet :=
    (projectFirst Packet IL).comp state
  let oldQuotient : Program _ (List ℤ) _ IL :=
    (projectSecond Packet IL).comp state
  let degree : Program _ ℕ _ N :=
    (projectFirst N IL).comp packet
  let oneStep : Program _ (ℤ × List ℤ) _
      (prodBitEncoding I IL) :=
    diagonalMonicStepProgram.comp packet
  let emitted : Program _ ℤ _ I :=
    (projectFirst I IL).comp oneStep
  let remainder : Program _ (List ℤ) _ IL :=
    (projectSecond I IL).comp oneStep
  let newPacket : Program _ (ℕ × List ℤ) _ Packet :=
    degree.fanout remainder
  let newQuotient : Program _ (List ℤ) _ IL :=
    (appendFramedList I).comp
      (((singletonFramedList I).comp emitted).fanout oldQuotient)
  exact newPacket.fanout newQuotient

@[simp] theorem diagonalMonicDivisionStateStepProgram_run
    (k : ℕ) (coefficients reversedQuotient : List ℤ) :
    diagonalMonicDivisionStateStepProgram.run
        (((k, coefficients), reversedQuotient), ()) =
      let next := diagonalMonicStepProgram.run (k, coefficients)
      ((k, next.2), next.1 :: reversedQuotient) := by
  simp [diagonalMonicDivisionStateStepProgram]

/-- The source coefficient frames pay for exactly
`max(0, coefficients.length-k)` unit step markers. -/
noncomputable def diagonalMonicDivisionMarkersProgram :
    Program (ℕ × List ℤ) (List Unit)
      Packet (listBitEncoding unitBitEncoding) := by
  let degree : Program _ ℕ Packet N := projectFirst N IL
  let coefficients : Program _ (List ℤ) Packet IL :=
    projectSecond N IL
  let length : Program _ ℕ Packet U :=
    (framedListLengthUnary I).comp coefficients
  exact unaryMarkers.comp
    (boundedUnarySubtract.comp (degree.fanout length))

@[simp] theorem diagonalMonicDivisionMarkersProgram_run
    (k : ℕ) (coefficients : List ℤ) :
    diagonalMonicDivisionMarkersProgram.run (k, coefficients) =
      List.replicate (coefficients.length - k) () := by
  simp [diagonalMonicDivisionMarkersProgram, unaryMarkers]

/-- A standard-TM2 program for repeated division. The cap is the
explicit cubic monomial in the complete input packet size; any prefix
exceeding it resets the state. The result on certified inputs is
established by a separate prefix-bound theorem. -/
noncomputable def diagonalMonicDivideProgram :
    Program (ℕ × List ℤ) (List ℤ × List ℤ)
      Packet (prodBitEncoding IL IL) := by
  let initial : Program _ ((ℕ × List ℤ) × List ℤ)
      Packet StateEncoding :=
    (Program.identity Packet).fanout (constant Packet IL [])
  let cap : Program _ ℕ Packet U :=
    physicalMonomialBudget Packet 100 3
  let prepared : Program _
      ((ℕ × ((ℕ × List ℤ) × List ℤ)) × List Unit)
      Packet (prodBitEncoding CappedEncoding
        (listBitEncoding unitBitEncoding)) :=
    (cap.fanout initial).fanout diagonalMonicDivisionMarkersProgram
  let folded : Program _ (ℕ × ((ℕ × List ℤ) × List ℤ))
      Packet CappedEncoding :=
    (cappedThreadFold StateEncoding unitBitEncoding
      diagonalMonicDivisionStateStepProgram ((0, []), [])).comp
        prepared
  let state : Program _ ((ℕ × List ℤ) × List ℤ)
      Packet StateEncoding :=
    (projectSecond U StateEncoding).comp folded
  let reversedQuotient : Program _ (List ℤ) Packet IL :=
    (projectSecond Packet IL).comp state
  let remainder : Program _ (List ℤ) Packet IL :=
    (projectSecond N IL).comp
      ((projectFirst Packet IL).comp state)
  exact ((reverseFramedList I).comp reversedQuotient).fanout
    remainder

/-- If all ordinary prefix states fit the concrete source-paid cap,
the machine returns the literal unguarded fold. This premise is an
explicit intermediate-bit obligation, not a polynomial-time oracle. -/
theorem diagonalMonicDivideProgram_run_of_prefixBound
    (k : ℕ) (coefficients : List ℤ)
    (hprefix : ∀ consumed remaining : List Unit,
      List.replicate (coefficients.length - k) () =
          consumed ++ remaining →
      (StateEncoding).size
        (stateAfter diagonalMonicDivisionStateStepProgram.run
          ((k, coefficients), []) consumed) ≤
        100 * ((Packet).size (k, coefficients) + 1) ^ 3) :
    diagonalMonicDivideProgram.run (k, coefficients) =
      let state :=
        stateAfter diagonalMonicDivisionStateStepProgram.run
          ((k, coefficients), [])
          (List.replicate (coefficients.length - k) ())
      (state.2.reverse, state.1.2) := by
  change
    let folded :=
      (cappedThreadFold StateEncoding unitBitEncoding
        diagonalMonicDivisionStateStepProgram ((0, []), [])).run
        (((physicalMonomialBudget Packet 100 3).run
            (k, coefficients), ((k, coefficients), [])),
          diagonalMonicDivisionMarkersProgram.run (k, coefficients))
    (folded.2.2.reverse, folded.2.1.2) = _
  rw [physicalMonomialBudget_run,
    diagonalMonicDivisionMarkersProgram_run]
  rw [cappedThreadFold_run_of_prefixBound
    StateEncoding unitBitEncoding
    diagonalMonicDivisionStateStepProgram ((0, []), [])
    ((k, coefficients), []) _ _ hprefix]
  rfl

/-- On the physically counted number of markers, the unguarded
threaded state is exactly the recursively specified repeated division.
The reversed quotient accumulator is initialized or supplied separately. -/
theorem diagonalMonicDivisionStateAfter_correct
    (k steps : ℕ) (coefficients reversedQuotient : List ℤ)
    (hlength : coefficients.length = k + steps) :
    stateAfter diagonalMonicDivisionStateStepProgram.run
        ((k, coefficients), reversedQuotient)
        (List.replicate steps ()) =
      let result := diagonalMonicDivideSteps k steps coefficients
      ((k, result.2), result.1.reverse ++ reversedQuotient) := by
  induction steps generalizing coefficients reversedQuotient with
  | zero =>
      simp [stateAfter, diagonalMonicDivideSteps]
  | succ steps ih =>
      cases coefficients with
      | nil => simp at hlength
      | cons lead tail =>
          have htail : tail.length = k + steps := by
            simp only [List.length_cons] at hlength
            omega
          let next := diagonalMonicStepProgram.run (k, lead :: tail)
          have hnextLength : next.2.length = k + steps := by
            simpa [next, htail] using
              diagonalMonicStep_tail_length k lead tail
          have hrec := ih next.2 (next.1 :: reversedQuotient)
            hnextLength
          simp only [List.replicate_succ, stateAfter,
            List.foldl_cons] at ⊢
          rw [diagonalMonicDivisionStateStepProgram_run]
          change
            (List.replicate steps ()).foldl
                (fun state entry =>
                  diagonalMonicDivisionStateStepProgram.run
                    (state, entry))
                ((k, next.2), next.1 :: reversedQuotient) = _
          rw [← stateAfter, hrec]
          simp only [diagonalMonicDivideSteps]
          change
            ((k, (diagonalMonicDivideSteps k steps next.2).2),
              (diagonalMonicDivideSteps k steps next.2).1.reverse ++
                (next.1 :: reversedQuotient)) =
              ((k, (diagonalMonicDivideSteps k steps next.2).2),
                (next.1 ::
                    (diagonalMonicDivideSteps k steps next.2).1).reverse ++
                  reversedQuotient)
          simp [List.reverse_cons, List.append_assoc]

/-- Under the concrete prefix-size premise the standard-TM2 program
returns the exact mathlib monic quotient and remainder, in descending
coefficient vectors. The next theorem to establish is that the fixed
source-paid cubic cap always satisfies this premise. -/
theorem diagonalMonicDivideProgram_correct_of_prefixBound
    (k : ℕ) (coefficients : List ℤ)
    (hprefix : ∀ consumed remaining : List Unit,
      List.replicate (coefficients.length - k) () =
          consumed ++ remaining →
      (StateEncoding).size
        (stateAfter diagonalMonicDivisionStateStepProgram.run
          ((k, coefficients), []) consumed) ≤
        100 * ((Packet).size (k, coefficients) + 1) ^ 3) :
    diagonalMonicDivideProgram.run (k, coefficients) =
      diagonalMonicDivide k coefficients := by
  rw [diagonalMonicDivideProgram_run_of_prefixBound k coefficients
    hprefix]
  by_cases hk : k ≤ coefficients.length
  · have hlength :
        coefficients.length = k + (coefficients.length - k) := by
      omega
    rw [diagonalMonicDivisionStateAfter_correct k
      (coefficients.length - k) coefficients [] hlength]
    simp [diagonalMonicDivide]
  · have hcount : coefficients.length - k = 0 := by omega
    simp [hcount, stateAfter, diagonalMonicDivide,
      diagonalMonicDivideSteps]

end Undec.Core.Holant.Problem
