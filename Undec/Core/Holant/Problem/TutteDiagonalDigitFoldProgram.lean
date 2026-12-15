module

public import Undec.Core.Holant.Problem.TutteDiagonalDigitIteration
public import Undec.Core.Holant.Complexity.Structured.CappedThreadFold
public import Undec.Core.Holant.Complexity.Structured.PhysicalMonomialBudget
public import Undec.Core.Holant.Complexity.Structured.FramedListSingleton
public import Undec.Core.Holant.Complexity.Structured.FramedListAppend
public import Undec.Core.Holant.Complexity.Structured.FramedList
public import Undec.Core.Holant.Complexity.Structured.UnaryRange
public import Mathlib.Tactic

/-!
# Physical outer fold for successive geometric-base divisions

The count is supplied in unary and physically pays for each complete
division call. The client reuses the already checked source-paid
`diagonalMonicDivideProgram`. A source-paid cap guards the entire nested
remainder transcript. Its exactness is stated under the explicit prefix
bound; a separate coefficient-growth theorem must discharge that bound.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Complexity.TM2ThreadedListFold

local notation "N" => natBitEncoding
local notation "I" => intBitEncoding
local notation "IL" => listBitEncoding I
local notation "Digits" => listBitEncoding IL
local notation "Packet" => prodBitEncoding N IL
local notation "StateEncoding" => prodBitEncoding Packet Digits
local notation "U" => unaryNatBitEncoding
local notation "Input" => prodBitEncoding Packet U
local notation "CappedEncoding" => prodBitEncoding U StateEncoding

/-- One outer step divides the current descending coefficient vector
and prepends its remainder to the reversed digit transcript. -/
noncomputable def diagonalMonicDigitFoldStepProgram :
    Program (((ℕ × List ℤ) × List (List ℤ)) × Unit)
      ((ℕ × List ℤ) × List (List ℤ))
      (prodBitEncoding StateEncoding unitBitEncoding)
      StateEncoding := by
  let state : Program _ ((ℕ × List ℤ) × List (List ℤ))
      _ StateEncoding := projectFirst StateEncoding unitBitEncoding
  let packet : Program _ (ℕ × List ℤ) _ Packet :=
    (projectFirst Packet Digits).comp state
  let oldDigits : Program _ (List (List ℤ)) _ Digits :=
    (projectSecond Packet Digits).comp state
  let degree : Program _ ℕ _ N :=
    (projectFirst N IL).comp packet
  let division : Program _ (List ℤ × List ℤ) _
      (prodBitEncoding IL IL) :=
    diagonalMonicDivideProgram.comp packet
  let quotient : Program _ (List ℤ) _ IL :=
    (projectFirst IL IL).comp division
  let remainder : Program _ (List ℤ) _ IL :=
    (projectSecond IL IL).comp division
  let newPacket : Program _ (ℕ × List ℤ) _ Packet :=
    degree.fanout quotient
  let newDigits : Program _ (List (List ℤ)) _ Digits :=
    (appendFramedList IL).comp
      (((singletonFramedList IL).comp remainder).fanout oldDigits)
  exact newPacket.fanout newDigits

@[simp] theorem diagonalMonicDigitFoldStepProgram_run
    (k : ℕ) (coefficients : List ℤ)
    (reversedDigits : List (List ℤ)) :
    diagonalMonicDigitFoldStepProgram.run
      (((k, coefficients), reversedDigits), ()) =
        let division := diagonalMonicDivideProgram.run (k, coefficients)
        ((k, division.1), division.2 :: reversedDigits) := by
  simp [diagonalMonicDigitFoldStepProgram]

/-- A standard-TM2 outer fold. Its unary count is an actual input
field, and the guard cap is printed from the complete input packet. -/
noncomputable def diagonalMonicDigitFoldProgram :
    Program ((ℕ × List ℤ) × ℕ)
      (List (List ℤ) × List ℤ)
      Input (prodBitEncoding Digits IL) := by
  let packet : Program _ (ℕ × List ℤ) Input Packet :=
    projectFirst Packet U
  let count : Program _ ℕ Input U :=
    projectSecond Packet U
  let initial : Program _ ((ℕ × List ℤ) × List (List ℤ))
      Input StateEncoding :=
    packet.fanout (constant Input Digits [])
  let markers : Program _ (List Unit) Input
      (listBitEncoding unitBitEncoding) :=
    unaryMarkers.comp count
  let cap : Program _ ℕ Input U :=
    physicalMonomialBudget Input 1000 6
  let prepared : Program _
      ((ℕ × ((ℕ × List ℤ) × List (List ℤ))) × List Unit)
      Input (prodBitEncoding CappedEncoding
        (listBitEncoding unitBitEncoding)) :=
    (cap.fanout initial).fanout markers
  let folded : Program _
      (ℕ × ((ℕ × List ℤ) × List (List ℤ)))
      Input CappedEncoding :=
    (cappedThreadFold StateEncoding unitBitEncoding
      diagonalMonicDigitFoldStepProgram ((0, []), [])).comp
        prepared
  let state : Program _ ((ℕ × List ℤ) × List (List ℤ))
      Input StateEncoding :=
    (projectSecond U StateEncoding).comp folded
  let reversedDigits : Program _ (List (List ℤ)) Input Digits :=
    (projectSecond Packet Digits).comp state
  let quotient : Program _ (List ℤ) Input IL :=
    (projectSecond N IL).comp
      ((projectFirst Packet Digits).comp state)
  exact ((reverseFramedList IL).comp reversedDigits).fanout quotient

/-- If every ordinary outer state fits the printed cap, the
standard-TM2 result is its exact unguarded state after the unary
number of complete division calls. -/
theorem diagonalMonicDigitFoldProgram_run_of_prefixBound
    (k : ℕ) (coefficients : List ℤ) (count : ℕ)
    (hprefix : ∀ consumed remaining : List Unit,
      List.replicate count () = consumed ++ remaining →
      (StateEncoding).size
        (stateAfter diagonalMonicDigitFoldStepProgram.run
          ((k, coefficients), []) consumed) ≤
        1000 * ((Input).size ((k, coefficients), count) + 1) ^ 6) :
    diagonalMonicDigitFoldProgram.run
        ((k, coefficients), count) =
      let state := stateAfter diagonalMonicDigitFoldStepProgram.run
        ((k, coefficients), []) (List.replicate count ())
      (state.2.reverse, state.1.2) := by
  change
    let folded :=
      (cappedThreadFold StateEncoding unitBitEncoding
        diagonalMonicDigitFoldStepProgram ((0, []), [])).run
        (((physicalMonomialBudget Input 1000 6).run
            ((k, coefficients), count),
            ((k, coefficients), [])),
          unaryMarkers.run count)
    (folded.2.2.reverse, folded.2.1.2) = _
  rw [physicalMonomialBudget_run]
  change
    let folded :=
      (cappedThreadFold StateEncoding unitBitEncoding
        diagonalMonicDigitFoldStepProgram ((0, []), [])).run
        ((1000 * ((Input).size ((k, coefficients), count) + 1) ^ 6,
          ((k, coefficients), [])), List.replicate count ())
    (folded.2.2.reverse, folded.2.1.2) = _
  rw [cappedThreadFold_run_of_prefixBound
    StateEncoding unitBitEncoding
    diagonalMonicDigitFoldStepProgram ((0, []), [])
    ((k, coefficients), []) _ _ hprefix]
  rfl

/-- The unguarded outer fold is exactly the successive-division
specification, with quotient history accumulated in reverse order. -/
theorem diagonalMonicDigitFoldStateAfter_correct
    (k count : ℕ) (coefficients : List ℤ)
    (reversedDigits : List (List ℤ)) :
    stateAfter diagonalMonicDigitFoldStepProgram.run
        ((k, coefficients), reversedDigits)
        (List.replicate count ()) =
      let result := diagonalMonicDigitSteps k count coefficients
      ((k, result.2), result.1.reverse ++ reversedDigits) := by
  induction count generalizing coefficients reversedDigits with
  | zero =>
      simp [stateAfter, diagonalMonicDigitSteps]
  | succ count ih =>
      let division := diagonalMonicDivideProgram.run (k, coefficients)
      have hrec := ih division.1 (division.2 :: reversedDigits)
      simp only [List.replicate_succ, stateAfter,
        List.foldl_cons] at ⊢
      rw [diagonalMonicDigitFoldStepProgram_run]
      change
        (List.replicate count ()).foldl
            (fun state entry =>
              diagonalMonicDigitFoldStepProgram.run (state, entry))
            ((k, division.1), division.2 :: reversedDigits) = _
      rw [← stateAfter, hrec]
      simp only [diagonalMonicDigitSteps]
      change
        ((k, (diagonalMonicDigitSteps k count division.1).2),
          (diagonalMonicDigitSteps k count division.1).1.reverse ++
            (division.2 :: reversedDigits)) =
        ((k, (diagonalMonicDigitSteps k count division.1).2),
          (division.2 ::
            (diagonalMonicDigitSteps k count division.1).1).reverse ++
              reversedDigits)
      simp [List.reverse_cons, List.append_assoc]

/-- The outer machine computes all specified rank digits once its
explicit source-paid prefix bound is established. -/
theorem diagonalMonicDigitFoldProgram_correct_of_prefixBound
    (k : ℕ) (coefficients : List ℤ) (count : ℕ)
    (hprefix : ∀ consumed remaining : List Unit,
      List.replicate count () = consumed ++ remaining →
      (StateEncoding).size
        (stateAfter diagonalMonicDigitFoldStepProgram.run
          ((k, coefficients), []) consumed) ≤
        1000 * ((Input).size ((k, coefficients), count) + 1) ^ 6) :
    diagonalMonicDigitFoldProgram.run
        ((k, coefficients), count) =
      diagonalMonicDigitSteps k count coefficients := by
  rw [diagonalMonicDigitFoldProgram_run_of_prefixBound
    k coefficients count hprefix]
  rw [diagonalMonicDigitFoldStateAfter_correct]
  simp

end Undec.Core.Holant.Problem
