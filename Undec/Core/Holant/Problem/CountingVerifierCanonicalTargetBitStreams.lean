module

public import Undec.Core.Holant.Problem.CountingTM2CanonicalTargetLiteral
public import Undec.Core.Holant.Problem.CountingVerifierCanonicalInitialBitStreams
public import Undec.Core.Holant.Problem.CountingVerifierCanonicalCellRows

/-!
# Physical target-literal streams in explicit canonical bit order

Fixed label/state literals precede the source-paid cell rows. The
cell client reads a binary slot and a fixed target truth table. A
support-and-width proof is retained only in the correctness theorem;
the physical program itself is independent of that proof.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.VerifierCanonicalTargetBitStreams

open scoped Classical
open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Problem.TM2FiniteBitCoding
open Undec.Core.Holant.Problem.TM2CanonicalBitIndex
open Undec.Core.Holant.Problem.TM2CanonicalTargetLiteral
open Undec.Core.Holant.Problem.VerifierCanonicalCellRows
open Undec.Core.Holant.Problem.VerifierCanonicalInitialBitStreams

local notation "N" => natBitEncoding
local notation "T" => prodBitEncoding N N
local notation "L" => listBitEncoding T
local notation "R" => listBitEncoding L
local notation "B" => bitstringEncoding

/-- Fixed postfix input literal from a Boolean target bit and its
numeric canonical wire. -/
def literalTokens (value : Bool) (wire : ℕ) :
    List (ℕ × ℕ) :=
  if value then [(2, wire)]
  else [(2, wire), (3, 0)]

theorem literalTokens_postfix
    {inputs : ℕ} (value : Bool) (wire : Fin inputs) :
    literalTokens value wire.val =
      (if value then
        BooleanExpression.input wire
       else BooleanExpression.neg
          (BooleanExpression.input wire)).postfixTokens := by
  cases value <;> rfl

/-- Fixed label and state target literals. -/
noncomputable def headProgram
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (target : problem.verifierMachine.tm.Cfg) :
    Program (List Bool) (List (List (ℕ × ℕ))) B R := by
  let labels : Program _ _ B R :=
    listFixedPrograms B L
      ((List.ofFn palette.label.symm).map
        (fun label => constant B L
          (literalTokens (decide (target.l = label))
            (palette.label label).val)))
  let states : Program _ _ B R :=
    listFixedPrograms B L
      ((List.ofFn palette.state.symm).map
        (fun state => constant B L
          (literalTokens (decide (target.var = state))
            (palette.labelCount +
              (palette.state state).val))))
  exact (appendFramedList L).comp
    (labels.fanout states)

@[simp] theorem headProgram_run
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (target : problem.verifierMachine.tm.Cfg)
    (source : List Bool) :
    (headProgram problem palette target).run source =
      (List.ofFn palette.label.symm).map
        (fun label =>
          literalTokens (decide (target.l = label))
            (palette.label label).val) ++
      (List.ofFn palette.state.symm).map
        (fun state =>
          literalTokens (decide (target.var = state))
            (palette.labelCount +
              (palette.state state).val)) := by
  simp [headProgram, Function.comp_def]

/-- Whole source-paid physical list of target literals. -/
noncomputable def program
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (target : problem.verifierMachine.tm.Cfg) :
    Program (List Bool) (List (List (ℕ × ℕ))) B R :=
  (appendFramedList L).comp
    ((headProgram problem palette target).fanout
      (sourceCells problem palette
        (TM2CanonicalTargetLiteral.cellProgram
          problem.verifierMachine.tm palette target)))

@[simp] theorem program_run
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (target : problem.verifierMachine.tm.Cfg)
    (source : List Bool) :
    (program problem palette target).run source =
      (headProgram problem palette target).run source ++
        (sourceCells problem palette
          (TM2CanonicalTargetLiteral.cellProgram
            problem.verifierMachine.tm palette target)).run
              source := rfl

/-- Under the precise support and source-width resource, the whole
physical list is exactly the typed canonical target-literal list. -/
theorem program_literals
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (target : problem.verifierMachine.tm.Cfg)
    (source : List Bool)
    (hbounded :
      Undec.Core.Holant.Problem.TM2FiniteAlphabet.CfgSupported
        problem.verifierMachine.tm
        (Undec.Core.Holant.Problem.TM2FiniteAlphabet.machineReachableSymbols
          problem.verifierMachine.tm) target ∧
      ∀ k : problem.verifierMachine.tm.K,
        (target.stk k).length ≤
          problem.verifierStackPolynomial.eval source.length) :
    (program problem palette target).run source =
      (bitList problem.verifierMachine.tm palette
        (problem.verifierStackPolynomial.eval source.length)).map
        (fun bit =>
          (literal problem.verifierMachine.tm palette
            (problem.verifierStackPolynomial.eval source.length)
            ⟨target, hbounded⟩ bit).postfixTokens) := by
  let width := problem.verifierStackPolynomial.eval source.length
  rw [program_run, headProgram_run, sourceCells_run]
  change _ =
    (bitList problem.verifierMachine.tm palette width).map
      (fun bit =>
        (literal problem.verifierMachine.tm palette width
          ⟨target, hbounded⟩ bit).postfixTokens)
  rw [← List.map_coe_finRange_eq_range,
    List.map_map, ← List.ofFn_eq_map]
  unfold bitList
  unfold Undec.Core.Holant.Problem.TM2FiniteBitCoding.BitIndex at *
  rw [List.map_append, List.map_append,
    List.map_flatten]
  simp only [List.map_map, List.map_ofFn,
    Function.comp_def]
  have hlabel (label : Option problem.verifierMachine.tm.Λ) :
      literalTokens (decide (target.l = label))
        (palette.label label).val =
      (literal problem.verifierMachine.tm palette width
        ⟨target, hbounded⟩ (.inl label)).postfixTokens := by
    simpa [literal, bits,
      Palette.wire_label_val] using
      (literalTokens_postfix
        (inputs := palette.dimension width)
        (decide (target.l = label))
        (palette.wire width (.inl label)))
  have hstate (state : problem.verifierMachine.tm.σ) :
      literalTokens (decide (target.var = state))
        (palette.labelCount +
          (palette.state state).val) =
      (literal problem.verifierMachine.tm palette width
        ⟨target, hbounded⟩
          (.inr (.inl state))).postfixTokens := by
    simpa [literal, bits,
      Palette.wire_state_val] using
      (literalTokens_postfix
        (inputs := palette.dimension width)
        (decide (target.var = state))
        (palette.wire width (.inr (.inl state))))
  simp_rw [hlabel, hstate]
  congr 1
  congr 1
  congr 1
  funext slot
  apply List.map_congr_left
  intro cell _
  exact TM2CanonicalTargetLiteral.cellProgram_literal
    problem.verifierMachine.tm palette width target
      hbounded cell slot

end Undec.Core.Holant.Problem.VerifierCanonicalTargetBitStreams
