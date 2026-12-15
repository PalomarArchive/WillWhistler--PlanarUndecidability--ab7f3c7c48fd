module

public import Undec.Core.Holant.Problem.CountingVerifierCanonicalSymbolicBranchPostfix
public import Undec.Core.Holant.Problem.CountingTM2SymbolicStatement

/-!
# Physical recursive printer for one fixed TM2 statement

Each statement constructor transforms the proof-carrying symbolic
printer by an actual structured TM2 program. The recursion follows
the fixed verifier's statement tree, including both branch arms.
The theorem identifies its formula field with the existing semantic
`TM2SymbolicStatement.simulate` exactly.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.VerifierCanonicalSymbolicPrinter

open scoped Classical
open Undec.Core.Holant.Statement
open Undec.Core.Holant.Problem.TM2FiniteAlphabet
open Undec.Core.Holant.Problem.TM2FiniteBitCoding
open Undec.Core.Holant.Problem.TM2CanonicalBitIndex
open Undec.Core.Holant.Problem.TM2SymbolicMachineStep
open Undec.Core.Holant.Problem.TM2SymbolicConfiguration
open Undec.Core.Holant.Problem.TM2SymbolicStatement

/-- Compile one fixed TM2 statement to physical streams for every
symbolic working-buffer bit. The finite written-symbol support proof
is the same resource used by the semantic interpreter. -/
noncomputable def Printer.simulate
    {problem : CountingProblem}
    {palette : Palette problem.verifierMachine.tm}
    (printer : Printer problem palette) :
    (stmt : Turing.TM2.Stmt
      problem.verifierMachine.tm.Γ
      problem.verifierMachine.tm.Λ
      problem.verifierMachine.tm.σ) →
    (stmtWrittenSymbols stmt ⊆
      machineReachableSymbols problem.verifierMachine.tm) →
      Printer problem palette
  | .push target write rest, hwrite =>
      (printer.push target
        (pushWritten problem.verifierMachine.tm
          target write rest hwrite)).simulate rest
          (by intro symbol hmem
              exact hwrite (Set.mem_union_right _ hmem))
  | .peek target read rest, hwrite =>
      (printer.peek target read).simulate rest hwrite
  | .pop target read rest, hwrite =>
      (printer.pop target read).simulate rest hwrite
  | .load update rest, hwrite =>
      (printer.load update).simulate rest hwrite
  | .branch condition first second, hwrite =>
      printer.branch
        (printer.simulate first
          (by intro symbol hmem
              exact hwrite (Set.mem_union_left _ hmem)))
        (printer.simulate second
          (by intro symbol hmem
              exact hwrite (Set.mem_union_right _ hmem)))
        condition
  | .goto jump, _ => printer.goto jump
  | .halt, _ => printer.halt

/-- The recursive physical compiler carries exactly the existing
symbolic statement formula, source by source. -/
theorem Printer.simulate_symbolic
    {problem : CountingProblem}
    {palette : Palette problem.verifierMachine.tm}
    (printer : Printer problem palette)
    (stmt : Turing.TM2.Stmt
      problem.verifierMachine.tm.Γ
      problem.verifierMachine.tm.Λ
      problem.verifierMachine.tm.σ)
    (hwrite : stmtWrittenSymbols stmt ⊆
      machineReachableSymbols problem.verifierMachine.tm)
    (source : List Bool) :
    (printer.simulate stmt hwrite).symbolic source =
      TM2SymbolicStatement.simulate
        problem.verifierMachine.tm
        (workingCapacity problem.verifierMachine.tm
          (problem.verifierStackPolynomial.eval source.length))
        (palette.dimension
          (problem.verifierStackPolynomial.eval source.length))
        (workingCapacity_positive _ _)
        stmt hwrite (printer.symbolic source) := by
  induction stmt generalizing printer with
  | push target write rest ih =>
      simp only [Printer.simulate,
        TM2SymbolicStatement.simulate]
      exact ih _ _
  | peek target read rest ih =>
      simp only [Printer.simulate,
        TM2SymbolicStatement.simulate]
      exact ih _ _
  | pop target read rest ih =>
      simp only [Printer.simulate,
        TM2SymbolicStatement.simulate]
      exact ih _ _
  | load update rest ih =>
      simp only [Printer.simulate,
        TM2SymbolicStatement.simulate]
      exact ih _ _
  | branch condition first second ihFirst ihSecond =>
      simp only [Printer.simulate,
        TM2SymbolicStatement.simulate]
      simp only [Printer.branch, Printer.select]
      apply congrArg₂
        (TM2SymbolicControl.select
          problem.verifierMachine.tm
          (workingCapacity problem.verifierMachine.tm
            (problem.verifierStackPolynomial.eval source.length))
          (palette.dimension
            (problem.verifierStackPolynomial.eval source.length))
          (TM2SymbolicControl.branchCondition
            problem.verifierMachine.tm
            (workingCapacity problem.verifierMachine.tm
              (problem.verifierStackPolynomial.eval source.length))
            (palette.dimension
              (problem.verifierStackPolynomial.eval source.length))
            (printer.symbolic source) condition))
      · exact ihFirst printer _
      · exact ihSecond printer _
  | goto jump => rfl
  | halt => rfl

end Undec.Core.Holant.Problem.VerifierCanonicalSymbolicPrinter
