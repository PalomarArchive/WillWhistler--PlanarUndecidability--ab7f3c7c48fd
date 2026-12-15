module

public import Undec.Core.Holant.Problem.CountingTM2TotalStepCircuit

/-!
# Total-step circuits for actual public verifier rows

At every adjacent pair of canonical verifier rows, the compiled
full-machine circuit reads the public Boolean code of the first row
and returns each bit of the second. The row width is the polynomial
already proved from the actual TM2 time and input bound. The gate
budget per output bit is a fixed constant of the supplied verifier
machine, including its finite label and reachable-symbol tables.
-/

@[expose] public section

namespace Undec.Core.Holant.Statement

open scoped Classical
open Undec.Core.Holant.Problem.TM2FiniteBitCoding
open Undec.Core.Holant.Problem.TM2DeterministicTableau
open Undec.Core.Holant.Problem.TM2TotalStepCircuit
open Undec.Core.Holant.Problem.TM2MachineStepSize

/-- One fixed verifier-machine constant bounds every compiled
next-row output bit, regardless of source input length. -/
noncomputable def CountingProblem.verifierStepBitGateBound
    (problem : CountingProblem) : ℕ :=
  let tm := problem.verifierMachine.tm
  2 + (machineFormulaBound tm + 9) *
    (letI : Fintype tm.Λ := tm.ΛFin
     Fintype.card tm.Λ)

/-- This is a concrete circuit over the actual public row-bit input
length; its width is therefore `verifierBitPolynomial.eval n`. -/
noncomputable def CountingProblem.verifierStepBitCircuit
    (problem : CountingProblem) (input : List Bool)
    (bit : BitIndex problem.verifierMachine.tm
      (problem.verifierStackPolynomial.eval input.length)) :=
  totalStepBitCircuit problem.verifierMachine.tm
    (problem.verifierStackPolynomial.eval input.length) bit

theorem CountingProblem.verifierStepBitCircuit_gateCount_le
    (problem : CountingProblem) (input : List Bool)
    (bit : BitIndex problem.verifierMachine.tm
      (problem.verifierStackPolynomial.eval input.length)) :
    (problem.verifierStepBitCircuit input bit).1 ≤
      problem.verifierStepBitGateBound := by
  exact totalStepBitCircuit_gateCount_le
    problem.verifierMachine.tm
    (problem.verifierStackPolynomial.eval input.length) bit

/-- Official canonical verifier rows satisfy the exact physical
totalized-step equation at every adjacent index. -/
theorem CountingProblem.verifierBoundedRow_step
    (problem : CountingProblem) (input : List Bool)
    (witness : Fin (problem.witnessLength.eval input.length) → Bool)
    (index : Fin (problem.verifierTimePolynomial.eval input.length)) :
    (problem.verifierBoundedRow input witness
      ⟨index.val + 1, by omega⟩).val =
      totalStep problem.verifierMachine.tm.step
        (problem.verifierBoundedRow input witness
          ⟨index.val, by omega⟩).val := by
  have hrows := (rows_consistent
    problem.verifierMachine.tm.step
    (problem.verifierInitialConfiguration input witness)
    (problem.verifierTimePolynomial.eval input.length)).2 index
  simpa [CountingProblem.verifierBoundedRow,
    CountingProblem.verifierRows] using hrows

/-- The real circuit for each next-row bit evaluates correctly on the
public encoding of every canonical verifier transition. -/
theorem CountingProblem.verifierStepBitCircuit_correct
    (problem : CountingProblem) (input : List Bool)
    (witness : Fin (problem.witnessLength.eval input.length) → Bool)
    (index : Fin (problem.verifierTimePolynomial.eval input.length))
    (bit : BitIndex problem.verifierMachine.tm
      (problem.verifierStackPolynomial.eval input.length)) :
    (problem.verifierStepBitCircuit input bit).2.eval
      (problem.verifierRowBits input witness
        ⟨index.val, by omega⟩) =
      bits problem.verifierMachine.tm
        (problem.verifierStackPolynomial.eval input.length)
        (problem.verifierBoundedRow input witness
          ⟨index.val + 1, by omega⟩) bit := by
  exact totalStepBitCircuit_correct
    problem.verifierMachine.tm
    (problem.verifierStackPolynomial.eval input.length)
    (problem.verifierBoundedRow input witness
      ⟨index.val, by omega⟩)
    (problem.verifierBoundedRow input witness
      ⟨index.val + 1, by omega⟩)
    (problem.verifierBoundedRow_step input witness index)
    bit

end Undec.Core.Holant.Statement
