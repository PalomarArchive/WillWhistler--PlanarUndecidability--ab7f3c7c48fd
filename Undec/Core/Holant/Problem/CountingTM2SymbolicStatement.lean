module

public import Undec.Core.Holant.Problem.CountingTM2SymbolicPop
public import Undec.Core.Holant.Problem.CountingTM2StatementBuffer

/-!
# Symbolic execution of a fixed TM2 statement

The fixed statement tree is interpreted over Boolean expressions for
the finite one-hot configuration bits. Every primitive instruction has
already been verified against a bounded physical configuration. The
remaining correctness theorem follows the actually executed branch
and uses `SafeWithin` to pay for every intermediate push.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.TM2SymbolicStatement

open scoped Classical
open Undec.Core.Holant.Problem.TM2FiniteAlphabet
open Undec.Core.Holant.Problem.TM2FiniteBitCoding
open Undec.Core.Holant.Problem.TM2StatementBuffer
open Undec.Core.Holant.Problem.TM2SymbolicConfiguration
open Undec.Core.Holant.Problem.TM2SymbolicControl

/-- State-dependent written symbols in a statement's `push` node are
among the fixed machine's finite reachable alphabet. -/
def pushWritten
    (tm : Turing.FinTM2)
    (target : tm.K)
    (write : tm.σ → tm.Γ target)
    (rest : Turing.TM2.Stmt tm.Γ tm.Λ tm.σ)
    (hwrite : stmtWrittenSymbols
      (.push target write rest) ⊆ machineReachableSymbols tm)
    (state : tm.σ) : ReachableStackSymbol tm target :=
  ⟨write state,
    hwrite (Set.mem_union_left _ (Set.mem_range_self state))⟩

/-- Recursive symbolic execution of one complete fixed TM2 statement.
The construction is independent of the public input and does not use
the physical configuration, which enters only in the correctness
proof. -/
noncomputable def simulate
    (tm : Turing.FinTM2) (capacity inputs : ℕ)
    (hpositive : 0 < capacity) :
    (stmt : Turing.TM2.Stmt tm.Γ tm.Λ tm.σ) →
    (stmtWrittenSymbols stmt ⊆ machineReachableSymbols tm) →
    SymbolicCfg tm capacity inputs →
      SymbolicCfg tm capacity inputs
  | .push target write rest, hwrite, symbolic =>
      simulate tm capacity inputs hpositive rest
        (by intro symbol hmem
            exact hwrite (Set.mem_union_right _ hmem))
        (TM2SymbolicPush.push tm capacity inputs symbolic target
          (pushWritten tm target write rest hwrite))
  | .peek target read rest, hwrite, symbolic =>
      simulate tm capacity inputs hpositive rest hwrite
        (TM2SymbolicPeek.peek tm capacity inputs hpositive
          symbolic target read)
  | .pop target read rest, hwrite, symbolic =>
      simulate tm capacity inputs hpositive rest hwrite
        (TM2SymbolicPop.pop tm capacity inputs hpositive
          symbolic target read)
  | .load update rest, hwrite, symbolic =>
      simulate tm capacity inputs hpositive rest hwrite
        (load tm capacity inputs symbolic update)
  | .branch condition first second, hwrite, symbolic =>
      select tm capacity inputs
        (branchCondition tm capacity inputs symbolic condition)
        (simulate tm capacity inputs hpositive first
          (by intro symbol hmem
              exact hwrite (Set.mem_union_left _ hmem))
          symbolic)
        (simulate tm capacity inputs hpositive second
          (by intro symbol hmem
              exact hwrite (Set.mem_union_right _ hmem))
          symbolic)
  | .goto jump, _, symbolic =>
      relabel tm capacity inputs symbolic
        (gotoLabelSignal tm capacity inputs symbolic jump)
  | .halt, _, symbolic =>
      relabel tm capacity inputs symbolic
        (haltLabelSignal tm inputs)

end Undec.Core.Holant.Problem.TM2SymbolicStatement
