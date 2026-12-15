module

public import Undec.Core.Holant.Problem.CountingTM2SymbolicControlSize

/-!
# Width-independent bound for an entire TM2 statement

The fixed statement tree is charged recursively. A push, read, or load
applies a finite lookup bound; a branch pays for its test and both
symbolic outputs. This counts the formulas constructed for both
branches even though semantic correctness needs only the executed one.
The resulting number depends on the machine statement, not the public
tableau width or input length.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.TM2SymbolicStatementSize

open scoped Classical
open Undec.Core.Holant.Problem.TM2FiniteAlphabet
open Undec.Core.Holant.Problem.TM2SymbolicConfiguration
open Undec.Core.Holant.Problem.TM2SymbolicControl
open Undec.Core.Holant.Problem.TM2SymbolicStatement
open Undec.Core.Holant.Problem.TM2SymbolicSizePrimitives
open Undec.Core.Holant.Problem.TM2SymbolicControlSize

/-- A width-independent maximum formula size after the complete
fixed statement is symbolically interpreted. -/
noncomputable def stmtBound (tm : Turing.FinTM2) :
    Turing.TM2.Stmt tm.Γ tm.Λ tm.σ → ℕ → ℕ
  | .push _ _ rest, limit =>
      stmtBound tm rest (stateBound tm limit)
  | .peek target _ rest, limit =>
      stmtBound tm rest (readBound tm target limit)
  | .pop target _ rest, limit =>
      stmtBound tm rest (readBound tm target limit)
  | .load _ rest, limit =>
      stmtBound tm rest (stateBound tm limit)
  | .branch _ first second, limit =>
      2 * stateBound tm limit +
        stmtBound tm first limit + stmtBound tm second limit + 7
  | .goto _, limit => stateBound tm limit
  | .halt, limit => limit + 1

/-- Every coordinate of the full symbolic statement has the recursive
size bound, for any finite machine and any working-buffer capacity. -/
theorem simulate_size_le
    (tm : Turing.FinTM2) (capacity inputs : ℕ)
    (hpositive : 0 < capacity) :
    ∀ (stmt : Turing.TM2.Stmt tm.Γ tm.Λ tm.σ)
      (hwrite : stmtWrittenSymbols stmt ⊆
        machineReachableSymbols tm)
      (symbolic : SymbolicCfg tm capacity inputs)
      (limit : ℕ),
      SizeLe tm capacity inputs limit symbolic →
      SizeLe tm capacity inputs (stmtBound tm stmt limit)
        (simulate tm capacity inputs hpositive stmt
          hwrite symbolic) := by
  intro stmt
  induction stmt with
  | push target write rest ih =>
      intro hwrite symbolic limit hsize
      let typedWrite : tm.σ →
          Undec.Core.Holant.Problem.TM2FiniteBitCoding.ReachableStackSymbol
            tm target :=
        pushWritten tm target write rest hwrite
      have hwriteRest : stmtWrittenSymbols rest ⊆
          machineReachableSymbols tm := by
        intro symbol hmem
        exact hwrite (Set.mem_union_right _ hmem)
      have hpush := size_push tm capacity inputs limit symbolic
        hsize target typedWrite
      have hrest := ih hwriteRest
        (Undec.Core.Holant.Problem.TM2SymbolicPush.push
          tm capacity inputs symbolic target typedWrite)
        (stateBound tm limit) hpush
      simpa [simulate, stmtBound, typedWrite] using hrest
  | peek target read rest ih =>
      intro hwrite symbolic limit hsize
      have hpeek := size_peek tm capacity inputs limit
        hpositive symbolic hsize target read
      have hrest := ih hwrite
        (TM2SymbolicPeek.peek tm capacity inputs hpositive
          symbolic target read)
        (readBound tm target limit) hpeek
      simpa [simulate, stmtBound] using hrest
  | pop target read rest ih =>
      intro hwrite symbolic limit hsize
      have hpop := size_pop tm capacity inputs limit
        hpositive symbolic hsize target read
      have hrest := ih hwrite
        (TM2SymbolicPop.pop tm capacity inputs hpositive
          symbolic target read)
        (readBound tm target limit) hpop
      simpa [simulate, stmtBound] using hrest
  | load update rest ih =>
      intro hwrite symbolic limit hsize
      have hload := size_load tm capacity inputs limit
        symbolic hsize update
      have hrest := ih hwrite
        (load tm capacity inputs symbolic update)
        (stateBound tm limit) hload
      simpa [simulate, stmtBound] using hrest
  | branch condition first second ihFirst ihSecond =>
      intro hwrite symbolic limit hsize
      have hwriteFirst : stmtWrittenSymbols first ⊆
          machineReachableSymbols tm := by
        intro symbol hmem
        exact hwrite (Set.mem_union_left _ hmem)
      have hwriteSecond : stmtWrittenSymbols second ⊆
          machineReachableSymbols tm := by
        intro symbol hmem
        exact hwrite (Set.mem_union_right _ hmem)
      have htest := size_branchCondition tm capacity inputs
        limit symbolic hsize condition
      have hfirst := ihFirst hwriteFirst symbolic limit hsize
      have hsecond := ihSecond hwriteSecond symbolic limit hsize
      have hselected := size_select tm capacity inputs
        (branchCondition tm capacity inputs symbolic condition)
        (simulate tm capacity inputs hpositive first
          hwriteFirst symbolic)
        (simulate tm capacity inputs hpositive second
          hwriteSecond symbolic)
        (stateBound tm limit)
        (stmtBound tm first limit)
        (stmtBound tm second limit)
        htest hfirst hsecond
      simpa [simulate, stmtBound] using hselected
  | goto jump =>
      intro hwrite symbolic limit hsize
      simpa [simulate, stmtBound] using
        size_goto tm capacity inputs limit symbolic hsize jump
  | halt =>
      intro hwrite symbolic limit hsize
      simpa [simulate, stmtBound] using
        size_halt tm capacity inputs limit symbolic hsize

end Undec.Core.Holant.Problem.TM2SymbolicStatementSize
