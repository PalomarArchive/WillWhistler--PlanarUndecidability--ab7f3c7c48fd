module

public import Undec.Core.Holant.Problem.CountingTM2SymbolicStatement

/-!
# Correctness of symbolic fixed-statement execution

On a bounded physical configuration whose executed statement is safe
in the temporary buffer, the symbolic Boolean formulas evaluate to
exactly the physical `stepAux` output. The proof follows only the
executed branch. Each push uses its explicit spare-cell condition and
the statement's finite written-symbol resource.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.TM2SymbolicStatement

open scoped Classical
open Undec.Core.Holant.Problem.TM2FiniteAlphabet
open Undec.Core.Holant.Problem.TM2FiniteBitCoding
open Undec.Core.Holant.Problem.TM2StatementBuffer
open Undec.Core.Holant.Problem.TM2SymbolicConfiguration
open Undec.Core.Holant.Problem.TM2SymbolicControl

/-- Every safe symbolic statement run realizes Mathlib's actual
physical `stepAux` output. The existential result carries derived
support and width proofs for its terminal configuration. -/
theorem simulate_realizes
    (tm : Turing.FinTM2) (capacity inputs : ℕ)
    (hpositive : 0 < capacity) :
    ∀ (stmt : Turing.TM2.Stmt tm.Γ tm.Λ tm.σ)
      (hwrite : stmtWrittenSymbols stmt ⊆
        machineReachableSymbols tm)
      (symbolic : SymbolicCfg tm capacity inputs)
      (cfg : BoundedCfg tm capacity)
      (input : Fin inputs → Bool),
      Realizes tm capacity inputs symbolic cfg input →
      @SafeWithin tm.K tm.Λ tm.σ tm.Γ tm.kDecidableEq
        stmt cfg.val.var cfg.val.stk capacity →
      ∃ result : BoundedCfg tm capacity,
        result.val =
          @Turing.TM2.stepAux tm.K tm.Γ tm.Λ tm.σ
            tm.kDecidableEq stmt cfg.val.var cfg.val.stk ∧
        Realizes tm capacity inputs
          (simulate tm capacity inputs hpositive stmt
            hwrite symbolic) result input := by
  intro stmt
  induction stmt with
  | push target write rest ih =>
      intro hwrite symbolic cfg input hreal hsafe
      let typedWrite : tm.σ → ReachableStackSymbol tm target :=
        pushWritten tm target write rest hwrite
      have hwriteRest : stmtWrittenSymbols rest ⊆
          machineReachableSymbols tm := by
        intro symbol hmem
        exact hwrite (Set.mem_union_right _ hmem)
      have hroom : (cfg.val.stk target).length < capacity :=
        hsafe.2.1
      let pushed := TM2PhysicalStackUpdate.pushCfg tm capacity
        cfg target (typedWrite cfg.val.var) hroom
      have hpushed : Realizes tm capacity inputs
          (TM2SymbolicPush.push tm capacity inputs symbolic
            target typedWrite) pushed input :=
        TM2SymbolicPush.push_realizes tm capacity inputs
          symbolic cfg input hreal target typedWrite hroom
      have hsafeRest :
          @SafeWithin tm.K tm.Λ tm.σ tm.Γ tm.kDecidableEq
            rest pushed.val.var pushed.val.stk capacity := by
        simpa [pushed, TM2PhysicalStackUpdate.pushCfg,
          typedWrite, pushWritten] using hsafe.2.2
      obtain ⟨result, hresult, hresultReal⟩ :=
        ih hwriteRest
          (TM2SymbolicPush.push tm capacity inputs symbolic
            target typedWrite) pushed input hpushed hsafeRest
      refine ⟨result, ?_, ?_⟩
      · simpa [Turing.TM2.stepAux, pushed,
          TM2PhysicalStackUpdate.pushCfg, typedWrite,
          pushWritten]
          using hresult
      · simpa [simulate, typedWrite] using hresultReal
  | peek target read rest ih =>
      intro hwrite symbolic cfg input hreal hsafe
      let peeked := TM2SymbolicPeek.peekCfg tm capacity
        cfg target read
      have hpeeked : Realizes tm capacity inputs
          (TM2SymbolicPeek.peek tm capacity inputs hpositive
            symbolic target read) peeked input :=
        TM2SymbolicPeek.peek_realizes tm capacity inputs
          hpositive symbolic cfg input hreal target read
      have hsafeRest :
          @SafeWithin tm.K tm.Λ tm.σ tm.Γ tm.kDecidableEq
            rest peeked.val.var peeked.val.stk capacity := by
        simpa [peeked, TM2SymbolicPeek.peekCfg,
          loadCfg] using hsafe.2
      obtain ⟨result, hresult, hresultReal⟩ :=
        ih hwrite
          (TM2SymbolicPeek.peek tm capacity inputs hpositive
            symbolic target read) peeked input hpeeked hsafeRest
      refine ⟨result, ?_, ?_⟩
      · simpa [Turing.TM2.stepAux, peeked,
          TM2SymbolicPeek.peekCfg, loadCfg] using hresult
      · simpa [simulate] using hresultReal
  | pop target read rest ih =>
      intro hwrite symbolic cfg input hreal hsafe
      let popped := TM2SymbolicPop.popReadCfg tm capacity
        cfg target read
      have hpopped : Realizes tm capacity inputs
          (TM2SymbolicPop.pop tm capacity inputs hpositive
            symbolic target read) popped input :=
        TM2SymbolicPop.pop_realizes tm capacity inputs
          hpositive symbolic cfg input hreal target read
      have hsafeRest :
          @SafeWithin tm.K tm.Λ tm.σ tm.Γ tm.kDecidableEq
            rest popped.val.var popped.val.stk capacity := by
        simpa [popped, TM2SymbolicPop.popReadCfg,
          loadCfg, TM2PhysicalStackUpdate.popCfg]
          using hsafe.2
      obtain ⟨result, hresult, hresultReal⟩ :=
        ih hwrite
          (TM2SymbolicPop.pop tm capacity inputs hpositive
            symbolic target read) popped input hpopped hsafeRest
      refine ⟨result, ?_, ?_⟩
      · simpa [Turing.TM2.stepAux, popped,
          TM2SymbolicPop.popReadCfg, loadCfg,
          TM2PhysicalStackUpdate.popCfg] using hresult
      · simpa [simulate] using hresultReal
  | load update rest ih =>
      intro hwrite symbolic cfg input hreal hsafe
      let loaded := loadCfg tm capacity cfg update
      have hloaded : Realizes tm capacity inputs
          (load tm capacity inputs symbolic update) loaded input :=
        load_realizes tm capacity inputs symbolic cfg input
          hreal update
      have hsafeRest :
          @SafeWithin tm.K tm.Λ tm.σ tm.Γ tm.kDecidableEq
            rest loaded.val.var loaded.val.stk capacity := by
        simpa [loaded, loadCfg] using hsafe.2
      obtain ⟨result, hresult, hresultReal⟩ :=
        ih hwrite (load tm capacity inputs symbolic update)
          loaded input hloaded hsafeRest
      refine ⟨result, ?_, ?_⟩
      · simpa [Turing.TM2.stepAux, loaded, loadCfg]
          using hresult
      · simpa [simulate] using hresultReal
  | branch condition first second ihFirst ihSecond =>
      intro hwrite symbolic cfg input hreal hsafe
      have hwriteFirst : stmtWrittenSymbols first ⊆
          machineReachableSymbols tm := by
        intro symbol hmem
        exact hwrite (Set.mem_union_left _ hmem)
      have hwriteSecond : stmtWrittenSymbols second ⊆
          machineReachableSymbols tm := by
        intro symbol hmem
        exact hwrite (Set.mem_union_right _ hmem)
      cases hcondition : condition cfg.val.var with
      | true =>
          have hsafeFirst :
              @SafeWithin tm.K tm.Λ tm.σ tm.Γ tm.kDecidableEq
                first cfg.val.var cfg.val.stk capacity := by
            simpa [hcondition] using hsafe.2
          obtain ⟨result, hresult, hresultReal⟩ :=
            ihFirst hwriteFirst symbolic cfg input hreal hsafeFirst
          have htest :
              (branchCondition tm capacity inputs symbolic
                condition).eval input = true := by
            rw [branchCondition_eval tm capacity inputs symbolic
              cfg input hreal condition]
            exact hcondition
          have hselected := select_realizes_true tm capacity
            inputs (branchCondition tm capacity inputs symbolic
              condition)
            (simulate tm capacity inputs hpositive first
              hwriteFirst symbolic)
            (simulate tm capacity inputs hpositive second
              hwriteSecond symbolic)
            result input htest hresultReal
          refine ⟨result, ?_, ?_⟩
          · simpa [Turing.TM2.stepAux, hcondition] using hresult
          · simpa [simulate] using hselected
      | false =>
          have hsafeSecond :
              @SafeWithin tm.K tm.Λ tm.σ tm.Γ tm.kDecidableEq
                second cfg.val.var cfg.val.stk capacity := by
            simpa [hcondition] using hsafe.2
          obtain ⟨result, hresult, hresultReal⟩ :=
            ihSecond hwriteSecond symbolic cfg input hreal
              hsafeSecond
          have htest :
              (branchCondition tm capacity inputs symbolic
                condition).eval input = false := by
            rw [branchCondition_eval tm capacity inputs symbolic
              cfg input hreal condition]
            exact hcondition
          have hselected := select_realizes_false tm capacity
            inputs (branchCondition tm capacity inputs symbolic
              condition)
            (simulate tm capacity inputs hpositive first
              hwriteFirst symbolic)
            (simulate tm capacity inputs hpositive second
              hwriteSecond symbolic)
            result input htest hresultReal
          refine ⟨result, ?_, ?_⟩
          · simpa [Turing.TM2.stepAux, hcondition] using hresult
          · simpa [simulate] using hselected
  | goto jump =>
      intro hwrite symbolic cfg input hreal hsafe
      let result := relabelCfg tm capacity cfg
        (some (jump cfg.val.var))
      refine ⟨result, ?_, ?_⟩
      · rfl
      · exact goto_realizes tm capacity inputs symbolic cfg
          input hreal jump
  | halt =>
      intro hwrite symbolic cfg input hreal hsafe
      let result := relabelCfg tm capacity cfg none
      refine ⟨result, ?_, ?_⟩
      · rfl
      · exact halt_realizes tm capacity inputs symbolic cfg
          input hreal

end Undec.Core.Holant.Problem.TM2SymbolicStatement
