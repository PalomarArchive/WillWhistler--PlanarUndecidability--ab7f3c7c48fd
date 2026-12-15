module

public import Undec.Core.Holant.Problem.CountingVerifierCanonicalStatementPrinter

/-!
# Reindexing fixed symbolic TM2 formulas

The canonical public-row code only renames Boolean input wires. The
finite symbolic TM2 interpreter is built from constants, input
occurrences, conjunction, negation, finite lookup, and conditional
selection. These syntax lemmas show those constructors commute with
input-wire renaming exactly, rather than only on valid rows.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.BooleanExpression

open scoped Classical

theorem reindex_disj
    {inputs outputs : ℕ}
    (wire : Fin inputs → Fin outputs)
    (first second : BooleanExpression inputs) :
    (disj first second).reindex wire =
      disj (first.reindex wire) (second.reindex wire) := by
  rfl

theorem reindex_cond
    {inputs outputs : ℕ}
    (wire : Fin inputs → Fin outputs)
    (test yes no : BooleanExpression inputs) :
    (cond test yes no).reindex wire =
      cond (test.reindex wire)
        (yes.reindex wire) (no.reindex wire) := by
  rfl

theorem reindex_bigOr
    {inputs outputs : ℕ}
    (wire : Fin inputs → Fin outputs)
    (terms : List (BooleanExpression inputs)) :
    (bigOr terms).reindex wire =
      bigOr (terms.map (·.reindex wire)) := by
  induction terms with
  | nil => rfl
  | cons first rest ih =>
      simp [bigOr, reindex_disj, ih]

theorem reindex_symbolicLookup
    {inputs outputs : ℕ} {A B : Type*}
    [Fintype A] [DecidableEq B]
    (wire : Fin inputs → Fin outputs)
    (function : A → B) (target : B)
    (signal : A → BooleanExpression inputs) :
    (symbolicLookup function target signal).reindex wire =
      symbolicLookup function target
        (fun value => (signal value).reindex wire) := by
  simp only [symbolicLookup, reindex_bigOr,
    List.map_map]
  congr 1
  apply List.map_congr_left
  intro value _
  by_cases h : function value = target <;>
    simp [symbolicLookupTerm, h,
      BooleanExpression.reindex]

theorem reindex_symbolicLookupPair
    {inputs outputs : ℕ} {A B C : Type*}
    [Fintype A] [Fintype B] [DecidableEq C]
    (wire : Fin inputs → Fin outputs)
    (function : A × B → C) (target : C)
    (first : A → BooleanExpression inputs)
    (second : B → BooleanExpression inputs) :
    (symbolicLookupPair function target first second).reindex wire =
      symbolicLookupPair function target
        (fun value => (first value).reindex wire)
        (fun value => (second value).reindex wire) := by
  simp only [symbolicLookupPair, reindex_bigOr,
    List.map_map]
  congr 1
  apply List.map_congr_left
  intro pair _
  by_cases h : function pair = target <;>
    simp [symbolicLookupPairTerm, h,
      BooleanExpression.reindex]

end Undec.Core.Holant.Problem.BooleanExpression

namespace Undec.Core.Holant.Problem.TM2SymbolicReindex

open scoped Classical
open Undec.Core.Holant.Problem.TM2FiniteBitCoding
open Undec.Core.Holant.Problem.TM2SymbolicConfiguration
open Undec.Core.Holant.Problem.BooleanExpression

/-- Rename the public input wire in every bit of a symbolic working
configuration. -/
def mapSymbolic
    (tm : Turing.FinTM2) (capacity : ℕ)
    {inputs outputs : ℕ}
    (wire : Fin inputs → Fin outputs)
    (symbolic : SymbolicCfg tm capacity inputs) :
    SymbolicCfg tm capacity outputs :=
  fun bit => (symbolic bit).reindex wire

theorem stateSignal_map
    (tm : Turing.FinTM2) (capacity : ℕ)
    {inputs outputs : ℕ}
    (wire : Fin inputs → Fin outputs)
    (symbolic : SymbolicCfg tm capacity inputs)
    (state : tm.σ) :
    stateSignal (mapSymbolic tm capacity wire symbolic) state =
      (stateSignal symbolic state).reindex wire := rfl

theorem load_map
    (tm : Turing.FinTM2) (capacity : ℕ)
    {inputs outputs : ℕ}
    (wire : Fin inputs → Fin outputs)
    (symbolic : SymbolicCfg tm capacity inputs)
    (update : tm.σ → tm.σ) :
    mapSymbolic tm capacity wire
        (TM2SymbolicConfiguration.load tm capacity inputs
          symbolic update) =
      TM2SymbolicConfiguration.load tm capacity outputs
        (mapSymbolic tm capacity wire symbolic) update := by
  funext bit
  cases bit with
  | inl label => rfl
  | inr other =>
      cases other with
      | inl state =>
          simp [mapSymbolic, TM2SymbolicConfiguration.load,
            TM2SymbolicConfiguration.stateSignal,
            reindex_symbolicLookup]; rfl
      | inr cell => rfl

theorem push_map
    (tm : Turing.FinTM2) (capacity : ℕ)
    {inputs outputs : ℕ}
    (wire : Fin inputs → Fin outputs)
    (symbolic : SymbolicCfg tm capacity inputs)
    (target : tm.K)
    (write : tm.σ → ReachableStackSymbol tm target) :
    mapSymbolic tm capacity wire
        (TM2SymbolicPush.push tm capacity inputs
          symbolic target write) =
      TM2SymbolicPush.push tm capacity outputs
        (mapSymbolic tm capacity wire symbolic)
        target write := by
  funext bit
  cases bit with
  | inl label => rfl
  | inr other =>
      cases other with
      | inl state => rfl
      | inr triple =>
          rcases triple with ⟨k, index, candidate⟩
          by_cases hk : k = target
          · subst k
            by_cases hzero : index.val = 0
            · simp [mapSymbolic, TM2SymbolicPush.push,
                hzero, reindex_symbolicLookup,
                TM2SymbolicConfiguration.stateSignal]; rfl
            · simp [mapSymbolic, TM2SymbolicPush.push,
                hzero]
          · simp [mapSymbolic, TM2SymbolicPush.push, hk]

theorem peek_map
    (tm : Turing.FinTM2) (capacity : ℕ)
    (hpositive : 0 < capacity)
    {inputs outputs : ℕ}
    (wire : Fin inputs → Fin outputs)
    (symbolic : SymbolicCfg tm capacity inputs)
    (target : tm.K)
    (read : tm.σ → Option (tm.Γ target) → tm.σ) :
    mapSymbolic tm capacity wire
        (TM2SymbolicPeek.peek tm capacity inputs
          hpositive symbolic target read) =
      TM2SymbolicPeek.peek tm capacity outputs
        hpositive (mapSymbolic tm capacity wire symbolic)
        target read := by
  funext bit
  cases bit with
  | inl label => rfl
  | inr other =>
      cases other with
      | inl state =>
          simp [mapSymbolic, TM2SymbolicPeek.peek,
            reindex_symbolicLookupPair,
            TM2SymbolicConfiguration.stateSignal,
            TM2SymbolicPeek.topSignal]; rfl
      | inr cell => rfl

theorem pop_map
    (tm : Turing.FinTM2) (capacity : ℕ)
    (hpositive : 0 < capacity)
    {inputs outputs : ℕ}
    (wire : Fin inputs → Fin outputs)
    (symbolic : SymbolicCfg tm capacity inputs)
    (target : tm.K)
    (read : tm.σ → Option (tm.Γ target) → tm.σ) :
    mapSymbolic tm capacity wire
        (TM2SymbolicPop.pop tm capacity inputs
          hpositive symbolic target read) =
      TM2SymbolicPop.pop tm capacity outputs
        hpositive (mapSymbolic tm capacity wire symbolic)
        target read := by
  funext bit
  cases bit with
  | inl label => rfl
  | inr other =>
      cases other with
      | inl state =>
          simp [mapSymbolic, TM2SymbolicPop.pop,
            reindex_symbolicLookupPair,
            TM2SymbolicConfiguration.stateSignal,
            TM2SymbolicPeek.topSignal]; rfl
      | inr triple =>
          rcases triple with ⟨k, index, candidate⟩
          by_cases hk : k = target
          · subst k
            by_cases hnext : index.val + 1 < capacity <;>
              simp [mapSymbolic, TM2SymbolicPop.pop, hnext]
            by_cases hblank : none = candidate <;>
              simp [hblank, BooleanExpression.reindex]
          · simp [mapSymbolic, TM2SymbolicPop.pop, hk]

theorem relabel_map
    (tm : Turing.FinTM2) (capacity : ℕ)
    {inputs outputs : ℕ}
    (wire : Fin inputs → Fin outputs)
    (symbolic : SymbolicCfg tm capacity inputs)
    (newLabel : Option tm.Λ → BooleanExpression inputs) :
    mapSymbolic tm capacity wire
        (TM2SymbolicControl.relabel tm capacity inputs
          symbolic newLabel) =
      TM2SymbolicControl.relabel tm capacity outputs
        (mapSymbolic tm capacity wire symbolic)
        (fun label => (newLabel label).reindex wire) := by
  funext bit
  cases bit with
  | inl label => rfl
  | inr other => rfl

theorem gotoLabelSignal_map
    (tm : Turing.FinTM2) (capacity : ℕ)
    {inputs outputs : ℕ}
    (wire : Fin inputs → Fin outputs)
    (symbolic : SymbolicCfg tm capacity inputs)
    (jump : tm.σ → tm.Λ) (label : Option tm.Λ) :
    (TM2SymbolicControl.gotoLabelSignal tm capacity inputs
      symbolic jump label).reindex wire =
      TM2SymbolicControl.gotoLabelSignal tm capacity outputs
        (mapSymbolic tm capacity wire symbolic)
        jump label := by
  simp [TM2SymbolicControl.gotoLabelSignal,
    reindex_symbolicLookup,
    TM2SymbolicConfiguration.stateSignal]
  rfl

theorem haltLabelSignal_map
    (tm : Turing.FinTM2)
    {inputs outputs : ℕ}
    (wire : Fin inputs → Fin outputs)
    (label : Option tm.Λ) :
    (TM2SymbolicControl.haltLabelSignal tm inputs label).reindex
        wire =
      TM2SymbolicControl.haltLabelSignal tm outputs label := by
  by_cases h : none = label <;>
    simp [TM2SymbolicControl.haltLabelSignal,
      h, BooleanExpression.reindex]

theorem branchCondition_map
    (tm : Turing.FinTM2) (capacity : ℕ)
    {inputs outputs : ℕ}
    (wire : Fin inputs → Fin outputs)
    (symbolic : SymbolicCfg tm capacity inputs)
    (condition : tm.σ → Bool) :
    (TM2SymbolicControl.branchCondition tm capacity inputs
      symbolic condition).reindex wire =
      TM2SymbolicControl.branchCondition tm capacity outputs
        (mapSymbolic tm capacity wire symbolic)
        condition := by
  simp [TM2SymbolicControl.branchCondition,
    reindex_symbolicLookup,
    TM2SymbolicConfiguration.stateSignal]
  rfl

theorem select_map
    (tm : Turing.FinTM2) (capacity : ℕ)
    {inputs outputs : ℕ}
    (wire : Fin inputs → Fin outputs)
    (test : BooleanExpression inputs)
    (first second : SymbolicCfg tm capacity inputs) :
    mapSymbolic tm capacity wire
        (TM2SymbolicControl.select tm capacity inputs
          test first second) =
      TM2SymbolicControl.select tm capacity outputs
        (test.reindex wire)
        (mapSymbolic tm capacity wire first)
        (mapSymbolic tm capacity wire second) := by
  funext bit
  exact reindex_cond wire (test) (first bit) (second bit)

/-- The complete fixed TM2 statement interpreter commutes with
renaming of every public input wire. This is an exact formula syntax
statement, valid on arbitrary raw Boolean assignments. -/
theorem simulate_map
    (tm : Turing.FinTM2) (capacity : ℕ)
    (hpositive : 0 < capacity)
    {inputs outputs : ℕ}
    (wire : Fin inputs → Fin outputs)
    (stmt : Turing.TM2.Stmt tm.Γ tm.Λ tm.σ)
    (hwrite : TM2FiniteAlphabet.stmtWrittenSymbols stmt ⊆
      TM2FiniteAlphabet.machineReachableSymbols tm)
    (symbolic : SymbolicCfg tm capacity inputs) :
    mapSymbolic tm capacity wire
        (TM2SymbolicStatement.simulate tm capacity inputs
          hpositive stmt hwrite symbolic) =
      TM2SymbolicStatement.simulate tm capacity outputs
        hpositive stmt hwrite
        (mapSymbolic tm capacity wire symbolic) := by
  induction stmt generalizing symbolic with
  | push target write rest ih =>
      simp only [TM2SymbolicStatement.simulate]
      refine (ih _ _).trans ?_
      rw [push_map]
  | peek target read rest ih =>
      simp only [TM2SymbolicStatement.simulate]
      refine (ih _ _).trans ?_
      rw [peek_map]
  | pop target read rest ih =>
      simp only [TM2SymbolicStatement.simulate]
      refine (ih _ _).trans ?_
      rw [pop_map]
  | load update rest ih =>
      simp only [TM2SymbolicStatement.simulate]
      refine (ih _ _).trans ?_
      rw [load_map]
  | branch condition first second ihFirst ihSecond =>
      simp only [TM2SymbolicStatement.simulate]
      rw [select_map, branchCondition_map]
      apply congrArg₂
        (TM2SymbolicControl.select tm capacity outputs
          (TM2SymbolicControl.branchCondition tm capacity
            outputs (mapSymbolic tm capacity wire symbolic)
            condition))
      · exact ihFirst _ _
      · exact ihSecond _ _
  | goto jump =>
      simp only [TM2SymbolicStatement.simulate]
      rw [relabel_map]
      congr 1
      funext label
      exact gotoLabelSignal_map tm capacity wire
        symbolic jump label
  | halt =>
      simp only [TM2SymbolicStatement.simulate]
      rw [relabel_map]
      congr 1
      funext label
      exact haltLabelSignal_map tm wire label

end Undec.Core.Holant.Problem.TM2SymbolicReindex
