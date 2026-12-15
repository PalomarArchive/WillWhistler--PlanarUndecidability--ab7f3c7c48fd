module

public import Mathlib

/-!
# Finite reachable symbol alphabet of a Mathlib two-stack machine

`FinTM2` requires finite control and a finite input alphabet, but permits
an internal stack's type to be infinite. For a fixed machine, only
finitely many symbols can be written: every `push` statement chooses its
symbol from the finite state. Together with the finite input alphabet,
these symbols form a finite support for every run from an initial input.

This is a representation lemma for a future verifier-to-circuit tableau.
It does not encode a run or assert a complexity reduction.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.TM2FiniteAlphabet

/-- Collect the symbols that can be written by one finite statement
tree. The dependent pair records the target stack as well as its symbol. -/
def stmtWrittenSymbols {K Λ σ : Type} {Γ : K → Type} :
    Turing.TM2.Stmt Γ Λ σ → Set (Σ k, Γ k)
  | .push k write rest =>
      Set.range (fun state : σ => ⟨k, write state⟩) ∪
        stmtWrittenSymbols rest
  | .peek _ _ rest => stmtWrittenSymbols rest
  | .pop _ _ rest => stmtWrittenSymbols rest
  | .load _ rest => stmtWrittenSymbols rest
  | .branch _ first second =>
      stmtWrittenSymbols first ∪ stmtWrittenSymbols second
  | .goto _ => ∅
  | .halt => ∅

/-- A fixed statement has finitely many possible written symbols,
including when an internal stack's symbol type is infinite. -/
theorem stmtWrittenSymbols_finite
    {K Λ σ : Type} {Γ : K → Type} [Finite σ]
    (stmt : Turing.TM2.Stmt Γ Λ σ) :
    (stmtWrittenSymbols stmt).Finite := by
  induction stmt with
  | push k write rest ih =>
      exact (Set.finite_range _).union ih
  | peek k read rest ih => exact ih
  | pop k read rest ih => exact ih
  | load update rest ih => exact ih
  | branch condition first second ihFirst ihSecond =>
      exact ihFirst.union ihSecond
  | goto _ => exact Set.finite_empty
  | halt => exact Set.finite_empty

/-- Every symbol a machine may write in any function label. -/
def machineWrittenSymbols (tm : Turing.FinTM2) :
    Set (Σ k, tm.Γ k) :=
  ⋃ label : tm.Λ, stmtWrittenSymbols (tm.m label)

theorem machineWrittenSymbols_finite (tm : Turing.FinTM2) :
    (machineWrittenSymbols tm).Finite := by
  letI := tm.ΛFin
  letI := tm.σFin
  exact Set.finite_iUnion
    (fun label => stmtWrittenSymbols_finite (tm.m label))

/-- The input alphabet, tagged by the input stack. -/
def machineInputSymbols (tm : Turing.FinTM2) :
    Set (Σ k, tm.Γ k) :=
  Set.range (fun symbol : tm.Γ tm.k₀ => ⟨tm.k₀, symbol⟩)

theorem machineInputSymbols_finite (tm : Turing.FinTM2) :
    (machineInputSymbols tm).Finite := by
  letI := tm.Γk₀Fin
  exact Set.finite_range _

/-- Finite global alphabet sufficient for the initial input and all
symbols physically written by the machine. -/
def machineReachableSymbols (tm : Turing.FinTM2) :
    Set (Σ k, tm.Γ k) :=
  machineInputSymbols tm ∪ machineWrittenSymbols tm

theorem machineReachableSymbols_finite (tm : Turing.FinTM2) :
    (machineReachableSymbols tm).Finite :=
  (machineInputSymbols_finite tm).union
    (machineWrittenSymbols_finite tm)

/-- For each physical stack, its reachable alphabet is a finite subset
of that stack's possibly infinite declared symbol type. -/
theorem reachableStackSymbols_finite
    (tm : Turing.FinTM2) (k : tm.K) :
    ({symbol : tm.Γ k |
      (⟨k, symbol⟩ : Σ index, tm.Γ index) ∈
        machineReachableSymbols tm} : Set (tm.Γ k)).Finite := by
  have hinj : Function.Injective
      (fun symbol : tm.Γ k =>
        (⟨k, symbol⟩ : Σ index, tm.Γ index)) := by
    intro first second h
    cases h
    rfl
  exact Set.Finite.preimage hinj.injOn
    (machineReachableSymbols_finite tm)

/-- Every symbol currently present on each stack belongs to one
tagged global symbol set. -/
def StacksSupported {K : Type} {Γ : K → Type}
    (allowed : Set (Σ k, Γ k))
    (storage : ∀ k, List (Γ k)) : Prop :=
  ∀ k symbol, symbol ∈ storage k →
    (⟨k, symbol⟩ : Σ index, Γ index) ∈ allowed

private theorem storageSupported_update
    {K : Type} {Γ : K → Type} [DecidableEq K]
    (allowed : Set (Σ k, Γ k))
    (storage : ∀ k, List (Γ k))
    (target : K) (replacement : List (Γ target))
    (hstack : StacksSupported allowed storage)
    (hreplacement : ∀ symbol ∈ replacement,
      (⟨target, symbol⟩ : Σ k, Γ k) ∈ allowed) :
    StacksSupported allowed
      (Function.update storage target replacement) := by
  intro k symbol hmem
  by_cases htarget : k = target
  · subst k
    have hsame :
        Function.update storage target replacement target =
          replacement := by simp
    rw [hsame] at hmem
    exact hreplacement symbol hmem
  · have hsame :
        Function.update storage target replacement k =
          storage k := by simp [htarget]
    rw [hsame] at hmem
    exact hstack k symbol hmem

/-- Executing one complete TM2 statement can only introduce symbols
listed among its `push` commands. -/
theorem stepAux_preserves_support
    {K Λ σ : Type} {Γ : K → Type} [DecidableEq K]
    (stmt : Turing.TM2.Stmt Γ Λ σ)
    (allowed : Set (Σ k, Γ k))
    (hwrite : stmtWrittenSymbols stmt ⊆ allowed)
    (state : σ) (storage : ∀ k, List (Γ k))
    (hstack : StacksSupported allowed storage) :
    StacksSupported allowed
      (Turing.TM2.stepAux stmt state storage).stk := by
  induction stmt generalizing state storage with
  | push k write rest ih =>
      have hsymbol :
          (⟨k, write state⟩ : Σ index, Γ index) ∈ allowed :=
        hwrite (Set.mem_union_left _ (Set.mem_range_self state))
      have hrest : stmtWrittenSymbols rest ⊆ allowed :=
        Set.Subset.trans (Set.subset_union_right) hwrite
      apply ih hrest state
        (Function.update storage k (write state :: storage k))
      exact storageSupported_update allowed storage k
        (write state :: storage k) hstack
        (by intro symbol hmem
            rcases List.mem_cons.mp hmem with h | h
            · subst symbol
              exact hsymbol
            · exact hstack k symbol h)
  | peek k read rest ih =>
      exact ih hwrite
        (read state (storage k).head?) storage hstack
  | pop k read rest ih =>
      apply ih hwrite
        (read state (storage k).head?)
        (Function.update storage k (storage k).tail)
      exact storageSupported_update allowed storage k
        (storage k).tail hstack
        (by intro symbol hmem
            exact hstack k symbol
              (List.mem_of_mem_tail hmem))
  | load update rest ih =>
      exact ih hwrite (update state) storage hstack
  | branch condition first second ihFirst ihSecond =>
      by_cases hcondition : condition state = true
      · have hfirst : stmtWrittenSymbols first ⊆ allowed :=
          Set.Subset.trans (Set.subset_union_left) hwrite
        simpa [Turing.TM2.stepAux, hcondition] using
          ihFirst hfirst state storage hstack
      · have hsecond : stmtWrittenSymbols second ⊆ allowed :=
          Set.Subset.trans (Set.subset_union_right) hwrite
        simpa [Turing.TM2.stepAux, hcondition] using
          ihSecond hsecond state storage hstack
  | goto label => exact hstack
  | halt => exact hstack

/-- A configuration's current storage contains only allowed tagged
symbols. -/
def CfgSupported (tm : Turing.FinTM2)
    (allowed : Set (Σ k, tm.Γ k)) (cfg : tm.Cfg) : Prop :=
  StacksSupported allowed cfg.stk

private theorem stmtWritten_subset_machine
    (tm : Turing.FinTM2) (label : tm.Λ) :
    stmtWrittenSymbols (tm.m label) ⊆
      machineReachableSymbols tm := by
  intro symbol hmem
  apply Set.mem_union_right
  exact Set.mem_iUnion.mpr ⟨label, hmem⟩

/-- Every single machine step preserves the global finite symbol
support, regardless of the current contents of its internal storage. -/
theorem step_preserves_support
    (tm : Turing.FinTM2) (cfg next : tm.Cfg)
    (hstep : tm.step cfg = some next)
    (hcfg : CfgSupported tm
      (machineReachableSymbols tm) cfg) :
    CfgSupported tm (machineReachableSymbols tm) next := by
  letI := tm.kDecidableEq
  rcases cfg with ⟨current, state, storage⟩
  cases current with
  | none =>
      simp [Turing.FinTM2.step, Turing.TM2.step] at hstep
  | some label =>
      have hresult :
          next = Turing.TM2.stepAux
            (tm.m label) state storage := by
        have hs : some next = some
            (Turing.TM2.stepAux (tm.m label) state storage) := by
          simpa [Turing.FinTM2.step, Turing.TM2.step]
            using hstep.symm
        exact Option.some.inj hs
      subst next
      exact stepAux_preserves_support
        (tm.m label) (machineReachableSymbols tm)
        (stmtWritten_subset_machine tm label)
        state storage hcfg

/-- The initial stack contains only symbols from its finite input
alphabet; every other stack starts empty. -/
theorem initList_supported
    (tm : Turing.FinTM2)
    (input : List (tm.Γ tm.k₀)) :
    CfgSupported tm (machineReachableSymbols tm)
      (Turing.initList tm input) := by
  letI := tm.kDecidableEq
  intro k symbol hmem
  by_cases hk : k = tm.k₀
  · subst k
    apply Set.mem_union_left
    exact Set.mem_range_self symbol
  · simp [Turing.initList, hk] at hmem

/-- Every configuration reachable from a physical initial input uses
only the same finite tagged symbol set. This is the finite-alphabet
resource needed before encoding generic TM2 tableaux by Boolean wires. -/
theorem reaches_supported
    (tm : Turing.FinTM2)
    (input : List (tm.Γ tm.k₀)) (cfg : tm.Cfg)
    (hreach : Turing.TM2.Reaches tm.m
      (Turing.initList tm input) cfg) :
    CfgSupported tm (machineReachableSymbols tm) cfg := by
  induction hreach with
  | refl => exact initList_supported tm input
  | tail hab hbc ih =>
      exact step_preserves_support tm _ _
        (Option.mem_def.mp hbc) ih

end Undec.Core.Holant.Problem.TM2FiniteAlphabet
