module

public import Undec.Core.Holant.Problem.CountingTM2SymbolicSizePrimitives

/-!
# Uniform size bounds for symbolic TM2 control

Goto and branch tests are finite-state lookups. A symbolic branch
duplicates its test once per output bit, so the exact conditional size
accounts for both copies and both branch outputs. All costs are
independent of the public tableau width.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.TM2SymbolicControlSize

open scoped Classical
open Undec.Core.Holant.Problem.BooleanExpression
open Undec.Core.Holant.Problem.TM2FiniteBitCoding
open Undec.Core.Holant.Problem.TM2SymbolicConfiguration
open Undec.Core.Holant.Problem.TM2SymbolicControl
open Undec.Core.Holant.Problem.TM2SymbolicSizePrimitives

theorem size_cond {inputs : ℕ}
    (test first second : BooleanExpression inputs) :
    (BooleanExpression.cond test first second).size =
      2 * test.size + first.size + second.size + 7 := by
  simp [BooleanExpression.cond, size_disj,
    BooleanExpression.size]
  omega

theorem size_branchCondition
    (tm : Turing.FinTM2) (capacity inputs limit : ℕ)
    (symbolic : SymbolicCfg tm capacity inputs)
    (hsize : SizeLe tm capacity inputs limit symbolic)
    (condition : tm.σ → Bool) :
    (branchCondition tm capacity inputs symbolic condition).size ≤
      stateBound tm limit := by
  letI : Fintype tm.σ := tm.σFin
  change (symbolicLookup condition true
    (stateSignal symbolic)).size ≤ stateBound tm limit
  have hlookup := symbolicLookup_size_le condition true
    (stateSignal symbolic) limit (by
      intro state
      exact hsize (.inr (.inl state)))
  unfold stateBound
  omega

theorem size_select
    (tm : Turing.FinTM2) (capacity inputs : ℕ)
    (test : BooleanExpression inputs)
    (first second : SymbolicCfg tm capacity inputs)
    (testLimit firstLimit secondLimit : ℕ)
    (htest : test.size ≤ testLimit)
    (hfirst : SizeLe tm capacity inputs firstLimit first)
    (hsecond : SizeLe tm capacity inputs secondLimit second) :
    SizeLe tm capacity inputs
      (2 * testLimit + firstLimit + secondLimit + 7)
      (select tm capacity inputs test first second) := by
  intro bit
  change (BooleanExpression.cond test (first bit)
    (second bit)).size ≤ _
  rw [size_cond]
  have hf := hfirst bit
  have hs := hsecond bit
  omega

theorem size_goto
    (tm : Turing.FinTM2) (capacity inputs limit : ℕ)
    (symbolic : SymbolicCfg tm capacity inputs)
    (hsize : SizeLe tm capacity inputs limit symbolic)
    (jump : tm.σ → tm.Λ) :
    SizeLe tm capacity inputs (stateBound tm limit)
      (relabel tm capacity inputs symbolic
        (gotoLabelSignal tm capacity inputs symbolic jump)) := by
  letI : Fintype tm.σ := tm.σFin
  intro bit
  cases bit with
  | inl label =>
      change (symbolicLookup (fun state => some (jump state))
        label (stateSignal symbolic)).size ≤ stateBound tm limit
      have hlookup := symbolicLookup_size_le
        (fun state => some (jump state)) label
        (stateSignal symbolic) limit (by
          intro state
          exact hsize (.inr (.inl state)))
      unfold stateBound
      omega
  | inr other =>
      change (symbolic (.inr other)).size ≤ stateBound tm limit
      exact (hsize _).trans (by unfold stateBound; omega)

theorem size_halt
    (tm : Turing.FinTM2) (capacity inputs limit : ℕ)
    (symbolic : SymbolicCfg tm capacity inputs)
    (hsize : SizeLe tm capacity inputs limit symbolic) :
    SizeLe tm capacity inputs (limit + 1)
      (relabel tm capacity inputs symbolic
        (haltLabelSignal tm inputs)) := by
  intro bit
  cases bit with
  | inl label =>
      change (haltLabelSignal tm inputs label).size ≤ limit + 1
      by_cases hlabel : none = label <;>
        simp [haltLabelSignal, hlabel,
          BooleanExpression.size]
  | inr other =>
      change (symbolic (.inr other)).size ≤ limit + 1
      have := hsize (.inr other)
      omega

end Undec.Core.Holant.Problem.TM2SymbolicControlSize
