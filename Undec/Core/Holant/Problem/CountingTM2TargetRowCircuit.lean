module

public import Undec.Core.Holant.Problem.CountingVerifierTransitionRelation

/-!
# Exact circuit test for a physical TM2 target row

A target configuration need not use the fixed machine's reachable
alphabet. In that case no legal supported public row can equal it, and
the circuit is constant false. Otherwise each one-hot coordinate is
compared with the target's bit. The resulting real circuit is linear
in the public row width and is exact on all legal bounded rows.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.TM2TargetRowCircuit

open scoped Classical
open Undec.Core.Holant.Problem.BooleanExpression
open Undec.Core.Holant.Problem.TM2FiniteAlphabet
open Undec.Core.Holant.Problem.TM2FiniteBitCoding
open Undec.Core.Holant.Problem.TM2FiniteControlCircuit
open Undec.Core.Holant.Problem.TM2TransitionRelationCircuit

/-- Test one coordinate against a supported bounded target. -/
noncomputable def targetLiteral
    (tm : Turing.FinTM2) (width : ℕ)
    (target : BoundedCfg tm width)
    (bit : BitIndex tm width) :
    BooleanExpression (rowBits tm width) :=
  if bits tm width target bit then
    .input (wire tm width bit)
  else .neg (.input (wire tm width bit))

theorem targetLiteral_eval
    (tm : Turing.FinTM2) (width : ℕ)
    (target cfg : BoundedCfg tm width)
    (bit : BitIndex tm width) :
    (targetLiteral tm width target bit).eval
        (bitVector tm width cfg) =
      decide (bits tm width cfg bit =
        bits tm width target bit) := by
  cases htarget : bits tm width target bit <;>
    simp [targetLiteral, htarget, BooleanExpression.eval,
      bitVector_wire]

theorem targetLiteral_size_le
    (tm : Turing.FinTM2) (width : ℕ)
    (target : BoundedCfg tm width)
    (bit : BitIndex tm width) :
    (targetLiteral tm width target bit).size ≤ 2 := by
  cases htarget : bits tm width target bit <;>
    simp [targetLiteral, htarget, BooleanExpression.size]

/-- Conjunction of all row-bit comparisons. -/
noncomputable def boundedTargetFormula
    (tm : Turing.FinTM2) (width : ℕ)
    (target : BoundedCfg tm width) :
    BooleanExpression (rowBits tm width) :=
  bigAnd ((bitList tm width).map
    (targetLiteral tm width target))

theorem boundedTargetFormula_correct
    (tm : Turing.FinTM2) (width : ℕ)
    (target cfg : BoundedCfg tm width) :
    (boundedTargetFormula tm width target).eval
        (bitVector tm width cfg) = true ↔
      cfg = target := by
  rw [boundedTargetFormula, bigAnd_eval_true_iff]
  constructor
  · intro hall
    apply bits_injective tm width
    funext bit
    have hterm := hall (targetLiteral tm width target bit)
      (List.mem_map.mpr
        ⟨bit, mem_bitList tm width bit, rfl⟩)
    rw [targetLiteral_eval] at hterm
    exact of_decide_eq_true hterm
  · intro heq
    subst cfg
    intro term hterm
    obtain ⟨bit, _, rfl⟩ := List.mem_map.mp hterm
    rw [targetLiteral_eval]
    simp

/-- Raw target rows that cannot be represented by this fixed public
code are rejected by a constant-false expression. -/
noncomputable def targetFormula
    (tm : Turing.FinTM2) (width : ℕ)
    (target : tm.Cfg) :
    BooleanExpression (rowBits tm width) :=
  if h : CfgSupported tm (machineReachableSymbols tm) target ∧
      ∀ k : tm.K, (target.stk k).length ≤ width then
    boundedTargetFormula tm width ⟨target, h⟩
  else .falseExpr

theorem targetFormula_correct
    (tm : Turing.FinTM2) (width : ℕ)
    (target : tm.Cfg) (cfg : BoundedCfg tm width) :
    (targetFormula tm width target).eval
        (bitVector tm width cfg) = true ↔
      cfg.val = target := by
  by_cases htarget :
      CfgSupported tm (machineReachableSymbols tm) target ∧
        ∀ k : tm.K, (target.stk k).length ≤ width
  · simp only [targetFormula, dite_eq_left htarget]
    rw [boundedTargetFormula_correct]
    exact Subtype.mk_eq_mk
  · simp only [targetFormula, dite_eq_right htarget,
      BooleanExpression.eval, Bool.false_eq_true,
      false_iff]
    intro heq
    apply htarget
    subst target
    exact cfg.property

theorem boundedTargetFormula_size_le
    (tm : Turing.FinTM2) (width : ℕ)
    (target : BoundedCfg tm width) :
    (boundedTargetFormula tm width target).size ≤
      1 + 3 * rowBits tm width := by
  rw [boundedTargetFormula, bigAnd_size]
  let terms := (bitList tm width).map
    (targetLiteral tm width target)
  have hsum : (terms.map BooleanExpression.size).sum ≤
      2 * terms.length := by
    have hraw := List.sum_le_length_nsmul
      (terms.map BooleanExpression.size) 2 (by
        intro value hvalue
        obtain ⟨term, hterm, rfl⟩ :=
          List.mem_map.mp hvalue
        obtain ⟨bit, _, rfl⟩ :=
          List.mem_map.mp hterm
        exact targetLiteral_size_le tm width target bit)
    simpa [nsmul_eq_mul, Nat.mul_comm] using hraw
  have hlength : terms.length = rowBits tm width := by
    simpa [terms] using bitList_length tm width
  change 1 + (terms.map BooleanExpression.size).sum +
      terms.length ≤ 1 + 3 * rowBits tm width
  rw [hlength] at hsum ⊢
  omega

theorem targetFormula_size_le
    (tm : Turing.FinTM2) (width : ℕ)
    (target : tm.Cfg) :
    (targetFormula tm width target).size ≤
      1 + 3 * rowBits tm width := by
  by_cases htarget :
      CfgSupported tm (machineReachableSymbols tm) target ∧
        ∀ k : tm.K, (target.stk k).length ≤ width
  · simpa [targetFormula, htarget] using
      boundedTargetFormula_size_le tm width
        (⟨target, htarget⟩ : BoundedCfg tm width)
  · simp [targetFormula, htarget,
      BooleanExpression.size]

noncomputable def targetCircuit
    (tm : Turing.FinTM2) (width : ℕ)
    (target : tm.Cfg) :=
  (targetFormula tm width target).closedCircuit

theorem targetCircuit_correct
    (tm : Turing.FinTM2) (width : ℕ)
    (target : tm.Cfg) (cfg : BoundedCfg tm width) :
    (targetCircuit tm width target).2.eval
        (bitVector tm width cfg) = true ↔
      cfg.val = target := by
  rw [targetCircuit, closedCircuit_correct]
  exact targetFormula_correct tm width target cfg

theorem targetCircuit_gateCount_le
    (tm : Turing.FinTM2) (width : ℕ)
    (target : tm.Cfg) :
    (targetCircuit tm width target).1 ≤
      2 + 3 * (bitBase tm + width * bitPerCell tm) := by
  rw [targetCircuit, closedCircuit_gateCount]
  have hsize := targetFormula_size_le tm width target
  change (targetFormula tm width target).size ≤
    1 + 3 *
      (@Fintype.card (BitIndex tm width)
        (bitIndexFintype tm width)) at hsize
  rw [bitIndex_card] at hsize
  omega

end Undec.Core.Holant.Problem.TM2TargetRowCircuit
