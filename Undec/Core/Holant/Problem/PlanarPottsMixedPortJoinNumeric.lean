module

public import Undec.Core.Holant.Problem.PlanarPottsMixedPortJoinSequence
public import Undec.Core.Holant.Problem.PlanarPottsDisjointSumNumericTables
public import Undec.Core.Holant.Problem.PlanarPottsVertexCornerWordProgram
public import Undec.Core.Holant.Complexity.Structured.ProductRouting

/-!
# Numeric tables for mixed component and face joins

Every mixed join swaps two rotation successors on the same fixed dart
carrier. Its table operation is uniform whether the topological
certificate joins components or splits a face. This identifies the
numeric fold with each certified geometric stage, including temporarily
disconnected stages that have no official plane-query encoding.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts

open Undec.Core.Holant.Problem
open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "NL" => listBitEncoding N
local notation "Rows" => prodBitEncoding NL NL
local notation "Sites" => prodBitEncoding N N

/-- A source-paid numeric join step on a pair of named corner darts. -/
noncomputable def mixedPortNumericStepProgram :
    Program ((List ℕ × List ℕ) × (ℕ × ℕ))
      (List ℕ × List ℕ) (prodBitEncoding Rows Sites) Rows :=
  joinVertexTables.comp (swapProduct Rows Sites)

@[simp] theorem mixedPortNumericStepProgram_run
    (tables : List ℕ × List ℕ) (first second : ℕ) :
    mixedPortNumericStepProgram.run (tables, (first, second)) =
      joinVertexNumericTables first second tables := rfl

/-- Every certified mixed join has exactly the source-paid numeric
table result. Only distinctness of the selected vertex cycles enters
this equality; component/face geometry supplies planarity separately. -/
theorem mixedPortNumericStepProgram_correct
    {darts : ℕ} (input : FixedPlanarPottsForestInput darts)
    (first second : Fin darts)
    (resource : input.JoinResource first second) :
    mixedPortNumericStepProgram.run
      (rawPottsTables input.toCode, (first.val, second.val)) =
      rawPottsTables (input.join first second resource).toCode := by
  rw [mixedPortNumericStepProgram_run]
  have hdistinct : first ≠ second := by
    intro heq
    subst second
    exact input.separate_of_resource first first resource
      (Equiv.Perm.SameCycle.refl _ first)
  exact joinVertexNumericTables_raw input.toCode
    input.wellFormed first second hdistinct

/-- The finite list of physical corner numbers of a mixed trace. -/
def mixedPortTraceSites
    {darts steps : ℕ} (trace : MixedPortJoinSequence darts steps)
    (count : ℕ) (_hcount : count ≤ steps) : List (ℕ × ℕ) :=
  List.ofFn (fun index : Fin count =>
    ((trace.first index.val).val, (trace.second index.val).val))

theorem mixedPortTraceSites_succ
    {darts steps : ℕ} (trace : MixedPortJoinSequence darts steps)
    (count : ℕ) (hcount : count + 1 ≤ steps) :
    mixedPortTraceSites trace (count + 1) hcount =
      mixedPortTraceSites trace count (by omega) ++
        [((trace.first count).val, (trace.second count).val)] := by
  unfold mixedPortTraceSites
  rw [List.ofFn_succ']
  simp only [List.concat_eq_append]
  congr 1

/-- Numeric interpretation of every prefix of a certified mixed
trace. Temporary disconnected stages are represented by raw tables. -/
theorem mixedPortNumericFold_prefix
    {darts steps : ℕ} (trace : MixedPortJoinSequence darts steps) :
    ∀ count, (hcount : count ≤ steps) →
      (mixedPortTraceSites trace count hcount).foldl
        (fun tables sites =>
          mixedPortNumericStepProgram.run (tables, sites))
        (rawPottsTables (trace.stage 0).toCode) =
      rawPottsTables (trace.stage count).toCode := by
  intro count
  induction count with
  | zero => intro _; rfl
  | succ count ih =>
      intro hcount
      have hstep : count < steps := Nat.lt_of_succ_le hcount
      rw [mixedPortTraceSites_succ trace count hcount,
        List.foldl_append, List.foldl_cons, List.foldl_nil,
        ih (Nat.le_of_lt hstep)]
      rw [trace.next count hstep]
      exact mixedPortNumericStepProgram_correct
        (trace.stage count) (trace.first count)
        (trace.second count) (trace.resource count hstep)

theorem mixedPortNumericFold_final
    {darts steps : ℕ} (trace : MixedPortJoinSequence darts steps) :
    (mixedPortTraceSites trace steps le_rfl).foldl
      (fun tables sites =>
        mixedPortNumericStepProgram.run (tables, sites))
      (rawPottsTables (trace.stage 0).toCode) =
    rawPottsTables (trace.stage steps).toCode :=
  mixedPortNumericFold_prefix trace steps le_rfl

end Undec.Core.Holant.Problem.Potts
