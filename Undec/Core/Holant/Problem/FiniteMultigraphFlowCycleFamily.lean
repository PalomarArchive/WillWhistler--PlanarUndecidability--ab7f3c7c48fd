module

public import Undec.Core.Holant.Problem.FiniteMultigraphFlowCycles

/-!
# Flow coefficient of a finite family of circuits

The circuit list carries exactly the rank facts needed to multiply
the single-cycle flow law. Its members are edge-disjoint, and nullity
adds across each circuit and the remaining union. This statement is
independent of how a graph or map presents those circuits.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open scoped Classical

variable {E : Type*} [DecidableEq E]

/-- Union of the named edge sets in a circuit family. -/
def flowCycleFamilyEdges : List (Finset E) → Finset E
  | [] => ∅
  | cycle :: rest => cycle ∪ flowCycleFamilyEdges rest

/-- Rank hypotheses for a disjoint circuit family. -/
inductive FlowCycleFamily (rank : Finset E → ℕ) :
    List (Finset E) → Prop
  | nil : FlowCycleFamily rank []
  | cons (cycle : Finset E) (rest : List (Finset E))
      (nonempty : cycle.Nonempty)
      (proper : ∀ subset ⊆ cycle, subset ≠ cycle →
        rank subset = subset.card)
      (full : rank cycle + 1 = cycle.card)
      (disjoint : Disjoint cycle (flowCycleFamilyEdges rest))
      (nullity : ∀ a ⊆ cycle,
        ∀ b ⊆ flowCycleFamilyEdges rest,
          (a ∪ b).card - rank (a ∪ b) =
            (a.card - rank a) + (b.card - rank b))
      (tail : FlowCycleFamily rank rest) :
      FlowCycleFamily rank (cycle :: rest)

/-- Every circuit contributes one factor `q−1`, including one-edge
loops and two-edge parallel circuits when they meet the rank facts. -/
theorem flowSupportCoefficient_cycleFamily
    (q : ℤ) (rank : Finset E → ℕ)
    (cycles : List (Finset E))
    (hfamily : FlowCycleFamily rank cycles) :
    flowSupportCoefficient q rank (flowCycleFamilyEdges cycles) =
      (q - 1) ^ cycles.length := by
  induction hfamily with
  | nil =>
      simp [flowCycleFamilyEdges, flowSupportCoefficient]
  | cons cycle rest hnonempty hproper hfull hdisjoint hnullity _ ih =>
      rw [flowCycleFamilyEdges,
        flowSupportCoefficient_union_of_nullity_add
          q rank cycle (flowCycleFamilyEdges rest)
          hdisjoint hnullity,
        flowSupportCoefficient_singleCycle
          q rank cycle hnonempty hproper hfull,
        ih]
      simp [pow_succ, mul_comm]

end Undec.Core.Holant.Problem
