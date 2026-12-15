module

public import Undec.Core.Holant.Source.FiniteRelationRankPrefixIsolation
public import Undec.Core.Holant.Source.FiniteRelationBridgeNormalForm

/-!
# Processed parent edges in a rank-ordered contraction

The next child need not be the sole child at its rank. A sorted edge
schedule may already have processed other children of the same rank.
The next child is nevertheless isolated: it is not a processed child,
and it cannot be the parent of a processed child of no greater rank.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

variable {α : Type*}

/-- A chosen parent edge whose child has already been processed. -/
def ProcessedParentStep
    (processed : Finset α) (parent : α → α)
    (first second : α) : Prop :=
  first ∈ processed ∧ second = parent first

/-- A vertex is isolated from every other class before its own parent
edge is processed, provided earlier children have no larger rank. -/
theorem eqvGen_processedParentStep_eq_of_next_rank
    (processed : Finset α) (rank : α → ℕ) (parent : α → α)
    (hdescent : ∀ point ∈ processed, rank (parent point) < rank point)
    (next : α) (hnew : next ∉ processed)
    (hordered : ∀ point ∈ processed, rank point ≤ rank next)
    {other : α}
    (hpath : Relation.EqvGen
      (ProcessedParentStep processed parent) next other) :
    next = other := by
  have hstep : ∀ {first second},
      ProcessedParentStep processed parent first second →
        first ≠ next ∧ second ≠ next := by
    intro first second hedge
    obtain ⟨hfirst, rfl⟩ := hedge
    constructor
    · exact Ne.symm (by
        intro heq
        exact hnew (heq ▸ hfirst))
    · intro heq
      have hlt := hdescent first hfirst
      have hle := hordered first hfirst
      rw [heq] at hlt
      omega
  have hisolated : ∀ {first second},
      Relation.EqvGen (ProcessedParentStep processed parent) first second →
      (first = next → first = second) ∧
        (second = next → first = second) := by
    intro first second h
    induction h with
    | rel first second hedge =>
        obtain ⟨hfirst, hsecond⟩ := hstep hedge
        exact ⟨fun h => (hfirst h).elim,
          fun h => (hsecond h).elim⟩
    | refl => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | symm first second _ ih =>
        exact ⟨fun h => (ih.2 h).symm,
          fun h => (ih.1 h).symm⟩
    | trans first middle second _ _ ih₁ ih₂ =>
        constructor
        · intro hfirst
          have hleft := ih₁.1 hfirst
          have hmiddle : middle = next := hleft.symm.trans hfirst
          exact hleft.trans (ih₂.1 hmiddle)
        · intro hsecond
          have hright := ih₂.2 hsecond
          have hmiddle : middle = next := hright.trans hsecond
          exact (ih₁.2 hmiddle).trans hright
  exact (hisolated hpath).1 rfl

/-- The next ranked parent edge is a non-loop in the quotient by all
earlier selected edges, including same-rank edges. -/
theorem processedParentStep_child_not_connected_parent
    (processed : Finset α) (rank : α → ℕ) (parent : α → α)
    (hdescent : ∀ point ∈ processed,
      rank (parent point) < rank point)
    (next : α) (hnew : next ∉ processed)
    (hordered : ∀ point ∈ processed, rank point ≤ rank next)
    (hnextDescent : rank (parent next) < rank next) :
    ¬ Relation.EqvGen (ProcessedParentStep processed parent)
      next (parent next) := by
  intro hpath
  have heq := eqvGen_processedParentStep_eq_of_next_rank
    processed rank parent hdescent next hnew hordered hpath
  rw [← heq] at hnextDescent
  exact Nat.lt_irrefl _ hnextDescent

/-- Extending the processed-child set by one fresh child is literally
adding its directed parent edge. -/
theorem processedParentStep_insert_iff_bridge
    [DecidableEq α]
    (processed : Finset α) (parent : α → α)
    (next first second : α) :
    ProcessedParentStep (insert next processed) parent first second ↔
      FiniteRelation.Bridge (ProcessedParentStep processed parent)
        next (parent next) first second := by
  simp only [ProcessedParentStep, FiniteRelation.Bridge,
    Finset.mem_insert]
  constructor
  · rintro ⟨hmem, hparent⟩
    rcases hmem with hnext | hold
    · right
      exact ⟨hnext, by simpa [hnext] using hparent⟩
    · exact Or.inl ⟨hold, hparent⟩
  · rintro (⟨hold, hparent⟩ | ⟨hnext, hparent⟩)
    · exact ⟨Or.inr hold, hparent⟩
    · exact ⟨Or.inl hnext, by simpa [hnext] using hparent⟩

end Undec.Core.Holant.Source
