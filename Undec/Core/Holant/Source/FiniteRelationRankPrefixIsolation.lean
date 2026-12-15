module

public import Undec.Core.Holant.Source.FiniteRelationRootedParentForest

/-!
# Unprocessed rank classes stay isolated from earlier parent edges

When parent rank strictly decreases, every edge whose child rank is
below a cutoff has both endpoints below that cutoff. A point at or
above the cutoff has no incident processed edge and remains a singleton
component of their generated equivalence relation. This is the graph
separation needed to contract rooted parent edges in increasing rank.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

variable {α : Type*}

/-- Directed parent edges selected before a rank cutoff. -/
def RankPrefixParentStep
    (active : Set α) (rank : α → ℕ) (parent : α → α)
    (cutoff : ℕ) (first second : α) : Prop :=
  first ∈ active ∧ rank first < cutoff ∧ second = parent first

theorem rankPrefixParentStep_both_below
    (active : Set α) (rank : α → ℕ) (parent : α → α)
    (hdescent : ∀ point ∈ active, rank (parent point) < rank point)
    (cutoff : ℕ) {first second : α}
    (hstep : RankPrefixParentStep active rank parent cutoff first second) :
    rank first < cutoff ∧ rank second < cutoff := by
  obtain ⟨hactive, hfirst, rfl⟩ := hstep
  exact ⟨hfirst, (hdescent first hactive).trans hfirst⟩

/-- An unprocessed point remains an isolated class even after taking
the symmetric, transitive closure of all earlier parent edges. -/
theorem eqvGen_rankPrefixParentStep_eq_of_not_below
    (active : Set α) (rank : α → ℕ) (parent : α → α)
    (hdescent : ∀ point ∈ active, rank (parent point) < rank point)
    (cutoff : ℕ) {first second : α}
    (hfirst : cutoff ≤ rank first)
    (hpath : Relation.EqvGen
      (RankPrefixParentStep active rank parent cutoff) first second) :
    first = second := by
  have hisolated : ∀ {left right : α},
      Relation.EqvGen (RankPrefixParentStep active rank parent cutoff) left right →
      (cutoff ≤ rank left → left = right) ∧
        (cutoff ≤ rank right → left = right) := by
    intro left right hrelation
    induction hrelation with
    | rel left right hstep =>
        obtain ⟨hbelowLeft, hbelowRight⟩ :=
          rankPrefixParentStep_both_below active rank parent hdescent cutoff hstep
        exact ⟨by omega, by omega⟩
    | refl => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | symm left right _ ih =>
        exact ⟨fun h => (ih.2 h).symm, fun h => (ih.1 h).symm⟩
    | trans left middle right _ _ ihleft ihright =>
        constructor
        · intro hleft
          have hfirstEq := ihleft.1 hleft
          have hmiddle : cutoff ≤ rank middle := hfirstEq ▸ hleft
          exact hfirstEq.trans (ihright.1 hmiddle)
        · intro hright
          have hsecondEq := ihright.2 hright
          have hmiddle : cutoff ≤ rank middle := hsecondEq ▸ hright
          exact (ihleft.2 hmiddle).trans hsecondEq
  exact (hisolated hpath).1 hfirst

/-- The next child at the cutoff is not in the same processed-edge
component as its lower-rank parent. This is precisely the non-loop
condition on the abstract vertex quotient at that step. -/
theorem rankPrefixParentStep_child_not_connected_parent
    (active : Set α) (rank : α → ℕ) (parent : α → α)
    (hdescent : ∀ point ∈ active, rank (parent point) < rank point)
    (point : α) (hactive : point ∈ active) :
    ¬ Relation.EqvGen
        (RankPrefixParentStep active rank parent (rank point))
        point (parent point) := by
  intro hpath
  have heq := eqvGen_rankPrefixParentStep_eq_of_not_below
    active rank parent hdescent (rank point) (le_refl _) hpath
  have hlt := hdescent point hactive
  rw [← heq] at hlt
  exact Nat.lt_irrefl _ hlt

end Undec.Core.Holant.Source
