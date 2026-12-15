module

public import Undec.Core.Holant.Source.FiniteRelationRootDeletion
public import Mathlib.Data.Nat.Find

/-!
# Rank-decreasing parents toward a rooted relation

If every point reaches a designated root set through a relation's
undirected edges, each non-root point has a chosen adjacent parent of
strictly smaller natural rank. The construction uses the shortest
finite relation walk; it does not require the graph to be acyclic or
finite. It supplies the parent data for later finite contraction traces.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

variable {α : Type*}

/-- A walk of exactly the displayed length from a point to a root. -/
inductive RootWalk (relation : α → α → Prop) (roots : Set α) :
    ℕ → α → Prop
  | root {point} : point ∈ roots → RootWalk relation roots 0 point
  | step {count point next} :
      relation point next →
      RootWalk relation roots count next →
      RootWalk relation roots (count + 1) point

theorem exists_rootWalk_of_reflTransGen
    (relation : α → α → Prop) (roots : Set α)
    {point root : α}
    (hpath : Relation.ReflTransGen relation point root)
    (hroot : root ∈ roots) :
    ∃ count, RootWalk relation roots count point := by
  induction hpath using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, RootWalk.root hroot⟩
  | @head point next hstep _ ih =>
      obtain ⟨count, htail⟩ := ih
      exact ⟨count + 1, RootWalk.step hstep htail⟩

/-- A shortest undirected walk gives a parent edge that strictly
decreases its rank. Each chosen parent edge is a genuine forward or
reverse edge of the original relation. -/
theorem exists_rooted_parent_rank
    (relation : α → α → Prop) (roots : Set α)
    (hrooted : ∀ point : α, ∃ root ∈ roots,
      Relation.EqvGen relation point root) :
    ∃ (rank : α → ℕ) (parent : α → α),
      (∀ point ∈ roots, rank point = 0) ∧
      (∀ point ∉ roots,
        SymmetricStep relation point (parent point) ∧
          rank (parent point) < rank point) := by
  classical
  have hwalk (point : α) :
      ∃ count, RootWalk (SymmetricStep relation) roots count point := by
    obtain ⟨root, hroot, hpath⟩ := hrooted point
    exact exists_rootWalk_of_reflTransGen
      (SymmetricStep relation) roots
      (reflTransGen_symmetricStep_of_eqvGen hpath) hroot
  let rank : α → ℕ := fun point => Nat.find (hwalk point)
  have hzero (point : α) (hpoint : point ∈ roots) : rank point = 0 := by
    have hle : rank point ≤ 0 := Nat.find_le (RootWalk.root hpoint)
    omega
  have hstep (point : α) (hpoint : point ∉ roots) :
      ∃ next : α,
        SymmetricStep relation point next ∧ rank next < rank point := by
    have hshort : RootWalk (SymmetricStep relation) roots
        (rank point) point := Nat.find_spec (hwalk point)
    generalize hcount : rank point = count at hshort
    cases hshort with
    | root hroot => exact (hpoint hroot).elim
    | @step count point next hedge htail =>
        refine ⟨next, hedge, ?_⟩
        have hle : rank next ≤ count := Nat.find_le htail
        omega
  let parent : α → α := fun point =>
    if hpoint : point ∈ roots then point else Classical.choose (hstep point hpoint)
  refine ⟨rank, parent, hzero, ?_⟩
  intro point hpoint
  have hchosen := Classical.choose_spec (hstep point hpoint)
  simpa only [parent, dite_eq_right hpoint] using hchosen

end Undec.Core.Holant.Source
