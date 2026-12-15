module

public import Undec.Core.Holant.Source.MapComponentReachability

/-!
# Rank-decreasing spanning certificates for finite maps

A parent pointer for each non-root dart gives a compact connectedness
certificate when it follows one actual rotation or pairing step and
strictly decreases a natural-number rank. The proof uses the existing
equivalence between component walks and executable bounded reachability.
It applies equally to literal numeric maps and canonical maps of shapes.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.MapCode

/-- A rooted, rank-decreasing tree of actual rotation or pairing steps
certifies connectedness of the finite map. -/
theorem connected_of_parent_rank
    (code : MapCode) (hwell : code.WellFormed)
    (root : Fin code.dartCount)
    (parent : Fin code.dartCount → Fin code.dartCount)
    (rank : Fin code.dartCount → ℕ)
    (hstep : ∀ dart, dart = root ∨
      code.ComponentStep (parent dart) dart)
    (hrank : ∀ dart, dart = root ∨
      rank (parent dart) < rank dart) :
    code.Connected := by
  have hroot : ∀ dart, Relation.EqvGen code.ComponentStep root dart := by
    intro dart
    suffices h : ∀ level : ℕ, ∀ point : Fin code.dartCount,
        rank point = level →
          Relation.EqvGen code.ComponentStep root point from
      h (rank dart) dart rfl
    intro level
    induction level using Nat.strong_induction_on with
    | h level ih =>
      intro point hlevel
      by_cases hpoint : point = root
      · subst point
        exact Relation.EqvGen.refl
          (r := code.ComponentStep) root
      · have hlt : rank (parent point) < level := by
          rw [← hlevel]
          exact (hrank point).resolve_left hpoint
        exact Relation.EqvGen.trans root (parent point) point
          (ih (rank (parent point)) hlt (parent point) rfl)
          (Relation.EqvGen.rel (parent point) point
            ((hstep point).resolve_left hpoint))
  intro start target
  apply (code.mem_reachableFrom_iff_eqvGen hwell start target).2
  exact Relation.EqvGen.trans start root target
    (hroot start).symm (hroot target)

end Undec.Core.Holant.Source.MapCode
