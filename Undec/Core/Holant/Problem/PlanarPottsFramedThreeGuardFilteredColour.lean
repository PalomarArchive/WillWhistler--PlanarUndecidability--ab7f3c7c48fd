module

public import Undec.Core.Holant.Problem.PlanarPottsThreeFaceGuardFilteredColour
public import Undec.Core.Holant.Problem.PlanarPottsFramedThreeGuardRoute

/-!
# Compositional colouring law for five certified physical joins

The two anchor identifications retain dart numbers. The three guard
edges append six darts and carry an exact restriction to the old
colouring. This theorem composes their factor-one relations while
preserving any predicate that later operations impose on old darts.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open scoped Classical

namespace FramedThreeGuardRoute

noncomputable def restrictColour {input : PlanarPottsInput}
    (route : FramedThreeGuardRoute input)
    (colour : Fin route.output.val.dartCount → Fin 3) :
    Fin input.val.dartCount → Fin 3 :=
  route.guards.restrictColour colour

def oldConstraint {input : PlanarPottsInput}
    (route : FramedThreeGuardRoute input)
    (colour : Fin input.val.dartCount → Fin 3) : Prop :=
  colour route.anchors.falseJoin.hostPort =
      colour route.anchors.falseJoin.cellPort ∧
    colour route.anchors.referenceJoin.hostPort =
      colour route.anchors.referenceJoin.cellPort ∧
    route.guards.oldGuardConstraint colour

/-- Exact colouring equivalence for a physical five-join route,
including any later constraint on the original input's darts. -/
noncomputable def filteredColouringEquiv
    {input : PlanarPottsInput}
    (route : FramedThreeGuardRoute input)
    (Q : (Fin input.val.dartCount → Fin 3) → Prop) :
    {colour : Fin route.output.val.dartCount → Fin 3 //
      ProperThreeColouring route.output.val colour ∧
        Q (route.restrictColour colour)} ≃
    {old : Fin input.val.dartCount → Fin 3 //
      ProperThreeColouring input.val old ∧
        route.oldConstraint old ∧ Q old} := by
  let guards := route.guards.filteredColouringEquiv Q
  let anchors :
      {old : Fin input.val.dartCount → Fin 3 //
        ProperThreeColouring route.anchors.output.val old ∧
          route.guards.oldGuardConstraint old ∧ Q old} ≃
      {old : Fin input.val.dartCount → Fin 3 //
        ProperThreeColouring input.val old ∧
          route.oldConstraint old ∧ Q old} :=
    Equiv.subtypeEquiv (Equiv.refl _) (fun colour => by
      simp only [Equiv.refl_apply]
      rw [route.anchors.proper_iff colour]
      simp [oldConstraint, and_assoc])
  exact guards.trans anchors

theorem filteredCard
    {input : PlanarPottsInput}
    (route : FramedThreeGuardRoute input)
    (Q : (Fin input.val.dartCount → Fin 3) → Prop) :
    Nat.card {colour : Fin route.output.val.dartCount → Fin 3 //
      ProperThreeColouring route.output.val colour ∧
        Q (route.restrictColour colour)} =
    Nat.card {old : Fin input.val.dartCount → Fin 3 //
      ProperThreeColouring input.val old ∧
        route.oldConstraint old ∧ Q old} :=
  Nat.card_congr (route.filteredColouringEquiv Q)

/-- The unfiltered factor-one map, used to compose many certified
five-operation routes. -/
noncomputable def baseColouringEquiv
    {input : PlanarPottsInput}
    (route : FramedThreeGuardRoute input) :
    {colour : Fin route.output.val.dartCount → Fin 3 //
      ProperThreeColouring route.output.val colour} ≃
    {old : Fin input.val.dartCount → Fin 3 //
      ProperThreeColouring input.val old ∧
        route.oldConstraint old} := by
  let left :
      {colour : Fin route.output.val.dartCount → Fin 3 //
        ProperThreeColouring route.output.val colour} ≃
      {colour : Fin route.output.val.dartCount → Fin 3 //
        ProperThreeColouring route.output.val colour ∧ True} :=
    Equiv.subtypeEquiv (Equiv.refl _) (fun colour => by simp)
  let right :
      {old : Fin input.val.dartCount → Fin 3 //
        ProperThreeColouring input.val old ∧
          route.oldConstraint old ∧ True} ≃
      {old : Fin input.val.dartCount → Fin 3 //
        ProperThreeColouring input.val old ∧
          route.oldConstraint old} :=
    Equiv.subtypeEquiv (Equiv.refl _) (fun colour => by simp)
  exact left.trans ((route.filteredColouringEquiv (fun _ => True)).trans right)

/-- A canonical corrected colouring retains every old numbered dart
colour after the three appended guard edges; the anchor joins do not
renumber darts. -/
theorem baseColouringEquiv_symm_restrict
    {input : PlanarPottsInput} (route : FramedThreeGuardRoute input)
    (old : {colour : Fin input.val.dartCount → Fin 3 //
      ProperThreeColouring input.val colour ∧
        route.oldConstraint colour}) :
    route.restrictColour ((route.baseColouringEquiv.symm old).val) =
      old.val := by
  have h := congrArg Subtype.val
    (route.baseColouringEquiv.apply_symm_apply old)
  change route.restrictColour
    ((route.baseColouringEquiv.symm old).val) = old.val at h
  exact h

end FramedThreeGuardRoute

end Undec.Core.Holant.Problem
