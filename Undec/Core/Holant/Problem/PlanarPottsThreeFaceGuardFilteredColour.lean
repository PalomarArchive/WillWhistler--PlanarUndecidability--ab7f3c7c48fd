module

public import Undec.Core.Holant.Problem.PlanarPottsThreeFaceGuardRoute

/-!
# Filtered colouring law for a three-guard face route

The three edges have a factor-one restriction map even when a later
construction imposes another predicate on the old colouring. This is
the compositional form of the existing count theorem. It retains the
successive face certificates in `ThreeFaceGuardRoute`.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open scoped Classical

namespace ThreeFaceGuardRoute

def restrictColour {input : PlanarPottsInput}
    (route : ThreeFaceGuardRoute input)
    (colour : Fin route.output.val.dartCount → Fin 3) :
    Fin input.val.dartCount → Fin 3 :=
  restrictPendantColour input.val
    (restrictPendantColour route.first.output.val
      (restrictPendantColour route.second.output.val colour))

def oldGuardConstraint {input : PlanarPottsInput}
    (route : ThreeFaceGuardRoute input)
    (colour : Fin input.val.dartCount → Fin 3) : Prop :=
  colour route.first.reference ≠ colour route.first.signal ∧
    colour route.secondReference ≠ colour route.secondSignal ∧
    colour route.thirdReference ≠ colour route.thirdSignal

/-- A certified three-edge route identifies its final colourings with
old proper colourings obeying precisely the three named guards and an
arbitrary additional old-colouring predicate. -/
noncomputable def filteredColouringEquiv
    {input : PlanarPottsInput}
    (route : ThreeFaceGuardRoute input)
    (Q : (Fin input.val.dartCount → Fin 3) → Prop) :
    {colour : Fin route.output.val.dartCount → Fin 3 //
      ProperThreeColouring route.output.val colour ∧
        Q (route.restrictColour colour)} ≃
    {old : Fin input.val.dartCount → Fin 3 //
      ProperThreeColouring input.val old ∧
        route.oldGuardConstraint old ∧ Q old} := by
  let first := route.first
  let second := route.second
  let third := route.third
  let Q3 : (Fin route.second.output.val.dartCount → Fin 3) → Prop :=
    fun colour => Q (restrictPendantColour input.val
      (restrictPendantColour route.first.output.val colour))
  let Q2 : (Fin route.first.output.val.dartCount → Fin 3) → Prop :=
    fun colour =>
      colour (Fin.castAdd 2 route.thirdReference) ≠
        colour (Fin.castAdd 2 route.thirdSignal) ∧
      Q (restrictPendantColour input.val colour)
  let Q1 : (Fin input.val.dartCount → Fin 3) → Prop :=
    fun colour =>
      colour route.secondReference ≠ colour route.secondSignal ∧
      colour route.thirdReference ≠ colour route.thirdSignal ∧
      Q colour
  let e3 := third.filteredColouringEquiv Q3
  let eq3 :
      {colour : Fin route.output.val.dartCount → Fin 3 //
        ProperThreeColouring route.output.val colour ∧
          Q (route.restrictColour colour)} ≃
      {colour : Fin route.second.output.val.dartCount → Fin 3 //
        ProperThreeColouring route.second.output.val colour ∧
          Q3 colour ∧
          colour route.third.reference ≠ colour route.third.signal} := by
    exact e3.trans (Equiv.subtypeEquiv (Equiv.refl _) (fun colour => by
      simp only [Equiv.refl_apply]
      tauto))
  let eq2 :
      {colour : Fin route.second.output.val.dartCount → Fin 3 //
        ProperThreeColouring route.second.output.val colour ∧
          Q3 colour ∧
          colour route.third.reference ≠ colour route.third.signal} ≃
      {colour : Fin route.first.output.val.dartCount → Fin 3 //
        ProperThreeColouring route.first.output.val colour ∧
          colour route.second.reference ≠ colour route.second.signal ∧
          Q2 colour} := by
    let before :
        {colour : Fin route.second.output.val.dartCount → Fin 3 //
          ProperThreeColouring route.second.output.val colour ∧
            Q3 colour ∧
            colour route.third.reference ≠ colour route.third.signal} ≃
        {colour : Fin route.second.output.val.dartCount → Fin 3 //
          ProperThreeColouring route.second.output.val colour ∧
            Q2 (restrictPendantColour route.first.output.val colour)} :=
      Equiv.subtypeEquiv (Equiv.refl _) (fun colour => by
      simp only [Equiv.refl_apply]
      rw [route.thirdReference_origin, route.thirdSignal_origin]
      simp [Q2, Q3, restrictPendantColour, pendantOldDart,
        and_assoc, and_comm])
    exact before.trans (second.filteredColouringEquiv Q2)
  let eq1 :
      {colour : Fin route.first.output.val.dartCount → Fin 3 //
        ProperThreeColouring route.first.output.val colour ∧
          colour route.second.reference ≠ colour route.second.signal ∧
          Q2 colour} ≃
      {colour : Fin input.val.dartCount → Fin 3 //
        ProperThreeColouring input.val colour ∧
          colour route.first.reference ≠ colour route.first.signal ∧
          Q1 colour} := by
    let before :
        {colour : Fin route.first.output.val.dartCount → Fin 3 //
          ProperThreeColouring route.first.output.val colour ∧
            colour route.second.reference ≠ colour route.second.signal ∧
            Q2 colour} ≃
        {colour : Fin route.first.output.val.dartCount → Fin 3 //
          ProperThreeColouring route.first.output.val colour ∧
            Q1 (restrictPendantColour input.val colour)} :=
      Equiv.subtypeEquiv (Equiv.refl _) (fun colour => by
      simp only [Equiv.refl_apply]
      rw [route.secondReference_origin, route.secondSignal_origin]
      simp [Q1, Q2, restrictPendantColour, pendantOldDart])
    exact before.trans (first.filteredColouringEquiv Q1)
  let eq0 :
      {colour : Fin input.val.dartCount → Fin 3 //
        ProperThreeColouring input.val colour ∧
          colour route.first.reference ≠ colour route.first.signal ∧
          Q1 colour} ≃
      {old : Fin input.val.dartCount → Fin 3 //
        ProperThreeColouring input.val old ∧
          route.oldGuardConstraint old ∧ Q old} :=
    Equiv.subtypeEquiv (Equiv.refl _) (fun colour => by
      simp only [Equiv.refl_apply]
      simp [Q1, oldGuardConstraint, and_assoc])
  exact eq3.trans (eq2.trans (eq1.trans eq0))

theorem filteredCard
    {input : PlanarPottsInput}
    (route : ThreeFaceGuardRoute input)
    (Q : (Fin input.val.dartCount → Fin 3) → Prop) :
    Nat.card {colour : Fin route.output.val.dartCount → Fin 3 //
      ProperThreeColouring route.output.val colour ∧
        Q (route.restrictColour colour)} =
    Nat.card {old : Fin input.val.dartCount → Fin 3 //
      ProperThreeColouring input.val old ∧
        route.oldGuardConstraint old ∧ Q old} :=
  Nat.card_congr (route.filteredColouringEquiv Q)

end ThreeFaceGuardRoute

end Undec.Core.Holant.Problem
