module

public import Undec.Core.Holant.Problem.PlanarPottsTwoCornerEdgeInput

/-!
# Three guarded edges routed through certified faces

This is a conditional geometric interface for attaching three physical
reference guards after a clause disc has been inserted. Each guard is
an actual edge between two old vertices, and its own same-face
certificate is checked against the map produced by the previous
guard. A host layout must supply these certificates and identify the
reference-copy and signal vertices. The construction itself assumes
no global embedding theorem for arbitrary incidence maps.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open scoped Classical

/-- One physical inequality edge with the precise planar face resource. -/
structure FaceGuardStep (input : PlanarPottsInput) where
  reference : Fin input.val.dartCount
  signal : Fin input.val.dartCount
  distinct : reference ≠ signal
  sameFace : (input.val.facePermutation input.property.1).SameCycle
    (input.val.rotation reference) (input.val.rotation signal)

namespace FaceGuardStep

def output {input : PlanarPottsInput}
    (step : FaceGuardStep input) : PlanarPottsInput :=
  twoCornerPlanarPottsInput input step.reference step.signal
    step.distinct step.sameFace

@[simp] theorem output_dartCount {input : PlanarPottsInput}
    (step : FaceGuardStep input) :
    step.output.val.dartCount = input.val.dartCount + 2 := rfl

/-- The new physical edge has exactly the reference-signal inequality
as its only new colouring constraint. -/
theorem count_output {input : PlanarPottsInput}
    (step : FaceGuardStep input) :
    planarThreeColouringCount step.output =
      ∑ old : Fin input.val.dartCount → Fin 3,
        if ProperThreeColouring input.val old ∧
            old step.reference ≠ old step.signal then 1 else 0 :=
  planarThreeColouringCount_twoCorner input step.reference step.signal
    step.distinct step.sameFace

/-- Even with an additional predicate on the old colouring, the new
edge introduces no extension multiplicity. -/
noncomputable def filteredColouringEquiv
    {input : PlanarPottsInput} (step : FaceGuardStep input)
    (Q : (Fin input.val.dartCount → Fin 3) → Prop) :
    {colour : Fin step.output.val.dartCount → Fin 3 //
      ProperThreeColouring step.output.val colour ∧
        Q (restrictPendantColour input.val colour)} ≃
    {old : Fin input.val.dartCount → Fin 3 //
      ProperThreeColouring input.val old ∧
        old step.reference ≠ old step.signal ∧ Q old} := by
  let e := twoCornerEdgeProperColouringEquiv input.val input.property.1
    step.reference step.signal step.distinct
  refine {
    toFun := fun coloured =>
      let old := e ⟨coloured.val, coloured.property.1⟩
      ⟨old.val, old.property.1, old.property.2, coloured.property.2⟩
    invFun := fun old =>
      let new := e.symm ⟨old.val, ⟨old.property.1, old.property.2.1⟩⟩
      ⟨new.val, new.property, ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · have h := e.apply_symm_apply
      ⟨old.val, ⟨old.property.1, old.property.2.1⟩⟩
    have hval := congrArg Subtype.val h
    change restrictPendantColour input.val new.val = old.val at hval
    rw [hval]
    exact old.property.2.2
  · intro coloured
    apply Subtype.ext
    change (e.symm (e ⟨coloured.val, coloured.property.1⟩)).val =
      coloured.val
    exact congrArg Subtype.val
      (e.symm_apply_apply ⟨coloured.val, coloured.property.1⟩)
  · intro old
    apply Subtype.ext
    change (e (e.symm
      ⟨old.val, ⟨old.property.1, old.property.2.1⟩⟩)).val = old.val
    exact congrArg Subtype.val
      (e.apply_symm_apply
        ⟨old.val, ⟨old.property.1, old.property.2.1⟩⟩)

theorem filteredCard {input : PlanarPottsInput}
    (step : FaceGuardStep input)
    (Q : (Fin input.val.dartCount → Fin 3) → Prop) :
    Nat.card {colour : Fin step.output.val.dartCount → Fin 3 //
      ProperThreeColouring step.output.val colour ∧
        Q (restrictPendantColour input.val colour)} =
    Nat.card {old : Fin input.val.dartCount → Fin 3 //
      ProperThreeColouring input.val old ∧
        old step.reference ≠ old step.signal ∧ Q old} :=
  Nat.card_congr (step.filteredColouringEquiv Q)

end FaceGuardStep

/-- A route for three physical guards. Later stages may use different
faces, while all six endpoints are certified old darts of the initial
map. This is the resource expected from a reference-copy corridor. -/
structure ThreeFaceGuardRoute (input : PlanarPottsInput) where
  first : FaceGuardStep input
  secondReference : Fin input.val.dartCount
  secondSignal : Fin input.val.dartCount
  second : FaceGuardStep first.output
  secondReference_origin :
    second.reference = Fin.castAdd 2 secondReference
  secondSignal_origin :
    second.signal = Fin.castAdd 2 secondSignal
  thirdReference : Fin input.val.dartCount
  thirdSignal : Fin input.val.dartCount
  third : FaceGuardStep second.output
  thirdReference_origin :
    third.reference =
      Fin.castAdd 2 (Fin.castAdd 2 thirdReference)
  thirdSignal_origin :
    third.signal =
      Fin.castAdd 2 (Fin.castAdd 2 thirdSignal)

namespace ThreeFaceGuardRoute

/-- The three reference-copy corners on the initial map. -/
def referenceOld {input : PlanarPottsInput}
    (route : ThreeFaceGuardRoute input) : Fin 3 → Fin input.val.dartCount :=
  ![route.first.reference, route.secondReference, route.thirdReference]

/-- The three clause-signal corners on the initial map. -/
def signalOld {input : PlanarPottsInput}
    (route : ThreeFaceGuardRoute input) : Fin 3 → Fin input.val.dartCount :=
  ![route.first.signal, route.secondSignal, route.thirdSignal]

theorem guards_iff_forall {input : PlanarPottsInput}
    (route : ThreeFaceGuardRoute input)
    (old : Fin input.val.dartCount → Fin 3) :
    (old route.first.reference ≠ old route.first.signal ∧
      old route.secondReference ≠ old route.secondSignal ∧
      old route.thirdReference ≠ old route.thirdSignal) ↔
      ∀ port : Fin 3,
        old (route.referenceOld port) ≠
          old (route.signalOld port) := by
  simp only [referenceOld, signalOld]
  constructor
  · rintro ⟨h0, h1, h2⟩ port
    fin_cases port <;> assumption
  · intro h
    exact ⟨h 0, h 1, h 2⟩

def output {input : PlanarPottsInput}
    (route : ThreeFaceGuardRoute input) : PlanarPottsInput :=
  route.third.output

@[simp] theorem output_dartCount {input : PlanarPottsInput}
    (route : ThreeFaceGuardRoute input) :
    route.output.val.dartCount = input.val.dartCount + 6 := by
  change ((input.val.dartCount + 2) + 2) + 2 = _
  omega

private def remainingThird
    {input : PlanarPottsInput} (route : ThreeFaceGuardRoute input)
    (colour : Fin route.first.output.val.dartCount → Fin 3) : Prop :=
  colour (Fin.castAdd 2 route.thirdReference) ≠
    colour (Fin.castAdd 2 route.thirdSignal)

private def remainingSecondThird
    {input : PlanarPottsInput} (route : ThreeFaceGuardRoute input)
    (colour : Fin input.val.dartCount → Fin 3) : Prop :=
  colour route.secondReference ≠ colour route.secondSignal ∧
    colour route.thirdReference ≠ colour route.thirdSignal

private theorem third_filter_iff
    {input : PlanarPottsInput} (route : ThreeFaceGuardRoute input)
    (colour : Fin route.second.output.val.dartCount → Fin 3) :
    (colour route.third.reference ≠ colour route.third.signal) ↔
      route.remainingThird
        (restrictPendantColour route.first.output.val colour) := by
  rw [route.thirdReference_origin, route.thirdSignal_origin]
  rfl

private theorem first_two_filters_iff
    {input : PlanarPottsInput} (route : ThreeFaceGuardRoute input)
    (colour : Fin route.first.output.val.dartCount → Fin 3) :
    (colour route.second.reference ≠ colour route.second.signal ∧
      route.remainingThird colour) ↔
      route.remainingSecondThird
        (restrictPendantColour input.val colour) := by
  rw [route.secondReference_origin, route.secondSignal_origin]
  rfl

/-- All three physical guard edges give precisely three old-dart
inequalities, with no colouring multiplicity. This counts every
proper colouring of the final certified plane map. -/
theorem count_output
    {input : PlanarPottsInput} (route : ThreeFaceGuardRoute input) :
    planarThreeColouringCount route.output =
      Nat.card {old : Fin input.val.dartCount → Fin 3 //
        ProperThreeColouring input.val old ∧
          old route.first.reference ≠ old route.first.signal ∧
          old route.secondReference ≠ old route.secondSignal ∧
          old route.thirdReference ≠ old route.thirdSignal} := by
  classical
  have hcount : planarThreeColouringCount route.output =
      Nat.card {colour : Fin route.output.val.dartCount → Fin 3 //
        ProperThreeColouring route.output.val colour} := by
    rw [Nat.card_eq_fintype_card]
    simp [planarThreeColouringCount, Fintype.card_subtype]
  rw [hcount]
  calc
    Nat.card {colour : Fin route.output.val.dartCount → Fin 3 //
        ProperThreeColouring route.output.val colour} =
      Nat.card {colour : Fin route.second.output.val.dartCount → Fin 3 //
        ProperThreeColouring route.second.output.val colour ∧
          colour route.third.reference ≠ colour route.third.signal} := by
        exact Nat.card_congr
          (twoCornerEdgeProperColouringEquiv
            route.second.output.val route.second.output.property.1
            route.third.reference route.third.signal route.third.distinct)
    _ = Nat.card {colour : Fin route.second.output.val.dartCount → Fin 3 //
        ProperThreeColouring route.second.output.val colour ∧
          route.remainingThird
            (restrictPendantColour route.first.output.val colour)} := by
        apply Nat.card_congr
        exact Equiv.subtypeEquiv (Equiv.refl _)
          (fun colour => and_congr_right fun _ =>
            route.third_filter_iff colour)
    _ = Nat.card {colour : Fin route.first.output.val.dartCount → Fin 3 //
        ProperThreeColouring route.first.output.val colour ∧
          colour route.second.reference ≠ colour route.second.signal ∧
          route.remainingThird colour} :=
        route.second.filteredCard route.remainingThird
    _ = Nat.card {colour : Fin route.first.output.val.dartCount → Fin 3 //
        ProperThreeColouring route.first.output.val colour ∧
          route.remainingSecondThird
            (restrictPendantColour input.val colour)} := by
        apply Nat.card_congr
        exact Equiv.subtypeEquiv (Equiv.refl _)
          (fun colour => and_congr_right fun _ =>
            route.first_two_filters_iff colour)
    _ = _ := route.first.filteredCard route.remainingSecondThird

end ThreeFaceGuardRoute

end Undec.Core.Holant.Problem
