module

public import Undec.Core.Holant.Problem.PlanarPottsFramedThreeGuardFilteredColour
public import Undec.Core.Holant.Problem.PlanarThreeColouringOneInThreeDiscFibreCount

/-!
# Finite correction routes built from actual planar-map operations

A chain performs one certified two-anchor/three-guard route per clause.
Its output is an official planar Potts input, and its colourings are
counted exactly by the old colourings that pass the successive physical
five-operation filters. The filters are evaluated on the canonically
extended intermediate colouring; each extension has factor one.

In particular, this does not manufacture any face-corridor certificate
for a chosen host layout. Such certificates are fields of every route.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open scoped Classical

inductive FramedGuardChain : (input : PlanarPottsInput) → Nat → Type where
  | nil (input : PlanarPottsInput) : FramedGuardChain input 0
  | cons {input : PlanarPottsInput} {count : Nat}
      (route : FramedThreeGuardRoute input)
      (tail : FramedGuardChain route.output count) :
      FramedGuardChain input (count + 1)

namespace FramedGuardChain

noncomputable def output : {input : PlanarPottsInput} →
    {count : Nat} → FramedGuardChain input count → PlanarPottsInput
  | _, _, .nil input => input
  | _, _, .cons _ tail => tail.output

/-- Each certified five-operation route adds exactly three physical
guard edges; the two frame joins retain the dart carrier. -/
theorem output_dartCount : {input : PlanarPottsInput} →
    {count : Nat} → (chain : FramedGuardChain input count) →
    chain.output.val.dartCount = input.val.dartCount + 6 * count
  | _, _, .nil _ => by simp [output]
  | _, _, .cons route tail => by
      change tail.output.val.dartCount =
        _ + 6 * (_ + 1)
      rw [tail.output_dartCount, route.output_dartCount]
      omega

/-- A colouring of the original host passes every stage exactly when
its unique proper extension through the first five physical joins
passes all later stages. This definition stores no arbitrary cell
colouring or hidden count multiplier. -/
noncomputable def accepts : {input : PlanarPottsInput} →
    {count : Nat} → (chain : FramedGuardChain input count) →
    (Fin input.val.dartCount → Fin 3) → Prop
  | _, _, .nil input, colour =>
      ProperThreeColouring input.val colour
  | _, _, .cons route tail, colour =>
      ∃ h : ProperThreeColouring _ colour ∧ route.oldConstraint colour,
        tail.accepts
          ((route.baseColouringEquiv.symm ⟨colour, h⟩).val)

theorem accepts_proper : {input : PlanarPottsInput} →
    {count : Nat} → (chain : FramedGuardChain input count) →
    (colour : Fin input.val.dartCount → Fin 3) →
    chain.accepts colour → ProperThreeColouring input.val colour
  | _, _, .nil _, _, h => h
  | _, _, .cons _ _, _, h => h.choose.1

/-- The corrected query is an actual certified planar input at every
length, including the twelve-cell length needed for the fixed
crossover. -/
theorem output_isPlane {input : PlanarPottsInput} {count : Nat}
    (chain : FramedGuardChain input count) :
    chain.output.val.IsPlane := chain.output.property

/-- Every physical corrected colouring has a unique accepted old
colouring, and every accepted old colouring extends uniquely. -/
noncomputable def colouringEquiv : {input : PlanarPottsInput} →
    {count : Nat} → (chain : FramedGuardChain input count) →
    {colour : Fin chain.output.val.dartCount → Fin 3 //
      ProperThreeColouring chain.output.val colour} ≃
    {old : Fin input.val.dartCount → Fin 3 // chain.accepts old}
  | _, _, .nil _ => Equiv.refl _
  | _, _, .cons route tail => by
      let eTail := tail.colouringEquiv
      let eProper :
          {mid : Fin route.output.val.dartCount → Fin 3 //
            tail.accepts mid} ≃
          {mid : {colour : Fin route.output.val.dartCount → Fin 3 //
              ProperThreeColouring route.output.val colour} //
            tail.accepts mid.val} := {
        toFun mid :=
          ⟨⟨mid.val, tail.accepts_proper mid.val mid.property⟩,
            mid.property⟩
        invFun mid := ⟨mid.val.val, mid.property⟩
        left_inv := by intro mid; apply Subtype.ext; rfl
        right_inv := by intro mid; apply Subtype.ext; apply Subtype.ext; rfl }
      let eRoute := route.baseColouringEquiv
      let eFilter :
          {mid : {colour : Fin route.output.val.dartCount → Fin 3 //
              ProperThreeColouring route.output.val colour} //
            tail.accepts mid.val} ≃
          {old : {colour : Fin _ → Fin 3 //
              ProperThreeColouring _ colour ∧ route.oldConstraint colour} //
            tail.accepts (eRoute.symm old).val} :=
        Equiv.subtypeEquiv eRoute (fun mid => by
          simp only [eRoute.symm_apply_apply])
      let eOld :
          {old : {colour : Fin _ → Fin 3 //
              ProperThreeColouring _ colour ∧ route.oldConstraint colour} //
            tail.accepts (eRoute.symm old).val} ≃
          {old : Fin _ → Fin 3 //
            (FramedGuardChain.cons route tail).accepts old} := {
        toFun old := ⟨old.val.val, ⟨old.val.property, old.property⟩⟩
        invFun old :=
          ⟨⟨old.val, old.property.choose⟩, old.property.choose_spec⟩
        left_inv := by intro old; apply Subtype.ext; apply Subtype.ext; rfl
        right_inv := by intro old; apply Subtype.ext; rfl }
      exact eTail.trans (eProper.trans (eFilter.trans eOld))

/-- The exact corrected count on a chain of certified planar joins.
This is a count of a concrete physical query; `accepts` records the
successive frame and guard predicates on its source colouring. -/
theorem count_output {input : PlanarPottsInput} {count : Nat}
    (chain : FramedGuardChain input count) :
    planarThreeColouringCount chain.output =
      Nat.card {old : Fin input.val.dartCount → Fin 3 //
        chain.accepts old} := by
  rw [planarThreeColouringCount_eq_card]
  exact Nat.card_congr chain.colouringEquiv

end FramedGuardChain

end Undec.Core.Holant.Problem
