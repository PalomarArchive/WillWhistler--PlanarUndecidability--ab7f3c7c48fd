module

public import Undec.Core.Holant.Problem.PlanarPottsPartialBoundarySupport
public import Undec.Core.Holant.Source.GeneratedComponentProductOrbit

/-!
# Selected Potts components as partial-pairing components

The Fortuin–Kasteleyn selected-edge quotient uses one representative
dart per edge. The boundary permutation uses both darts. Their
generated component relations are the same, because an edge step can
be traversed in either direction inside an equivalence closure.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open Undec.Core.Holant.Source.Permutation

/-- The vertex rotation together with the restricted edge pairing. -/
noncomputable def planarPottsPartialSystem
    (input : PlanarPottsInput)
    (selected : Finset (Fin input.val.dartCount)) :
    PermutationSystem (Fin input.val.dartCount) :=
  eulerComponentSystem
    (input.val.rotationPermutation input.property.1)
    (planarPottsPartialPairing input.val input.property.1 selected)

/-- The selected-edge quotient and the partial-pairing component
quotient have the same relation on source darts. -/
theorem pottsSubsetSetoid_iff_partialSystemConnected
    (input : PlanarPottsInput)
    (selected : Finset (Fin input.val.dartCount))
    (first second : Fin input.val.dartCount) :
    (pottsSubsetSetoid input selected).r first second ↔
      (planarPottsPartialSystem input selected).Connected first second := by
  let code := input.val
  let hwell := input.property.1
  let system := planarPottsPartialSystem input selected
  constructor
  · intro h
    apply eqvGen_map_of_rel id
      (sourceRelation := pottsSubsetStep input selected)
      (targetRelation := system.Step)
    · intro a b hstep
      rcases hstep with hrotation | ⟨hselected, hpair⟩
      · apply Relation.EqvGen.rel _ _
        left
        change code.rotation a = b
        exact hrotation.symm
      · have hselectedDart :
            a ∈ planarPottsSelectedDarts code selected :=
          Finset.mem_union.mpr (Or.inl hselected)
        apply Relation.EqvGen.rel _ _
        right
        change planarPottsPartialPairing code hwell selected a = b
        change (if a ∈ planarPottsSelectedDarts code selected
          then code.pairing a else a) = b
        simpa only [ite_eq_left hselectedDart] using hpair.symm
    · exact h
  · intro h
    apply eqvGen_map_of_rel id
      (sourceRelation := system.Step)
      (targetRelation := pottsSubsetStep input selected)
    · intro a b hstep
      rcases hstep with hrotation | hpair
      · apply Relation.EqvGen.rel _ _
        left
        change b = code.rotation a
        exact hrotation.symm
      · have hpart :
            planarPottsPartialPairing code hwell selected a = b := hpair
        by_cases hselectedDart :
            a ∈ planarPottsSelectedDarts code selected
        · have hmate : code.pairing a = b := by
            change (if a ∈ planarPottsSelectedDarts code selected
              then code.pairing a else a) = b at hpart
            simpa only [ite_eq_left hselectedDart] using hpart
          rcases (mem_planarPottsSelectedDarts_iff
            code hwell selected a).mp hselectedDart with
            ha | hpa
          · exact Relation.EqvGen.rel _ _
              (Or.inr ⟨ha, hmate.symm⟩)
          · have hreverse :
                (pottsSubsetSetoid input selected).r
                  (code.pairing a) a :=
              Relation.EqvGen.rel _ _
                (Or.inr ⟨hpa, (hwell.2.1 a).symm⟩)
            have hforward :
                (pottsSubsetSetoid input selected).r
                  a (code.pairing a) :=
              Relation.EqvGen.symm _ _ hreverse
            change Relation.EqvGen (pottsSubsetStep input selected)
              a (code.pairing a) at hforward
            simpa only [hmate, id_eq] using hforward
        · have hfix : a = b := by
            change (if a ∈ planarPottsSelectedDarts code selected
              then code.pairing a else a) = b at hpart
            simpa only [ite_eq_right hselectedDart] using hpart
          rw [← hfix]
          exact Relation.EqvGen.refl _
    · exact h

/-- Selected-edge components are exactly generated components of the
partial boundary pairing. -/
theorem planarPottsSubsetComponentCount_eq_partialSystem
    (input : PlanarPottsInput)
    (selected : Finset (Fin input.val.dartCount)) :
    planarPottsSubsetComponentCount input selected =
      (planarPottsPartialSystem input selected).componentCount := by
  classical
  let e : Quotient (pottsSubsetSetoid input selected) ≃
      (planarPottsPartialSystem input selected).ComponentQuotient :=
    Quotient.congr (Equiv.refl _) (fun first second =>
      pottsSubsetSetoid_iff_partialSystemConnected
        input selected first second)
  unfold planarPottsSubsetComponentCount PermutationSystem.componentCount
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_congr e

end Undec.Core.Holant.Problem
