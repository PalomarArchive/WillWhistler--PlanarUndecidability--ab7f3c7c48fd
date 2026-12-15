module

public import Undec.Core.Holant.Problem.PlanarPottsRadialChosenCompactDartCarrier
public import Undec.Core.Holant.Problem.PlanarPottsSubsetComponents

/-!
# Selected compact-map components from the typed physical graph

The numeric compact map has vertices presented as rotation orbits of
darts. The typed selected graph presents the same vertices as tile
slots and joined leaf sites. This quotient theorem exposes exactly
the two edge-incidence obligations needed to compare a particular
selected compact dart set with a particular tile phase function.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open scoped Classical

private theorem radialChosenCompactRotationConnected
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (selected : Finset (Fin
      (radialSourceJoinedMap source.val source.property.1 k hk).dartCount))
    (first second : Fin
      (radialSourceJoinedMap source.val source.property.1 k hk).dartCount)
    (hsame : ((radialSourceJoinedMap source.val source.property.1 k hk).rotationPermutation
      (radialSourceJoinedMap_wellFormed source.val source.property.1 k hk)).SameCycle
        first second) :
    Relation.EqvGen
      (pottsSubsetStep (radialE5CompactInput source k hk) selected)
      first second := by
  let rotation :=
    (radialSourceJoinedMap source.val source.property.1 k hk).rotationPermutation
      (radialSourceJoinedMap_wellFormed source.val source.property.1 k hk)
  have hwalk := (Permutation.eqvGen_orbitStep_iff_sameCycle
    rotation first second).mpr hsame
  exact Permutation.eqvGen_map_of_rel id
    (fun a b (hstep : Permutation.OrbitStep rotation a b) =>
      Relation.EqvGen.rel _ _ (Or.inl (by
        simpa [Permutation.OrbitStep, rotation,
          radialE5CompactInput] using hstep.symm))) hwalk

private theorem radialChosenCompactSelectedStep_forward
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (selected : Finset (Fin
      (radialSourceJoinedMap source.val source.property.1 k hk).dartCount))
    (phase : RadialEdgeRepresentative source.val → Bool)
    (hpair : ∀ dart ∈ selected,
      Relation.EqvGen
        (radialChosenLeafStep source.val source.property.1 k hk phase)
        (radialChosenCompactDartClass source.val source.property.1 k hk dart)
        (radialChosenCompactDartClass source.val source.property.1 k hk
          ((radialSourceJoinedMap source.val source.property.1 k hk).pairing dart)))
    (first second : Fin
      (radialSourceJoinedMap source.val source.property.1 k hk).dartCount)
    (hstep : pottsSubsetStep (radialE5CompactInput source k hk)
      selected first second) :
    Relation.EqvGen
      (radialChosenLeafStep source.val source.property.1 k hk phase)
      (radialChosenCompactDartClass source.val source.property.1 k hk first)
      (radialChosenCompactDartClass source.val source.property.1 k hk second) := by
  rcases hstep with hrotation | ⟨hselected, hpairEq⟩
  · subst second
    change Relation.EqvGen
      (radialChosenLeafStep source.val source.property.1 k hk phase)
      (radialChosenCompactDartClass source.val source.property.1 k hk first)
      (radialChosenCompactDartClass source.val source.property.1 k hk
        ((radialSourceJoinedMap source.val source.property.1 k hk).rotation first))
    rw [radialChosenCompactDartClass_rotation]
    exact Relation.EqvGen.refl _
  · subst second
    exact hpair first hselected

private theorem radialChosenCompactSelectedFibre
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (selected : Finset (Fin
      (radialSourceJoinedMap source.val source.property.1 k hk).dartCount))
    (first second : Fin
      (radialSourceJoinedMap source.val source.property.1 k hk).dartCount)
    (heq : radialChosenCompactDartClass
      source.val source.property.1 k hk first =
        radialChosenCompactDartClass
          source.val source.property.1 k hk second) :
    Relation.EqvGen
      (pottsSubsetStep (radialE5CompactInput source k hk) selected)
      first second := by
  exact radialChosenCompactRotationConnected source k hk selected first second
    (radialChosenCompactDartClass_fibre_sameCycle
      source.val source.property.1 k hk first second heq)

/-- A selected compact dart set has the typed leaf-vertex components
when selected physical paired edges respect the typed steps and every
typed step is witnessed by a selected physical edge path. The two
incidence hypotheses are local and can be checked edge by edge. -/
noncomputable def radialChosenCompactSelectedComponentEquiv
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (selected : Finset (Fin
      (radialSourceJoinedMap source.val source.property.1 k hk).dartCount))
    (phase : RadialEdgeRepresentative source.val → Bool)
    (hpair : ∀ dart ∈ selected,
      Relation.EqvGen
        (radialChosenLeafStep source.val source.property.1 k hk phase)
        (radialChosenCompactDartClass source.val source.property.1 k hk dart)
        (radialChosenCompactDartClass source.val source.property.1 k hk
          ((radialSourceJoinedMap source.val source.property.1 k hk).pairing dart)))
    (hlift : ∀ first second,
      radialChosenLeafStep source.val source.property.1 k hk phase
        first second →
      ∃ a b : Fin
        (radialSourceJoinedMap source.val source.property.1 k hk).dartCount,
        radialChosenCompactDartClass source.val source.property.1 k hk a = first ∧
        radialChosenCompactDartClass source.val source.property.1 k hk b = second ∧
        Relation.EqvGen
          (pottsSubsetStep (radialE5CompactInput source k hk) selected) a b) :
    Quotient (pottsSubsetSetoid (radialE5CompactInput source k hk) selected) ≃
      FiniteRelation.ClosureQuotient
        (radialChosenLeafStep source.val source.property.1 k hk phase) := by
  exact FiniteRelation.closureQuotientEquivOfSurjective
    (pottsSubsetStep (radialE5CompactInput source k hk) selected)
    (radialChosenLeafStep source.val source.property.1 k hk phase)
    (radialChosenCompactDartClass source.val source.property.1 k hk)
    (radialChosenCompactDartClass_surjective source.val source.property.1 k hk)
    (by exact radialChosenCompactSelectedStep_forward source k hk selected phase hpair)
    hlift
    (by exact radialChosenCompactSelectedFibre source k hk selected)

end Undec.Core.Holant.Problem
