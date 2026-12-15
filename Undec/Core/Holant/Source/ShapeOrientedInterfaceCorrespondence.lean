module

public import Undec.Core.Holant.Source.GeneratedComponentEulerIsomorphism
public import Undec.Core.Holant.Source.ShapeOrientedInterfaceEdgeCount

/-!
# Correspondence target for the complete oriented interface

This module names the one geometric identification still separating the
carrier-changing interface-suppression proof from the canonical
reversed-boundary substitution output.

`OrientedInterfaceSuppressionCorrespondence` contains exactly one datum:
an isomorphism of two-permutation systems between

* the final survivor system obtained by suppressing every displayed
  interface pair; and
* the canonical component system of the substituted output shape.

Given that datum, this file proves the final component-Euler
subadditivity inequality.  The certificate is not constructed here.
Consequently the theorem ending in `_of_correspondence` is conditional,
not yet the unconditional substitution theorem.

Keeping this boundary in its own file makes the outstanding proof
auditable: it can only consist of a point equivalence and the two
generator-commutation laws required by `PermutationSystem.Isomorphism`.
There is no colouring, tensor evaluation, source predicate, genus
classifier, or dichotomy statement here.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

open Undec.Core.Holant.Diagram

namespace ShapeCode

/-- The canonical component system which the iterated survivor system
must be identified with. -/
noncomputable def orientedSubstitutionOutputSystem
    (host : ShapeCode)
    (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode)
    (hgadget : gadget.WellFormed)
    (hinterface :
      gadget.boundaryCount =
        host.arity removed) :
    PermutationSystem
      (Fin
        (host.substituteReversedBoundary
          hhost removed gadget hgadget
          hinterface).flagCount) :=
  canonicalComponentSystem
    (host.substituteReversedBoundary
      hhost removed gadget hgadget
      hinterface)
    (host.substituteReversedBoundary_wellFormed
      hhost removed gadget hgadget
      hinterface)

/-- The exact proof object required to identify the final suppression
carrier and both of its permutations with the canonical output system. -/
structure OrientedInterfaceSuppressionCorrespondence
    (host : ShapeCode)
    (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode)
    (hgadget : gadget.WellFormed)
    (hinterface :
      gadget.boundaryCount =
        host.arity removed) where
  systemIsomorphism :
    PermutationSystem.Isomorphism
      (orientedInterfaceSuppressionResult
        host hhost removed gadget hgadget
        hinterface).system
      (orientedSubstitutionOutputSystem
        host hhost removed gadget hgadget
        hinterface)

namespace OrientedInterfaceSuppressionCorrespondence

/-- A complete survivor/output correspondence identifies the two neutral
Euler potentials. -/
theorem eulerPotential_eq
    {host : ShapeCode}
    {hhost : host.WellFormed}
    {removed : Fin host.vertexCount}
    {gadget : ShapeCode}
    {hgadget : gadget.WellFormed}
    {hinterface :
      gadget.boundaryCount =
        host.arity removed}
    (correspondence :
      OrientedInterfaceSuppressionCorrespondence
        host hhost removed gadget hgadget
        hinterface) :
    (orientedInterfaceSuppressionResult
        host hhost removed gadget hgadget
        hinterface).eulerPotential =
      (orientedSubstitutionOutputSystem
        host hhost removed gadget hgadget
        hinterface).eulerPotential :=
  correspondence.systemIsomorphism.eulerPotential_eq

end OrientedInterfaceSuppressionCorrespondence

/-- Once the explicit survivor/output correspondence is supplied, the
canonical reversed-boundary substitution has component-Euler measure at
most the sum of the two input measures. -/
theorem
    substituteReversedBoundary_componentEulerMeasure_le_of_correspondence
    (host : ShapeCode)
    (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode)
    (hgadget : gadget.WellFormed)
    (hinterface :
      gadget.boundaryCount =
        host.arity removed)
    (correspondence :
      OrientedInterfaceSuppressionCorrespondence
        host hhost removed gadget hgadget
        hinterface) :
    (canonicalMap
        (host.substituteReversedBoundary
          hhost removed gadget hgadget
          hinterface)
        (host.substituteReversedBoundary_wellFormed
          hhost removed gadget hgadget
          hinterface)).componentEulerMeasure ≤
      (canonicalMap host hhost).componentEulerMeasure +
        (canonicalMap
          gadget hgadget).componentEulerMeasure := by
  let output :=
    host.substituteReversedBoundary
      hhost removed gadget hgadget
      hinterface
  let houtput :
      output.WellFormed :=
    host.substituteReversedBoundary_wellFormed
      hhost removed gadget hgadget
      hinterface
  have hmeasure :=
    MapCode.componentEulerMeasure_eq_eulerPotential_add_edgeCount
      (canonicalMap output houtput)
      (canonicalMap_wellFormed output houtput)
  have hpotential :=
    correspondence.eulerPotential_eq
  have hedge :=
    substituteReversedBoundary_edgeCount_add_interfaceArity
      host hhost removed gadget hgadget
      hinterface
  have hsuppression :=
    orientedInterfaceSuppressionResult_eulerMeasure_le
      host hhost removed gadget hgadget
      hinterface
      (canonicalMap output houtput).edgeCount
      hedge
  change
    (canonicalMap output houtput).componentEulerMeasure ≤
      (canonicalMap host hhost).componentEulerMeasure +
        (canonicalMap
          gadget hgadget).componentEulerMeasure
  rw [hmeasure]
  change
    (orientedSubstitutionOutputSystem
        host hhost removed gadget hgadget
        hinterface).eulerPotential +
        (canonicalMap output houtput).edgeCount ≤
      (canonicalMap host hhost).componentEulerMeasure +
        (canonicalMap
          gadget hgadget).componentEulerMeasure
  rw [← hpotential]
  exact hsuppression

end ShapeCode

end Undec.Core.Holant.Source
