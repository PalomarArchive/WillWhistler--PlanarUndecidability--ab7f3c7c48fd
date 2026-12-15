module

public import Undec.Core.Holant.Source.CanonicalMapEulerBound
public import Undec.Core.Holant.Source.ShapeOrientedInterfaceCorrespondence
public import Undec.Core.Holant.Source.ShapeOrientedInterfaceRotation

/-!
# Component-Euler subadditivity for oriented substitution

The explicit survivor/output system isomorphism discharges the final
hypothesis of the abstract suppression inequality.  This module exposes
the resulting unconditional geometric theorem:

```text
measure(host ∘ gadget) ≤ measure(host) + measure(gadget).
```

For planar inputs both right-hand measures are zero.  Independent
nonnegativity of the output measure then forces equality to zero, yielding
planarity of reversed-boundary substitution.

This file is a deliberately small corollary root.  It contains no tensor
semantics, source predicates, complexity classes, certificates, or
dichotomy statement.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

open Undec.Core.Holant.Diagram

namespace ShapeCode

/-- Canonical reversed-boundary substitution has component-Euler measure
at most the sum of the two input measures. -/
theorem substituteReversedBoundary_componentEulerMeasure_le
    (host : ShapeCode)
    (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode)
    (hgadget : gadget.WellFormed)
    (hinterface :
      gadget.boundaryCount =
        host.arity removed) :
    (canonicalMap
        (host.substituteReversedBoundary
          hhost removed gadget hgadget
          hinterface)
        (host.substituteReversedBoundary_wellFormed
          hhost removed gadget hgadget
          hinterface)).componentEulerMeasure ≤
      (canonicalMap host hhost).componentEulerMeasure +
        (canonicalMap
          gadget hgadget).componentEulerMeasure :=
  substituteReversedBoundary_componentEulerMeasure_le_of_correspondence
    host hhost removed gadget hgadget
    hinterface
    (orientedInterfaceSuppressionCorrespondence
      host hhost removed gadget hgadget
      hinterface)

/-- Reversed-boundary substitution preserves componentwise planarity. -/
theorem substituteReversedBoundary_isPlanar
    (host : ShapeCode)
    (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode)
    (hgadget : gadget.WellFormed)
    (hinterface :
      gadget.boundaryCount =
        host.arity removed)
    (hhostPlanar :
      (canonicalMap
        host hhost).IsPlanar)
    (hgadgetPlanar :
      (canonicalMap
        gadget hgadget).IsPlanar) :
    (canonicalMap
        (host.substituteReversedBoundary
          hhost removed gadget hgadget
          hinterface)
        (host.substituteReversedBoundary_wellFormed
          hhost removed gadget hgadget
          hinterface)).IsPlanar := by
  let output :=
    host.substituteReversedBoundary
      hhost removed gadget hgadget
      hinterface
  let houtput :
      output.WellFormed :=
    host.substituteReversedBoundary_wellFormed
      hhost removed gadget hgadget
      hinterface
  have hhostMeasure :=
    (canonicalMap_isPlanar_iff_componentEulerMeasure_eq_zero
      host hhost).mp hhostPlanar
  have hgadgetMeasure :=
    (canonicalMap_isPlanar_iff_componentEulerMeasure_eq_zero
      gadget hgadget).mp hgadgetPlanar
  have hupper :=
    substituteReversedBoundary_componentEulerMeasure_le
      host hhost removed gadget hgadget
      hinterface
  have hlower :=
    canonicalMap_componentEulerMeasure_nonnegative
      output houtput
  have hzero :
      (canonicalMap
        output houtput).componentEulerMeasure =
          0 := by
    change
      (canonicalMap output houtput).componentEulerMeasure ≤
          (canonicalMap host hhost).componentEulerMeasure +
            (canonicalMap
              gadget hgadget).componentEulerMeasure
        at hupper
    rw [hhostMeasure, hgadgetMeasure] at hupper
    omega
  exact
    (canonicalMap_isPlanar_iff_componentEulerMeasure_eq_zero
      output houtput).mpr hzero

end ShapeCode

end Undec.Core.Holant.Source
