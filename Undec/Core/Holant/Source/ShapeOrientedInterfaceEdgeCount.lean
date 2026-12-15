module

public import Undec.Core.Holant.Diagram.CodeOrientedSubstitution
public import Undec.Core.Holant.Source.PairingParity
public import Undec.Core.Holant.Source.ShapeOrientedInterfaceSuppression

/-!
# Edge count after complete oriented interface suppression

This file proves only the scalar edge equation needed by the abstract
full-interface suppression theorem:

```text
edges(output) + interfaceArity
  = edges(host) + edges(gadget).
```

The proof uses the exact substituted flag count, parity of every
well-formed pairing carrier, and the already constructed injection of all
`2 * interfaceArity` displayed darts into the ambient flag carrier.

No rotation, face, component, Euler, genus, or planarity correspondence is
proved here.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

open Undec.Core.Holant.Diagram

namespace ShapeCode

/-- The displayed interface injection proves that the ambient host/gadget
carrier contains at least twice the interface arity. -/
theorem two_mul_interfaceArity_le_flagCount_add
    (host : ShapeCode)
    (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode)
    (hgadget : gadget.WellFormed)
    (hinterface :
      gadget.boundaryCount =
        host.arity removed) :
    2 * host.arity removed ≤
      host.flagCount + gadget.flagCount := by
  have hcard :=
    Fintype.card_le_of_injective
      (orientedInterfacePairEmbedding
        host hhost removed gadget hgadget
        hinterface)
      (orientedInterfacePairEmbedding
        host hhost removed gadget hgadget
        hinterface).injective
  simp [Fintype.card_sum] at hcard
  omega

/-- Reversed-boundary substitution removes exactly one edge per interface
pair. -/
theorem substituteReversedBoundary_edgeCount_add_interfaceArity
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
          hinterface)).edgeCount +
        host.arity removed =
      (canonicalMap host hhost).edgeCount +
        (canonicalMap gadget hgadget).edgeCount := by
  have hbound :=
    two_mul_interfaceArity_le_flagCount_add
      host hhost removed gadget hgadget
      hinterface
  rcases flagCount_even host hhost with
    ⟨hostEdges, hhostFlags⟩
  rcases flagCount_even gadget hgadget with
    ⟨gadgetEdges, hgadgetFlags⟩
  change
    ((host.substituteReversedBoundary
        hhost removed gadget hgadget
        hinterface).flagCount / 2) +
        host.arity removed =
      host.flagCount / 2 +
        gadget.flagCount / 2
  rw [
    host.substituteReversedBoundary_flagCount
      hhost removed gadget hgadget
      hinterface
  ]
  omega

end ShapeCode

end Undec.Core.Holant.Source
