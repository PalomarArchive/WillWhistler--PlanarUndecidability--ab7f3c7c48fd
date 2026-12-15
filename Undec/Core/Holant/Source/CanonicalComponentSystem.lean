module

public import Undec.Core.Holant.Source.CanonicalMapPermutations
public import Undec.Core.Holant.Source.MapGeneratedComponents

/-!
# Component generators of a canonical shape map

This module is the narrow adapter between canonical ordered shapes and the
neutral two-permutation component kernel.  It exposes the two generators
and identifies the proof-side quotient count with the executable map count.

No gluing, deletion, boundary reversal, face surgery, Euler characteristic,
genus, or substitution result is imported or stated here.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

open Undec.Core.Holant.Diagram

namespace ShapeCode

/-- The two permutations generating components of a shape's canonical
map. -/
noncomputable def canonicalComponentSystem
    (code : ShapeCode)
    (hwellFormed : code.WellFormed) :
    PermutationSystem (Fin code.flagCount) :=
  (canonicalMap code hwellFormed).componentPermutationSystem
    (canonicalMap_wellFormed code hwellFormed)

/-- The left component generator is canonical vertex rotation. -/
@[simp]
theorem canonicalComponentSystem_left
    (code : ShapeCode)
    (hwellFormed : code.WellFormed) :
    (canonicalComponentSystem
      code hwellFormed).left =
      canonicalRotation code hwellFormed := by
  apply Equiv.ext
  intro flag
  rfl

/-- The right component generator is structural edge pairing. -/
@[simp]
theorem canonicalComponentSystem_right
    (code : ShapeCode)
    (hwellFormed : code.WellFormed) :
    (canonicalComponentSystem
      code hwellFormed).right =
      HalfEdge.pairingPermutation
        (code.structuralDiagram hwellFormed) := by
  apply Equiv.ext
  intro flag
  rfl

/-- The canonical component system has exactly the canonical map's
executable component count. -/
theorem canonicalComponentSystem_componentCount
    (code : ShapeCode)
    (hwellFormed : code.WellFormed) :
    (canonicalComponentSystem
      code hwellFormed).componentCount =
      (canonicalMap
        code hwellFormed).componentCount :=
  MapCode.componentPermutationSystem_componentCount
    (canonicalMap code hwellFormed)
    (canonicalMap_wellFormed code hwellFormed)

end ShapeCode

end Undec.Core.Holant.Source
