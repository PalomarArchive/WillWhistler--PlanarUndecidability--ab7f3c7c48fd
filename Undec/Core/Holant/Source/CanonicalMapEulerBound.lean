module

public import Undec.Core.Holant.Source.CanonicalMapPermutations
public import Undec.Core.Holant.Source.MapEulerBound

/-!
# Euler arithmetic for canonical shape maps

This is the one-file adapter a shape-level source theorem should import
when it needs Euler nonnegativity, parity, or genus existence.  It applies
the neutral `MapCode` theorems to the canonical closed map of a well-formed
`ShapeCode`.

No gluing, substitution, boundary reversal, or colouring theorem is
imported.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

open Undec.Core.Holant.Diagram

namespace ShapeCode

/-- The canonical closed map of every well-formed shape satisfies the
componentwise Euler inequality. -/
theorem canonicalMap_eulerCharacteristic_le_two_componentCount
    (code : ShapeCode)
    (hwellFormed : code.WellFormed) :
    (canonicalMap
        code hwellFormed).eulerCharacteristic ≤
      2 *
        ((canonicalMap
          code hwellFormed).componentCount : ℤ) :=
  MapCode.eulerCharacteristic_le_two_componentCount
    (canonicalMap code hwellFormed)
    (canonicalMap_wellFormed code hwellFormed)

/-- The canonical closed map of every well-formed shape has nonnegative
component-Euler measure. -/
theorem canonicalMap_componentEulerMeasure_nonnegative
    (code : ShapeCode)
    (hwellFormed : code.WellFormed) :
    0 ≤
      (canonicalMap
        code hwellFormed).componentEulerMeasure :=
  MapCode.componentEulerMeasure_nonnegative
    (canonicalMap code hwellFormed)
    (canonicalMap_wellFormed code hwellFormed)

/-- The canonical closed map of every well-formed shape has even
component-Euler measure. -/
theorem canonicalMap_componentEulerMeasure_even
    (code : ShapeCode)
    (hwellFormed : code.WellFormed) :
    Even
      (canonicalMap
        code hwellFormed).componentEulerMeasure :=
  MapCode.componentEulerMeasure_even
    (canonicalMap code hwellFormed)
    (canonicalMap_wellFormed code hwellFormed)

/-- Every canonical closed map of a well-formed shape has a
natural-number total genus. -/
theorem canonicalMap_exists_hasTotalGenus
    (code : ShapeCode)
    (hwellFormed : code.WellFormed) :
    ∃ totalGenus : ℕ,
      (canonicalMap
        code hwellFormed).HasTotalGenus
          totalGenus :=
  MapCode.exists_hasTotalGenus
    (canonicalMap code hwellFormed)
    (canonicalMap_wellFormed code hwellFormed)

/-- Canonical componentwise planarity is exactly zero component-Euler
measure. -/
theorem canonicalMap_isPlanar_iff_componentEulerMeasure_eq_zero
    (code : ShapeCode)
    (hwellFormed : code.WellFormed) :
    (canonicalMap code hwellFormed).IsPlanar ↔
      (canonicalMap
        code hwellFormed).componentEulerMeasure =
        0 :=
  MapCode.isPlanar_iff_componentEulerMeasure_eq_zero
    (canonicalMap code hwellFormed)
    (canonicalMap_wellFormed code hwellFormed)

end ShapeCode

end Undec.Core.Holant.Source
