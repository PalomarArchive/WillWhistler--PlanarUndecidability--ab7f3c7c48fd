module

public import Undec.Core.Holant.Diagram.Code
public import Undec.Core.Holant.Source.CombinatorialMap
public import Undec.Core.Holant.Source.FinitePairing

/-!
# Parity of well-formed flag and dart carriers

The carrier of every well-formed edge pairing has even size.  This file is
the small adapter from the neutral finite-involution theorem to the two
table formats that use pairing data in Undec.Core.Holant.

No rotation, orbit count, connectivity, Euler characteristic, or
planarity theorem is used here.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

open Undec.Core.Holant.Diagram

namespace MapCode

/-- A well-formed closed map has an even number of darts. -/
theorem dartCount_even
    (code : MapCode)
    (hwellFormed : code.WellFormed) :
    Even code.dartCount := by
  have hcard :=
    FinitePairing.even_card_of_involutive_fixedPointFree
      code.pairing
      hwellFormed.2.1
      hwellFormed.2.2
  simpa using hcard

end MapCode

namespace ShapeCode

/-- A well-formed shape has an even number of flags. -/
theorem flagCount_even
    (code : ShapeCode)
    (hwellFormed : code.WellFormed) :
    Even code.flagCount := by
  have hcard :=
    FinitePairing.even_card_of_involutive_fixedPointFree
      code.pairing
      hwellFormed.pairing_involutive
      hwellFormed.pairing_fixedPointFree
  simpa using hcard

end ShapeCode

end Undec.Core.Holant.Source
