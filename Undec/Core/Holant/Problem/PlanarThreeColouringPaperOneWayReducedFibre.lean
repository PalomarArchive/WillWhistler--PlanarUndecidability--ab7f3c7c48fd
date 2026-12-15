module

public import Undec.Core.Holant.Problem.PlanarThreeColouringTwoWayConverterPhysicalFibre

/-!
# The middle signal of Barbanchon's sector-propagating converter

Figure 14 composes two physical two-way converters. Three exclusive
crossings copy the ordered reference pair across the signal line and
force the first signal away from gray and the middle signal away from
black. After their unique internal colourings are removed, only the
middle signal colour remains. This finite calculation proves the
resulting one-way relation with factor one.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

/-- The one remaining middle-signal colour in Figure 14. -/
def PaperOneWayMiddleValid
    (black gray x t middle : Fin 3) : Prop :=
  x ≠ gray ∧ middle ≠ black ∧
    TwoWayDarkRelation black gray x middle ∧
    TwoWayDarkRelation black gray middle t

instance (black gray x t middle : Fin 3) :
    Decidable (PaperOneWayMiddleValid black gray x t middle) := by
  unfold PaperOneWayMiddleValid
  infer_instance

def PaperOneWayMiddleFibre (black gray x t : Fin 3) :=
  {middle : Fin 3 // PaperOneWayMiddleValid black gray x t middle}

instance (black gray x t : Fin 3) :
    Fintype (PaperOneWayMiddleFibre black gray x t) :=
  Subtype.fintype _

/-- The physical two-way converters and pair-crossings combine into
the exact one-way dark relation, with one choice of the middle signal
for each allowed terminal tuple. -/
theorem paperOneWayMiddleFibre_card
    (black gray x t : Fin 3) (hbg : black ≠ gray) :
    Fintype.card (PaperOneWayMiddleFibre black gray x t) =
      if OneWayConverterCoreRelation black gray x t then 1 else 0 := by
  fin_cases black <;> fin_cases gray <;>
    fin_cases x <;> fin_cases t <;>
    simp_all [PaperOneWayMiddleFibre, PaperOneWayMiddleValid,
      TwoWayDarkRelation, OneWayConverterCoreRelation] <;>
    decide

end Undec.Core.Holant.Problem
