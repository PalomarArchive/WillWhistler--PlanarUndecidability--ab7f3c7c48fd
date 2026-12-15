module

public import Undec.Core.Holant.Bridge.PottsE5TotalComponentHandoff

/-!
# Concrete rational positive Potts target

The weight-one q-state Potts palette has rational entries. This gives
an exact presentation for every fixed q, so the total-component E5
geometry premise is the only hypothesis beyond q ≥ 4 in the concrete
hardness statement.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts

open Undec.Core.Holant.Statement

/-- The actual fixed four-signature `I_q + J_q` palette over ℚ. -/
noncomputable def qPositiveRationalPresentation (q : ℕ) :
    Presentation q where
  K := ℚ
  field := inferInstance
  algebra := inferInstance
  dimension := 1
  coordinates := (LinearEquiv.piUnique ℚ (fun _ : Fin 1 => ℚ)).symm
  intoQbar := algebraMap ℚ Qbar
  palette := qFixedPalette q (1 : ℚ)

@[simp] theorem qPositiveRationalPresentation_palette (q : ℕ) :
    (qPositiveRationalPresentation q).palette =
      qFixedPalette q (1 : ℚ) := rfl

end Undec.Core.Holant.Problem.Potts

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Problem

/-- For each q ≥ 4, the concrete rational `I_q + J_q` target is
sharp-counting hard once the stated E5 geometry is established. -/
theorem qPositiveRationalPotts_isSharpPHard_of_totalComponentGeometry
    (q : ℕ) (hq : 4 ≤ q)
    (hgeometry : RadialE5TotalComponentGeometry) :
    IsSharpPHard (Potts.qPositiveRationalPresentation q) :=
  qFixedPositivePotts_isSharpPHard_of_totalComponentGeometry
    hq (Potts.qPositiveRationalPresentation q)
    (Potts.qPositiveRationalPresentation_palette q) hgeometry

end Undec.Core.Holant.Bridge
