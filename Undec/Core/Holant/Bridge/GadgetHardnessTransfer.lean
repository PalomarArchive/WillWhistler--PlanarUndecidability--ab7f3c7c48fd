module

public import Undec.Core.Holant.Bridge.GadgetComposedRecovery

/-!
# Challenge-level hardness transfer by fixed gadget substitution

If every adjoined signature has one certified source-palette planar gadget,
an arbitrary exact polynomial-time reduction into the extended palette
composes with the one-query substitution. The output is the challenge's
original reduction record, with standard TM2 query and recovery witnesses
and a polynomial public query-transcript bound.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Reduction.Exact

variable {d : ℕ} (P : Presentation d)
variable (newLeft newRight : List (Statement.Signature P.K d))
variable (family : FixedPaletteSubstitution P newLeft newRight)

/-- Compose a challenge reduction into the extended palette with the
costed exact one-query gadget substitution. -/
noncomputable def PlanarFiniteQuery.substituteGadgets
    {source : List Bool → ℕ}
    (initial : PlanarFiniteQuery
      (P.extend newLeft newRight) source) :
    PlanarFiniteQuery P source where
  toFiniteQuery :=
    (gadgetFiniteQuery P newLeft newRight family).comp
      initial.toFiniteQuery
  queriesPolynomialTime :=
    gadgetComposedQueries_polytime
      P newLeft newRight family initial
  recoveryPolynomialTime := by
    exact gadgetComposedRecovery_polytime
      P newLeft newRight family initial
  queryLengthBound :=
    gadgetComposedQueries_lengthBound
      P newLeft newRight family initial

/-- Hardness of an extended palette transfers to the source palette when
all its additional signatures are realized by fixed planar gadgets. -/
theorem isSharpPHard_of_gadgetSubstitution
    (family : FixedPaletteSubstitution P newLeft newRight)
    (hard : IsSharpPHard (P.extend newLeft newRight)) :
    IsSharpPHard P := by
  rw [isSharpPHard_iff_planarFiniteQuery] at hard ⊢
  intro problem
  obtain ⟨initial⟩ := hard problem
  exact ⟨initial.substituteGadgets P newLeft newRight family⟩

end Undec.Core.Holant.Bridge
