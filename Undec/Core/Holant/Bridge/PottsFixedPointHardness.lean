module

public import Undec.Core.Holant.Bridge.PottsFixedQRealization
public import Undec.Core.Holant.Bridge.GadgetHardnessTransfer

/-!
# A fixed Potts point as a hard actual palette

A public hard-source reduction to one exact fixed-`q` Potts point
composes with the existing one-query dart expansion over the four
actual signatures. The public pointwise hardness premise remains
explicit for each supplied `q` and exact presentation.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Problem
open Undec.Core.Holant.Problem.Potts
open Undec.Core.Holant.Reduction.Exact

/-- Public-word, costed completeness of one fixed Potts interaction
over the specified exact field presentation. -/
def PlanarPottsPointSharpPComplete {q : ℕ}
    (P : Presentation q) (v : P.K) : Prop :=
  ∀ problem : CountingProblem,
    Nonempty (EncodedFiniteQuery
      encodeBits encodeNat
      encodePlanarPottsInput (encodeValue P)
      problem.count (planarPottsQPointValue P.K q v))

/-- Compose any public fixed-point reduction with the actual
four-signature palette query. -/
noncomputable def pottsPointToActualPalette
    {q : ℕ} (P : Presentation q) (v : P.K)
    (hpalette : P.palette = qFixedPalette q v)
    {source : List Bool → ℕ}
    (initial : EncodedFiniteQuery
      encodeBits encodeNat
      encodePlanarPottsInput (encodeValue P)
      source (planarPottsQPointValue P.K q v)) :
    PlanarFiniteQuery P source := by
  apply EncodedFiniteQuery.toPlanarFiniteQuery
  exact EncodedFiniteQuery.comp initial
    (qPottsPointToHolantEncoded P v hpalette)
    encodeBits_injective
    encodePlanarPottsInput_injective
    (encodePlaneInput_injective P)
    encodeNat_injective
    (encodeValue_injective P)
    (encodeValue_injective P)
    (encodeValueList_injective P)
    (encodeValueList_injective P)
    wrapped_encodePlanarPottsInput
    (wrapped_encodePlaneInput P)
    (wrapped_encodeValue P)
    (by
      intro input symbol hsymbol
      obtain ⟨bit, _, rfl⟩ := List.mem_map.mp hsymbol
      cases bit <;> decide)

/-- Pointwise planar Potts hardness transfers to the exact actual
palette with no extra scalar or oracle query. -/
theorem qFixedPotts_isSharpPHard_of_pointAnchor
    {q : ℕ} (P : Presentation q) (v : P.K)
    (hpalette : P.palette = qFixedPalette q v)
    (hsource : PlanarPottsPointSharpPComplete P v) :
    IsSharpPHard P := by
  intro problem
  obtain ⟨initial⟩ := hsource problem
  exact ⟨(pottsPointToActualPalette P v hpalette initial).toTruthTableReduction⟩

/-- A supplied fixed family of actual certified planar gadgets
transfers the fixed positive point to the original palette. The
extended-palette equation and the pointwise hard-source reduction are
separate hypotheses. -/
theorem qFixedPotts_isSharpPHard_of_pointAnchor_actualGadgets
    {q : ℕ} (P : Presentation q)
    (newLeft newRight : List (Statement.Signature P.K q))
    (family : FixedPaletteSubstitution P newLeft newRight)
    (hpalette : (P.extend newLeft newRight).palette =
      qFixedPalette q (1 : P.K))
    (hsource : PlanarPottsPointSharpPComplete
      (P.extend newLeft newRight) (1 : P.K)) :
    IsSharpPHard P := by
  have hextended : IsSharpPHard (P.extend newLeft newRight) :=
    qFixedPotts_isSharpPHard_of_pointAnchor
      (P.extend newLeft newRight) (1 : P.K) hpalette hsource
  exact isSharpPHard_of_gadgetSubstitution
    P newLeft newRight family hextended

end Undec.Core.Holant.Bridge
