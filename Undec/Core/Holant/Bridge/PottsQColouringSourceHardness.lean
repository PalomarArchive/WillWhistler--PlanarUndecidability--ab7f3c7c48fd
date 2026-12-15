module

public import Undec.Core.Holant.Bridge.PottsThickeningPublicEncoding
public import Undec.Core.Holant.Bridge.PottsFixedQRealization
public import Undec.Core.Holant.Bridge.PottsEncodedComposition

/-!
# Conditional q-colouring hardness source for fixed scalar points

The physical fixed-q Potts palette and the non-torsion parallel
interpolation are proved. For q beyond the checked three-colouring
anchor, this module names the separate completeness theorem required
of planar q-colourings. No completeness claim is inferred from the
interpolation or from the palette writer.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Problem
open Undec.Core.Holant.Reduction.Exact

/-- Explicit external source obligation for a fixed number q of
colours. It quantifies over the challenge's counting problems and
requires public-word, polynomial-time finite-query reductions to
the exact planar q-colouring count. -/
def PlanarQColouringsSharpPComplete (q : ℕ) : Prop :=
  ∀ problem : CountingProblem,
    Nonempty (EncodedFiniteQuery
      encodeBits encodeNat
      encodePlanarPottsInput encodeNat
      problem.count (planarQColouringCount q))

private theorem noComma_encodeBits
    (input : List Bool) (symbol : Alphabet)
    (hsymbol : symbol ∈ encodeBits input) :
    symbol ≠ .comma := by
  obtain ⟨bit, _, rfl⟩ := List.mem_map.mp hsymbol
  cases bit <;> decide

/-- Conditional hard branch at a non-torsion fixed scalar point.
The only mathematical hardness input is the named planar
q-colouring completeness premise. The target palette is literally
the four actual q-state Potts signatures in the supplied exact
presentation; no effective adjunction or span substitution is used. -/
theorem qFixedPotts_isSharpPHard_of_qColouringSource
    {q : ℕ} (P : Presentation q) (v : P.K)
    (hpalette : P.palette = Potts.qFixedPalette q v)
    (hy0 : 1 + v ≠ 0)
    (hy : ¬ IsOfFinOrder (1 + v))
    (hsource : PlanarQColouringsSharpPComplete q) :
    IsSharpPHard P := by
  intro problem
  obtain ⟨initial⟩ := hsource problem
  let fixedPoint : EncodedFiniteQuery
      encodeBits encodeNat
      encodePlanarPottsInput (encodeValue P)
      problem.count (planarPottsQPointValue P.K q v) :=
    EncodedFiniteQuery.comp initial
      (pottsThickeningEncodedFiniteQuery P q v hy0 hy)
      encodeBits_injective
      encodePlanarPottsInput_injective
      encodePlanarPottsInput_injective
      encodeNat_injective
      encodeNat_injective
      (encodeValue_injective P)
      encodeNatList_injective
      (encodeValueList_injective P)
      wrapped_encodePlanarPottsInput
      wrapped_encodePlanarPottsInput
      (wrapped_encodeValue P)
      noComma_encodeBits
  let holantReduction : EncodedFiniteQuery
      encodeBits encodeNat
      (encodePlaneInput P) (encodeValue P)
      problem.count (planarHolantTarget P) :=
    EncodedFiniteQuery.comp fixedPoint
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
      noComma_encodeBits
  exact ⟨(EncodedFiniteQuery.toPlanarFiniteQuery
    holantReduction).toTruthTableReduction⟩

end Undec.Core.Holant.Bridge
