module

public import Undec.Core.Holant.Bridge.EncodedStructuredComposition
public import Undec.Core.Holant.Bridge.EncodedReduction

/-!
# Composing through the named planar Potts source

The Potts input is a bracketed pair of the dart count and two finite tables.
This verifies that its public encoding satisfies the generic query compiler's
grammar, and specializes the complete machine-certified composition to the
challenge's reduction currency.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Bridge
open Undec.Core.Holant.Reduction.Exact

/-- The named planar Potts query is one wrapped balanced bracket word. -/
theorem wrapped_encodePlanarPottsInput (input : PlanarPottsInput) :
    WrappedBracketWord (encodePlanarPottsInput input) := by
  apply wrapped_encodePair
  · exact bracketWord_encodeNat _
  · apply bracketWord_encodeList
    intro n _
    exact bracketWord_encodeNat n

/-- A source-to-Potts reduction followed by any encoded Potts-to-Holant
reduction has a compiled standard-machine query generator. -/
theorem pottsHolantComposedQueries_polytime
    {d : ℕ} (P : Presentation d)
    {source : List Bool → ℕ}
    (initial : PlanarPottsFiniteQuery source)
    (second : EncodedFiniteQuery
      encodePlanarPottsInput encodeNat
      (encodePlaneInput P) (encodeValue P)
      planarThreeColouringCount (planarHolantTarget P)) :
    Nonempty (Turing.TM2ComputableInPolyTime
      encodeBits (encodeList (encodePlaneInput P))
      (fun input =>
        (second.toFiniteQuery.comp initial.toFiniteQuery).queries input)) := by
  exact EncodedFiniteQuery.comp_queriesPolynomialTime
    initial.toEncodedFiniteQuery second
    encodePlanarPottsInput_injective
    (encodePlaneInput_injective P)
    wrapped_encodePlanarPottsInput
    (wrapped_encodePlaneInput P)

/-- Retain an explicit recovery-machine entry point for callers with a
special-purpose composed recovery implementation. -/
def pottsHolantComposeWithRecoveryMachine
    {d : ℕ} (P : Presentation d)
    {source : List Bool → ℕ}
    (initial : PlanarPottsFiniteQuery source)
    (second : EncodedFiniteQuery
      encodePlanarPottsInput encodeNat
      (encodePlaneInput P) (encodeValue P)
      planarThreeColouringCount (planarHolantTarget P))
    (recoveryMachine : Nonempty
      (Turing.TM2ComputableInPolyTime
        (encodePair encodeBits (encodeList (encodeValue P)))
        encodeNat
        (fun xy =>
          (second.toFiniteQuery.comp initial.toFiniteQuery).recover
            xy.1 xy.2))) :
    PlanarFiniteQuery P source :=
  Undec.Core.Holant.Bridge.EncodedFiniteQuery.toPlanarFiniteQuery
    (EncodedFiniteQuery.compWithRecoveryMachine
      initial.toEncodedFiniteQuery second
      encodePlanarPottsInput_injective
      (encodePlaneInput_injective P)
      wrapped_encodePlanarPottsInput
      (wrapped_encodePlaneInput P)
      recoveryMachine)

/-- A Potts-source reduction followed by an encoded Potts-to-Holant
reduction composes with no additional machine premise. The Boolean source
word is comma-free; the Potts and Holant query words, and exact Holant
answer words, have the wrapped bracket grammar. -/
def pottsHolantCompose
    {d : ℕ} (P : Presentation d)
    {source : List Bool → ℕ}
    (initial : PlanarPottsFiniteQuery source)
    (second : EncodedFiniteQuery
      encodePlanarPottsInput encodeNat
      (encodePlaneInput P) (encodeValue P)
      planarThreeColouringCount (planarHolantTarget P)) :
    PlanarFiniteQuery P source := by
  apply Undec.Core.Holant.Bridge.EncodedFiniteQuery.toPlanarFiniteQuery
  exact EncodedFiniteQuery.comp
    initial.toEncodedFiniteQuery second
    encodeBits_injective
    encodePlanarPottsInput_injective
    (encodePlaneInput_injective P)
    encodeNat_injective
    encodeNat_injective
    (encodeValue_injective P)
    encodeNatList_injective
    (encodeValueList_injective P)
    wrapped_encodePlanarPottsInput
    (wrapped_encodePlaneInput P)
    (wrapped_encodeValue P)
    (by
      intro input symbol hsymbol
      obtain ⟨bit, _, rfl⟩ :=
        List.mem_map.mp hsymbol
      cases bit <;> decide)

/-- A concrete encoded Potts-to-Holant reduction transfers the named
anchor's explicitly hypothesized sharp-#P completeness to the challenge's
`IsSharpPHard` predicate. -/
theorem isSharpPHard_of_pottsEncodedReduction
    {d : ℕ} (P : Presentation d)
    (hanchor : PlanarThreeColouringsSharpPComplete)
    (second : EncodedFiniteQuery
      encodePlanarPottsInput encodeNat
      (encodePlaneInput P) (encodeValue P)
      planarThreeColouringCount (planarHolantTarget P)) :
    IsSharpPHard P := by
  intro problem
  obtain ⟨initial⟩ := hanchor problem
  exact ⟨(pottsHolantCompose P initial second).toTruthTableReduction⟩

end Undec.Core.Holant.Problem
