module

public import Undec.Core.Holant.Bridge.PaletteLabelTableProgram
public import Undec.Core.Holant.Bridge.ChallengeGenericListAdapters
public import Undec.Core.Holant.Bridge.ChallengeNesting
public import Undec.Core.Holant.Bridge.ChallengeReduction
public import Undec.Core.Holant.Complexity.TM2.OutputSize

/-!
# Hardness under a certified arbitrary palette-label inclusion

The fixed two-shore signature table is mapped over every query of an
existing planar reduction. Public list scanning and serialization
retain the exact challenge encoding. This generalizes prefix-only
palette extension: target signatures can occur at any fixed indices,
including repeated copies. The coefficient field is unchanged.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Reduction.Exact

variable {d : ℕ} (P : Presentation d)
variable (target : Palette P.K d)
variable (table : PaletteLabelTable P.palette target)
variable {source : List Bool → ℕ}

/-- Map every query through the certified official-input label TM2,
preserving order and paying for the public source transcript. -/
theorem paletteLabelQueries_polytime
    (initial : PlanarFiniteQuery P source) :
    Nonempty (Turing.TM2ComputableInPolyTime
      encodeBits
      (encodeList (encodePlaneInput (P.withPalette target)))
      (fun input => (initial.queries input).map
        (table.mapPlaneInput P target))) := by
  let middleBits := planeInputBitEncoding P
  let lastBits := planeInputBitEncoding (P.withPalette target)
  let body : Program
      (List (PlaneInput P))
      (List (PlaneInput (P.withPalette target)))
      (listBitEncoding middleBits)
      (listBitEncoding lastBits) :=
    mapFramedList (paletteLabelOfficialProgram P target table)
  have hbody (queries : List (PlaneInput P)) :
      body.run queries =
        queries.map (table.mapPlaneInput P target) := by
    change queries.map
      (paletteLabelOfficialProgram P target table).run = _
    simp
  obtain ⟨firstBound, hfirstBound⟩ := initial.queryLengthBound
  have hfirst : Nonempty
      (Turing.TM2ComputableInPolyTime encodeBits
        (listBitEncoding middleBits).encode initial.queries) := by
    simpa [middleBits, planeInputBitEncoding,
      Function.comp_def, id] using
      (tm2Polytime_comp_of_output_length
        initial.queriesPolynomialTime
        (statementWrappedListToFramedPolynomialTime
          (encodePlaneInput P)
          (encodePlaneInput_injective P)
          (wrapped_encodePlaneInput P))
        firstBound hfirstBound)
  have hframed : Nonempty
      (Turing.TM2ComputableInPolyTime encodeBits
        (listBitEncoding lastBits).encode
        (fun input => (initial.queries input).map
          (table.mapPlaneInput P target))) := by
    have h := TM2OutputSize.comp_polytime_witnesses
      hfirst body.polytime
    simpa [Function.comp_def, hbody] using h
  have hpublic : Nonempty
      (Turing.TM2ComputableInPolyTime encodeBits
        (encodeList (encodePlaneInput (P.withPalette target)))
        (fun input => (initial.queries input).map
          (table.mapPlaneInput P target))) := by
    have h := TM2OutputSize.comp_polytime_witnesses
      hframed
      (framedListToStatementPolynomialTime
        lastBits (encodePlaneInput (P.withPalette target))
          (fun _ => rfl))
    simpa [Function.comp_def, id] using h
  exact hpublic

/-- The complete official target query list has a polynomial bound
obtained from its actual TM2 output transcript. -/
theorem paletteLabelQueries_lengthBound
    (initial : PlanarFiniteQuery P source) :
    ∃ bound : Polynomial ℕ, ∀ input : List Bool,
      (encodeList (encodePlaneInput (P.withPalette target))
        ((initial.queries input).map
          (table.mapPlaneInput P target))).length ≤
        bound.eval (encodeBits input).length := by
  obtain ⟨witness⟩ := paletteLabelQueries_polytime
    P target table initial
  exact ⟨Polynomial.X + witness.time *
      Polynomial.C (TM2OutputSize.machinePushBudget witness.tm),
    fun input => by
      simpa using TM2OutputSize.witness_output_length_le
        witness input⟩

/-- A reduction remains certified after moving each target signature
to any exact copied index in a larger or reordered finite palette. -/
noncomputable def PlanarFiniteQuery.mapPaletteLabelTable
    (initial : PlanarFiniteQuery P source) :
    PlanarFiniteQuery (P.withPalette target) source where
  toFiniteQuery := {
    queries := fun input => (initial.queries input).map
      (table.mapPlaneInput P target)
    recover := initial.recover
    correct := by
      intro input
      have hmap :
          ((initial.queries input).map
            (table.mapPlaneInput P target)).map
              (planarHolantTarget (P.withPalette target)) =
            (initial.queries input).map (planarHolantTarget P) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro query _
        exact table.mapPlaneInput_value P target query
      rw [hmap]
      exact initial.correct input
  }
  queriesPolynomialTime := paletteLabelQueries_polytime
    P target table initial
  recoveryPolynomialTime := by
    have hencoding : encodeRecoveryInput (P.withPalette target) =
        encodeRecoveryInput P := rfl
    rw [hencoding]
    exact initial.recoveryPolynomialTime
  queryLengthBound := paletteLabelQueries_lengthBound
    P target table initial

/-- Challenge-level sharp hardness is monotone under an exact finite
signature-table inclusion at arbitrary positions. -/
theorem isSharpPHard_mapPaletteLabelTable
    (table : PaletteLabelTable P.palette target)
    (hard : IsSharpPHard P) :
    IsSharpPHard (P.withPalette target) := by
  rw [isSharpPHard_iff_planarFiniteQuery] at hard ⊢
  intro problem
  obtain ⟨reduction⟩ := hard problem
  exact ⟨reduction.mapPaletteLabelTable P target table⟩

end Undec.Core.Holant.Bridge
