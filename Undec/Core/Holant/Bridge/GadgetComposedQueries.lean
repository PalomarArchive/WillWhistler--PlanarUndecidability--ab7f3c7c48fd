module

public import Undec.Core.Holant.Bridge.GadgetFiniteQuery
public import Undec.Core.Holant.Bridge.ChallengeGenericListAdapters
public import Undec.Core.Holant.Bridge.ChallengeNesting
public import Undec.Core.Holant.Complexity.Structured.FramedListMap
public import Undec.Core.Holant.Complexity.Structured.FramedListFlatten
public import Undec.Core.Holant.Complexity.TM2.OutputSize

/-!
# Costed query composition through gadget substitution

Given a challenge reduction to an extended palette, map the one-query
gadget program over its physical framed query list. The public wrapped
list scanner and serializer produce an exact polynomial-time source-palette
query transcript. The same machine's time bound yields the transcript
length bound required by the challenge reduction interface.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Reduction.Exact

variable {d : ℕ} (P : Presentation d)
variable (newLeft newRight : List (Statement.Signature P.K d))
variable (family : FixedPaletteSubstitution P newLeft newRight)
variable {source : List Bool → ℕ}

/-- The complete composed query list is computed by a standard
polynomial-time TM2 on the public Boolean source word. -/
theorem gadgetComposedQueries_polytime
    (initial : PlanarFiniteQuery
      (P.extend newLeft newRight) source) :
    Nonempty (Turing.TM2ComputableInPolyTime
      encodeBits (encodeList (encodePlaneInput P))
      (fun input =>
        ((gadgetFiniteQuery P newLeft newRight family).comp
          initial.toFiniteQuery).queries input)) := by
  let middleBits := planeInputBitEncoding
    (P.extend newLeft newRight)
  let lastBits := planeInputBitEncoding P
  let body : Program
      (List (PlaneInput (P.extend newLeft newRight)))
      (List (PlaneInput P))
      (listBitEncoding middleBits)
      (listBitEncoding lastBits) :=
    (flattenFramedList lastBits).comp
      (mapFramedList
        (gadgetFiniteQueryQueriesProgram
          P newLeft newRight family))
  have hbody (queries : List (PlaneInput (P.extend newLeft newRight))) :
      body.run queries = queries.flatMap
        (gadgetFiniteQuery P newLeft newRight family).queries := by
    change (queries.map fun query =>
      (gadgetFiniteQueryQueriesProgram
        P newLeft newRight family).run query).flatten = _
    simp only [gadgetFiniteQueryQueriesProgram_run]
    rfl
  obtain ⟨firstBound, hfirstBound⟩ := initial.queryLengthBound
  have hfirst : Nonempty
      (Turing.TM2ComputableInPolyTime encodeBits
        (listBitEncoding middleBits).encode initial.queries) := by
    simpa [middleBits, planeInputBitEncoding,
      Function.comp_def, id] using
      (tm2Polytime_comp_of_output_length
        initial.queriesPolynomialTime
        (statementWrappedListToFramedPolynomialTime
          (encodePlaneInput (P.extend newLeft newRight))
          (encodePlaneInput_injective (P.extend newLeft newRight))
          (wrapped_encodePlaneInput (P.extend newLeft newRight)))
        firstBound hfirstBound)
  have hframed : Nonempty
      (Turing.TM2ComputableInPolyTime encodeBits
        (listBitEncoding lastBits).encode
        (fun input => (initial.queries input).flatMap
          (gadgetFiniteQuery P newLeft newRight family).queries)) := by
    have h := TM2OutputSize.comp_polytime_witnesses
      hfirst body.polytime
    simpa [Function.comp_def, hbody] using h
  have hpublic : Nonempty
      (Turing.TM2ComputableInPolyTime encodeBits
        (encodeList (encodePlaneInput P))
        (fun input => (initial.queries input).flatMap
          (gadgetFiniteQuery P newLeft newRight family).queries)) := by
    have h := TM2OutputSize.comp_polytime_witnesses
      hframed
      (framedListToStatementPolynomialTime
        lastBits (encodePlaneInput P) (fun _ => rfl))
    simpa [Function.comp_def, id] using h
  simpa only [FiniteQuery.comp_queries] using hpublic

/-- The composed public query transcript has a polynomial length bound;
this follows from the actual machine, so no separate gadget-length
assumption is needed at the reduction boundary. -/
theorem gadgetComposedQueries_lengthBound
    (initial : PlanarFiniteQuery
      (P.extend newLeft newRight) source) :
    ∃ bound : Polynomial ℕ, ∀ input : List Bool,
      (encodeList (encodePlaneInput P)
        (((gadgetFiniteQuery P newLeft newRight family).comp
          initial.toFiniteQuery).queries input)).length ≤
        bound.eval (encodeBits input).length := by
  obtain ⟨witness⟩ := gadgetComposedQueries_polytime
    P newLeft newRight family initial
  exact ⟨Polynomial.X + witness.time *
      Polynomial.C (TM2OutputSize.machinePushBudget witness.tm),
    fun input => by
      simpa using TM2OutputSize.witness_output_length_le
        witness input⟩

end Undec.Core.Holant.Bridge
