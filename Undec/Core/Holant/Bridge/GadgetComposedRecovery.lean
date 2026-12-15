module

public import Undec.Core.Holant.Bridge.GadgetComposedQueries
public import Undec.Core.Holant.Bridge.EncodedQueryComposition
public import Undec.Core.Holant.Bridge.EncodedRecoveryProgram
public import Undec.Core.Holant.Bridge.PublicPairUnpacker.Run
public import Undec.Core.Holant.Reduction.StructuredFiniteQueryComposition

/-!
# Costed recovery composition through gadget substitution

The second stage has one query, but its scalar depends on each first-stage
query. The structured composition splits the physical answer list, replays
the first-stage queries, applies the gadget recovery to every answer, and
then invokes the original recovery. A public pair scanner supplies the
Boolean source word and framed exact answers to that circuit.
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

/-- Exact composed recovery under Boolean product and framed-list
encodings. Every internal list operation is a certified standard TM2. -/
noncomputable def gadgetComposedRecoveryProgram
    (initial : PlanarFiniteQuery
      (P.extend newLeft newRight) source) :
    Program (List Bool × List P.K) ℕ
      (prodBitEncoding statementBitsBitEncoding
        (listBitEncoding (valueBitEncoding P)))
      (bitizedEncoding encodeNat encodeNat_injective) := by
  let extended := P.extend newLeft newRight
  let sourceBits := statementBitsBitEncoding
  let middleBits := planeInputBitEncoding extended
  let lastBits := planeInputBitEncoding P
  let sourceValueBits :=
    bitizedEncoding encodeNat encodeNat_injective
  let middleValueBits := valueBitEncoding extended
  let lastValueBits := valueBitEncoding P
  let firstQueries : Program (List Bool)
      (List (PlaneInput extended)) sourceBits
      (listBitEncoding middleBits) :=
    bracketedQueryToFramedProgram
      encodeBits (encodePlaneInput extended)
      encodeBits_injective (encodePlaneInput_injective extended)
      (wrapped_encodePlaneInput extended)
      initial.queries initial.queriesPolynomialTime
      initial.queryLengthBound
  let firstRecovery : Program (List Bool × List extended.K) ℕ
      (prodBitEncoding sourceBits
        (listBitEncoding middleValueBits))
      sourceValueBits :=
    publicRecoveryProgram
      encodeBits (encodeValue extended) encodeNat
      encodeBits_injective (encodeValue_injective extended)
      (encodeValueList_injective extended) encodeNat_injective
      (fun pair => initial.recover pair.1 pair.2)
      initial.recoveryPolynomialTime
  exact structuredComposedRecoveryProgram
    sourceBits middleBits lastBits
    sourceValueBits middleValueBits lastValueBits
    initial.toFiniteQuery
    (gadgetFiniteQuery P newLeft newRight family)
    firstQueries
    (gadgetFiniteQueryQueriesProgram P newLeft newRight family)
    firstRecovery
    (gadgetFiniteQueryRecoveryProgram P newLeft newRight family)
    (fun _ => rfl) (fun input =>
      gadgetFiniteQueryQueriesProgram_run
        P newLeft newRight family input)
    (fun _ => rfl) (fun input =>
      gadgetFiniteQueryRecoveryProgram_run
        P newLeft newRight family input)

@[simp]
theorem gadgetComposedRecoveryProgram_run
    (initial : PlanarFiniteQuery
      (P.extend newLeft newRight) source)
    (input : List Bool × List P.K) :
    (gadgetComposedRecoveryProgram
      P newLeft newRight family initial).run input =
        ((gadgetFiniteQuery P newLeft newRight family).comp
          initial.toFiniteQuery).recover input.1 input.2 :=
  rfl

/-- The composed recovery also has a standard polynomial-time machine
on the challenge's original public alphabet pair and natural answer word. -/
theorem gadgetComposedRecovery_polytime
    (initial : PlanarFiniteQuery
      (P.extend newLeft newRight) source) :
    Nonempty (Turing.TM2ComputableInPolyTime
      (encodePair encodeBits (encodeList (encodeValue P)))
      encodeNat
      (fun input =>
        ((gadgetFiniteQuery P newLeft newRight family).comp
          initial.toFiniteQuery).recover input.1 input.2)) := by
  let sourceBits := statementBitsBitEncoding
  let lastValueBits := valueBitEncoding P
  let listBits := answerListBitEncoding P
  let sourceValueBits :=
    bitizedEncoding encodeNat encodeNat_injective
  let parser : Program (List P.K) (List P.K)
      listBits (listBitEncoding lastValueBits) :=
    bitizedStatementListToFramedProgram
      (encodeValue P) (encodeValue_injective P)
      (encodeValueList_injective P)
      (wrapped_encodeValue P)
  let pairParser := parser.mapSecond sourceBits
  have hpairParser : pairParser.run =
      (id : List Bool × List P.K → List Bool × List P.K) := by
    funext input
    rcases input with ⟨word, answers⟩
    rfl
  have hnoComma (word : List Bool) (symbol : Alphabet)
      (hsymbol : symbol ∈ encodeBits word) : symbol ≠ .comma := by
    obtain ⟨bit, _, rfl⟩ := List.mem_map.mp hsymbol
    cases bit <;> decide
  have hinput : Nonempty
      (Turing.TM2ComputableInPolyTime
        (encodePair encodeBits (encodeList (encodeValue P)))
        (prodBitEncoding sourceBits
          (listBitEncoding lastValueBits)).encode
        (id : List Bool × List P.K → List Bool × List P.K)) := by
    have hphysical := PublicPairUnpacker.pairPolytimeWitness
      encodeBits (encodeList (encodeValue P))
      encodeBits_injective (encodeValueList_injective P)
      hnoComma
    have h := TM2OutputSize.comp_polytime_witnesses
      ⟨hphysical⟩ pairParser.polytime
    rw [hpairParser] at h
    simpa [sourceBits, listBits, Function.comp_def, id] using h
  let composed := gadgetComposedRecoveryProgram
    P newLeft newRight family initial
  have hcomposed : composed.run =
      (fun input =>
        ((gadgetFiniteQuery P newLeft newRight family).comp
          initial.toFiniteQuery).recover input.1 input.2) := by
    funext input
    exact gadgetComposedRecoveryProgram_run
      P newLeft newRight family initial input
  have hbitized : Nonempty
      (Turing.TM2ComputableInPolyTime
        (encodePair encodeBits (encodeList (encodeValue P)))
        sourceValueBits.encode
        (fun input =>
          ((gadgetFiniteQuery P newLeft newRight family).comp
            initial.toFiniteQuery).recover input.1 input.2)) := by
    have h := TM2OutputSize.comp_polytime_witnesses
      hinput composed.polytime
    rw [hcomposed] at h
    simpa [sourceBits, sourceValueBits,
      Function.comp_def, id] using h
  simpa [sourceValueBits, Function.comp_def, id] using
    (TM2OutputSize.comp_polytime_witnesses hbitized
      ⟨AlphabetDecodeMachine.unbitizeAnyWitness encodeNat⟩)

end Undec.Core.Holant.Bridge
