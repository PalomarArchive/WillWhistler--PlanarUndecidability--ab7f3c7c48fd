module

public import Undec.Core.Holant.Bridge.PottsGeometricRecoveryMachine
public import Undec.Core.Holant.Bridge.ChallengeGenericListAdapters
public import Undec.Core.Holant.Bridge.ChallengeAlphabetMachine
public import Undec.Core.Holant.Complexity.Structured.FramedListMap
public import Undec.Core.Holant.Complexity.TM2.OutputSize

/-!
# Input-paid Holant query schedule for geometric Potts moments

The existing public-word Potts schedule supplies one physical exponent
frame per query. A caller supplies one costed certified planar query
writer for a map and exponent. The map and exponent are retained and
fed to that writer under the source's actual framed Boolean encoding.
This module does not infer the required geometric-temperature value
equation or actual gadget availability.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Problem
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

variable {d : ℕ} (P : Presentation d)

/-- One total, polynomial-time, certified planar query writer. Its
semantic value equation is needed only on the input-paid index range. -/
abbrev PottsMomentSingleQueryProgram :=
  Program (PlanarPottsInput × ℕ) (PlaneInput P)
    (prodBitEncoding pottsInputBitEncoding natBitEncoding)
    (planeInputBitEncoding P)

/-- Apply the supplied writer to the already compiled public-word
schedule. No binary index controls the number of rows emitted. -/
noncomputable def pottsMomentHolantQueryProgram
    (singleQuery : PottsMomentSingleQueryProgram P) :
    Program PlanarPottsInput (List (PlaneInput P))
      pottsInputBitEncoding
      (listBitEncoding (planeInputBitEncoding P)) :=
  (mapFramedList singleQuery).comp pottsWordQueryProgram

theorem pottsMomentHolantQueryProgram_run
    (singleQuery : PottsMomentSingleQueryProgram P)
    (input : PlanarPottsInput) :
    (pottsMomentHolantQueryProgram P singleQuery).run input =
      List.ofFn (fun k : Fin (planarPottsWordSampleCount input) =>
        singleQuery.run (input, k.val)) := by
  simp [pottsMomentHolantQueryProgram,
    pottsWordQueryProgram_run,
    planarThreeColouringToNaturalPottsTemperatureWord]
  funext k
  rfl

/-- The complete public query list has a standard polynomial-time TM2
under the original map and planar-input alphabets. -/
theorem pottsMomentHolantQueries_publicPolytime
    (singleQuery : PottsMomentSingleQueryProgram P) :
    Nonempty (Turing.TM2ComputableInPolyTime
      encodePlanarPottsInput (encodeList (encodePlaneInput P))
      (fun input : PlanarPottsInput =>
        List.ofFn (fun k : Fin (planarPottsWordSampleCount input) =>
          singleQuery.run (input, k.val)))) := by
  let program := pottsMomentHolantQueryProgram P singleQuery
  have hbitized := TM2OutputSize.comp_polytime_witnesses
    ⟨AlphabetMachine.bitizeOutputWitness
      encodePlanarPottsInput encodePlanarPottsInput_injective⟩
    program.polytime
  have hpublic := TM2OutputSize.comp_polytime_witnesses
    hbitized
    (framedListToStatementPolynomialTime
      (planeInputBitEncoding P) (encodePlaneInput P)
      (fun _ => rfl))
  have hrun : program.run =
      fun input : PlanarPottsInput =>
        List.ofFn (fun k : Fin (planarPottsWordSampleCount input) =>
          singleQuery.run (input, k.val)) := by
    funext input
    exact pottsMomentHolantQueryProgram_run P singleQuery input
  simpa only [Function.comp_def, id_eq, hrun] using hpublic

/-- The public query transcript is polynomial in the source map word
because it is output by the checked machine. -/
theorem pottsMomentHolantQueries_publicLengthBound
    (singleQuery : PottsMomentSingleQueryProgram P) :
    ∃ bound : Polynomial ℕ, ∀ input : PlanarPottsInput,
      (encodeList (encodePlaneInput P)
        (List.ofFn (fun k : Fin (planarPottsWordSampleCount input) =>
          singleQuery.run (input, k.val)))).length ≤
        bound.eval (encodePlanarPottsInput input).length := by
  obtain ⟨witness⟩ :=
    pottsMomentHolantQueries_publicPolytime P singleQuery
  exact ⟨Polynomial.X + witness.time *
      Polynomial.C (TM2OutputSize.machinePushBudget witness.tm),
    fun input => by
      simpa using TM2OutputSize.witness_output_length_le
        witness input⟩

end Undec.Core.Holant.Bridge
