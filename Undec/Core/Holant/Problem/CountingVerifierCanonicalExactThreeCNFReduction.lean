module

public import Undec.Core.Holant.Problem.CountingVerifierCanonicalCompletePacket
public import Undec.Core.Holant.Reduction.ExactProgram
public import Undec.Core.Holant.Complexity.EncodingTransport

/-!
# Parsimonious public #P verifier reduction to exact three-CNF

The complete physical packet printer emits the canonical exact-width
CNF word. Since that word is the public encoding of a mathematical
exact-three-CNF formula, the same standard TM2 gives a structured
parsimonious reduction from any statement-level counting problem.
There is no semantic verifier-circuit construction hidden inside the
machine witness: it is transported only across identical printed bits.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.VerifierCanonicalExactThreeCNFReduction

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Problem.TM2CanonicalBitIndex
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Reduction.Exact

set_option maxHeartbeats 1000000

/-- The public exact-three-CNF word is injective even though its
exact-width proof is erased from the encoding. -/
theorem exactThreeCNF_encode_injective :
    Function.Injective ThreeCNF.ExactThreeCNF.encode := by
  intro first second h
  cases first with
  | mk first firstWidth =>
    cases second with
    | mk second secondWidth =>
      have hformula : first = second :=
        ThreeCNF.encode_injective h
      cases hformula
      rfl

/-- Exact-width formulas use the same self-delimiting statement word
as the physical source-to-CNF printer. -/
noncomputable def targetEncoding :
    BitEncoding ThreeCNF.ExactThreeCNF :=
  Undec.Core.Holant.Bridge.bitizedEncoding
    ThreeCNF.ExactThreeCNF.encode exactThreeCNF_encode_injective

private theorem alphabetWord_bits (value : List Alphabet) :
    Undec.Core.Holant.Bridge.alphabetWordBitEncoding.encode value =
      Undec.Core.Holant.Bridge.encodeAlphabetWord value := rfl

private theorem exactThreeCNF_bits
    (value : ThreeCNF.ExactThreeCNF) :
    targetEncoding.encode value =
      Undec.Core.Holant.Bridge.encodeAlphabetWord value.encode := rfl

/-- The canonical exact-three-CNF formula represented by the physical
output word, with no arbitrary parse or choice of a preimage. -/
noncomputable def formula
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool) : ThreeCNF.ExactThreeCNF :=
  (BooleanExpression.closedCircuit
    (VerifierCanonicalWholeFormulaSemantics.formula
      problem palette source)).2.toThreeCNF.exactify

/-- The mathematical exact formula has precisely the physical
printer's public bit encoding. -/
theorem word_bits
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool) :
    Undec.Core.Holant.Bridge.alphabetWordBitEncoding.encode
      ((VerifierCanonicalCompletePacket.word problem palette).run source) =
    targetEncoding.encode (formula problem palette source) := by
  have hword :
      (VerifierCanonicalCompletePacket.word problem palette).run source =
      (formula problem palette source).encode := by
    simpa only [formula] using
      (VerifierCanonicalCompletePacket.word_and_count
        problem palette source).1
  exact (alphabetWord_bits _).trans
    ((congrArg Undec.Core.Holant.Bridge.encodeAlphabetWord hword).trans
      (exactThreeCNF_bits _).symm)

/-- The same standard machine prints the exact formula's literal
public statement-alphabet word. This is the endpoint used by a
subsequent reduction whose source is official exact-three-CNF. -/
theorem formula_official_polytime
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm) :
    Nonempty (Turing.TM2ComputableInPolyTime
      bitstringEncoding.encode
      ThreeCNF.ExactThreeCNF.encode
      (formula problem palette)) := by
  obtain ⟨machine⟩ :=
    VerifierCanonicalCompletePacket.word_public_polytime
      problem palette
  refine ⟨{ machine with outputsFun := ?_ }⟩
  intro source
  have hword :
      (VerifierCanonicalCompletePacket.word problem palette).run source =
        (formula problem palette source).encode := by
    simpa only [formula] using
      (VerifierCanonicalCompletePacket.word_and_count
        problem palette source).1
  simpa only [hword, id_eq] using machine.outputsFun source

/-- A standard TM2 prints a semantic exact-three-CNF object through
its canonical public encoding, with a polynomial output bound. -/
noncomputable def formulaProgram
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm) :
    Program (List Bool) ThreeCNF.ExactThreeCNF
      bitstringEncoding targetEncoding := by
  let raw := VerifierCanonicalCompletePacket.word problem palette
  let output := formula problem palette
  exact {
    run := output
    outputSize := PolynomialOutputSize.transport_encoding
      (inputMap := id)
      (rawFunction := raw.run)
      (function := output)
      (fun _ => rfl)
      (word_bits problem palette)
      raw.outputSize
    polytime := PolytimeComputable.transport_encoding
      (inputMap := id)
      (rawFunction := raw.run)
      (function := output)
      (fun _ => rfl)
      (word_bits problem palette)
      raw.polytime }

/-- Every public counting-verifier problem reduces parsimoniously,
with an explicit standard TM2, to exact-width three-CNF counting. -/
noncomputable def reduction
    (problem : CountingProblem) :
    ProgramParsimonious
      bitstringEncoding targetEncoding problem.count
      ThreeCNF.ExactThreeCNF.count := by
  let palette := Palette.ofFinite problem.verifierMachine.tm
  exact {
    transformProgram := formulaProgram problem palette
    correct := by
      intro source
      exact (VerifierCanonicalCompletePacket.word_and_count
        problem palette source).2.symm }

/-- Exact-width three-CNF counting is hard for the statement's whole
class of public #P counting verifiers under standard parsimonious
polynomial-time reductions. This is the proved starting source for the
subsequent planar three-colouring construction. -/
def ExactThreeCNFSharpPComplete : Prop :=
  ∀ problem : CountingProblem,
    Nonempty (ProgramParsimonious
      bitstringEncoding targetEncoding problem.count
      ThreeCNF.ExactThreeCNF.count)

theorem exactThreeCNFSharpPComplete :
    ExactThreeCNFSharpPComplete := by
  intro problem
  exact ⟨reduction problem⟩

end Undec.Core.Holant.Problem.VerifierCanonicalExactThreeCNFReduction
