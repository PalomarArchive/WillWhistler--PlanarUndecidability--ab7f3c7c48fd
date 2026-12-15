module

public import Undec.Core.Holant.Problem.CountingVerifierCanonicalGlobalStreamPrograms
public import Undec.Core.Holant.Problem.CountingVerifierCanonicalTransitionRelationPostfix

/-!
# Complete physical verifier-to-exact-three-CNF packet

All three canonical local relations now have source-paid postfix
printers. The transition printer is lifted to each flat row offset,
then the physical packet and exact-three-CNF compilers are composed.
The resulting official word is parsimonious for every source word.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.VerifierCanonicalCompletePacket

set_option maxHeartbeats 1000000

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Problem.TM2CanonicalBitIndex
open Undec.Core.Holant.Complexity.Structured

local notation "B" => bitstringEncoding
local notation "N" => natBitEncoding
local notation "T" => prodBitEncoding N N
local notation "L" => listBitEncoding T
local notation "PacketBits" => prodBitEncoding
  (prodBitEncoding L (listBitEncoding L)) L

/-- One standard TM2 constructs every initial, transition and final
postfix stream directly from the public source word. -/
noncomputable def packet
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm) :
    Program (List Bool) WholeTableauPostfixAssembler.Packet
      B PacketBits :=
  VerifierCanonicalGlobalStreamPrograms.packet problem palette
    (VerifierCanonicalTransitionRelationPostfix.sourceStepProgram
      problem palette)

/-- Complete source-paid program for the exact official three-CNF
word of the direct canonical verifier tableau. -/
noncomputable def word
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm) :
    Program (List Bool) (List Alphabet)
      B Undec.Core.Holant.Bridge.alphabetWordBitEncoding :=
  VerifierSuppliedPacketExactThreeCNF.word problem
    (packet problem palette)

/-- The printed official word is exactly the parsimonious exact-width
formula, and that formula counts the original public #P witnesses. -/
theorem word_and_count
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool) :
    (word problem palette).run source =
        (BooleanExpression.closedCircuit
          (VerifierCanonicalWholeFormulaSemantics.formula
            problem palette source)).2.toThreeCNF.exactify.encode ∧
      problem.count source =
        (BooleanExpression.closedCircuit
          (VerifierCanonicalWholeFormulaSemantics.formula
            problem palette source)).2.toThreeCNF.exactify.count := by
  exact VerifierCanonicalGlobalStreamPrograms.packet_word_and_count
    problem palette
    (VerifierCanonicalTransitionRelationPostfix.sourceStepProgram
      problem palette) source
    (by
      intro step hstep
      exact VerifierCanonicalTransitionRelationPostfix.sourceStepProgram_formula
        problem palette source step)

/-- Public statement-alphabet polynomial-time machine for the
complete parsimonious verifier output word. -/
theorem word_public_polytime
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm) :
    Nonempty (Turing.TM2ComputableInPolyTime
      bitstringEncoding.encode
      (id : List Alphabet → List Alphabet)
      (word problem palette).run) :=
  VerifierSuppliedPacketExactThreeCNF.word_public_polytime
    problem (packet problem palette)

end Undec.Core.Holant.Problem.VerifierCanonicalCompletePacket
