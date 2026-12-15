module

public import Undec.Core.Holant.Bridge.ChallengeNaturalListSerializer
public import Undec.Core.Holant.Bridge.ChallengeRecoveryPairMachine.Run
public import Undec.Core.Holant.Statement.DisjointUnionMachine

/-!
# Official serialization of numeric vertex rows and row lists

Each row retains its numeric label and ordered natural edge references. The
finite natural-list serializer writes its port list, the proved pair machine
inserts the row brackets and comma, and the generalized framed-list scanner
writes complete lists of such rows.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

/-- The statement row word after erasing finite edge-bound proofs. -/
def numericRowStatementWord (row : NumericRow) :
    List Alphabet :=
  encodePair encodeNat (encodeList encodeNat) row

/-- Erasing finite edge-bound proofs changes no official row symbol. -/
theorem numericRowStatementWord_toNumeric
    {e : ℕ} (row : Row e) :
    numericRowStatementWord row.toNumeric = encodeRow row := by
  have hports :
      encodeList encodeNat (row.ports.map Fin.val) =
        encodeList (fun edge : Fin e => encodeNat edge.val)
          row.ports := by
    simp [encodeList, List.flatMap_map]
  change encodePair encodeNat (encodeList encodeNat)
      (row.label, row.ports.map Fin.val) =
    encodePair encodeNat
      (encodeList (fun edge : Fin e => encodeNat edge.val))
      (row.label, row.ports)
  simp [encodePair, hports]

/-- The exact row-word adapter from bitized component words. -/
noncomputable def numericRowPairWitness :
    Turing.TM2ComputableInPolyTime
      (prodBitEncoding bitizedNaturalEncoding
        bitizedNaturalListEncoding).encode
      alphabetWordBitEncoding.encode
      numericRowStatementWord where
  tm := RecoveryPairMachine.pairWitness.tm
  inputAlphabet := RecoveryPairMachine.pairWitness.inputAlphabet
  outputAlphabet := RecoveryPairMachine.pairWitness.outputAlphabet
  time := RecoveryPairMachine.pairWitness.time
  outputsFun row := by
    rcases row with ⟨label, ports⟩
    have h := RecoveryPairMachine.pairWitness.outputsFun
      (encodeNat label, encodeList encodeNat ports)
    have hword :
        encodePair id id
          (encodeNat label, encodeList encodeNat ports) =
        numericRowStatementWord (label, ports) := by
      simp [encodePair, numericRowStatementWord]
    simp only [id_eq] at h
    rw [hword] at h
    simpa [numericRowStatementWord,
      bitizedNaturalEncoding, bitizedNaturalListEncoding,
      bitizedEncoding_encode, alphabetWordBitEncoding,
      prodBitEncoding_encode] using h

/-- The pair adapter's result length is linear in its component-word input. -/
theorem numericRowPair_outputSize :
    PolynomialOutputSize
      (prodBitEncoding bitizedNaturalEncoding
        bitizedNaturalListEncoding)
      alphabetWordBitEncoding
      numericRowStatementWord := by
  refine ⟨9, 1, ?_⟩
  intro row
  have hpair := encodePair_length encodeNat
    (encodeList encodeNat) row
  simp only [numericRowStatementWord,
    alphabetWordBitEncoding_size,
    prodBitEncoding_size,
    bitizedNaturalEncoding, bitizedNaturalListEncoding,
    bitizedEncoding_size, pow_one]
  omega

/-- First serialize the numeric components, then insert their statement
pair punctuation with a finite TM2. -/
noncomputable def numericRowSerializerProgram :
    Program NumericRow (List Alphabet)
      numericRowBitEncoding alphabetWordBitEncoding :=
  ({ run := numericRowStatementWord
     outputSize := numericRowPair_outputSize
     polytime := ⟨numericRowPairWitness⟩ } :
      Program NumericRow (List Alphabet)
        (prodBitEncoding bitizedNaturalEncoding
          bitizedNaturalListEncoding)
        alphabetWordBitEncoding).comp
    (naturalToBitizedProgram.parallel
      naturalListSerializerProgram)

@[simp] theorem numericRowSerializerProgram_run
    (row : NumericRow) :
    numericRowSerializerProgram.run row =
      numericRowStatementWord row := by
  rcases row with ⟨label, ports⟩
  simp [numericRowSerializerProgram,
    naturalToBitizedProgram,
    naturalListSerializerProgram_run]

/-- A bitized list of arbitrary complete statement words can be written by
the generalized finite framed-list scanner. -/
noncomputable def statementWordListSerializerProgram :
    Program (List (List Alphabet)) (List Alphabet)
      (listBitEncoding alphabetWordBitEncoding)
      alphabetWordBitEncoding where
  run := encodeList id
  outputSize := by
    refine ⟨3, 1, ?_⟩
    intro words
    have hlength :=
      ListDeserializer.statementList_length_le_framed
        alphabetWordBitEncoding id (fun _ => rfl) words
    simp only [alphabetWordBitEncoding_size, pow_one]
    omega
  polytime := by
    let witness :=
      ListDeserializer.framedToBitizedAnyWitness
        alphabetWordBitEncoding id (fun _ => rfl)
    exact ⟨{
      tm := witness.tm
      inputAlphabet := witness.inputAlphabet
      outputAlphabet := witness.outputAlphabet
      time := witness.time
      outputsFun words := by
        simpa [alphabetWordBitEncoding] using
          witness.outputsFun words }⟩

/-- Complete official serialization of one side's ordered numeric rows. -/
noncomputable def numericRowListSerializerProgram :
    Program (List NumericRow) (List Alphabet)
      (listBitEncoding numericRowBitEncoding)
      alphabetWordBitEncoding :=
  (statementWordListSerializerProgram.comp
    (mapFramedList numericRowSerializerProgram)).transport
      (encodeList numericRowStatementWord)
      (fun rows => by
        simp [statementWordListSerializerProgram,
          encodeList, List.flatMap_map])

/-- The side serializer's mathematical word is exactly the statement's
ordered row-list word after finite-index proof erasure. -/
theorem numericRowListStatementWord_toNumeric
    {e : ℕ} (rows : List (Row e)) :
    encodeList numericRowStatementWord
        (rows.map Row.toNumeric) =
      encodeList encodeRow rows := by
  simp [encodeList, List.flatMap_map,
    numericRowStatementWord_toNumeric]

end Undec.Core.Holant.Bridge
