module

public import Undec.Core.Holant.Bridge.PottsSourceOrderedPortRowsSemantics
public import Undec.Core.Holant.Bridge.ChallengeRawCodeSerializer
public import Undec.Core.Holant.Bridge.ChallengeAlphabetMachine
public import Undec.Core.Holant.Bridge.ChallengeAlphabetDecodeMachine
public import Undec.Core.Holant.Complexity.Structured.FramedListEnumerate
public import Undec.Core.Holant.Complexity.Structured.FramedListLength
public import Undec.Core.Holant.Complexity.Structured.FramedListSingleton
public import Undec.Core.Holant.Source.MapCanonicalOrbitRows

/-! A source-paid writer for the signed Potts query in Theorem 9.20. -/

@[expose] public section

namespace Undec.IntegerFiveValues

open Undec.Core.Holant
open Undec.Core.Holant.Bridge
open Undec.Core.Holant.Problem
open Undec.Core.Holant.Source
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Statement (NumericCode NumericRow numericCodeBitEncoding numericRowBitEncoding)

local notation "N" => natBitEncoding
local notation "NL" => listBitEncoding N
local notation "NN" => prodBitEncoding N N
local notation "NR" => numericRowBitEncoding
local notation "NRL" => listBitEncoding NR
local notation "Input" => pottsInputBitEncoding
local notation "DartInput" => prodBitEncoding N NN

private noncomputable def pairingProgram : Program PlanarPottsInput (List ℕ) Input NL :=
  (projectSecond NL NL).comp pottsBitizedSourceTablesProgram

private noncomputable def dartCountProgram : Program PlanarPottsInput ℕ Input N :=
  (lengthFramedList N).comp pairingProgram

@[simp] private theorem dartCountProgram_run (input : PlanarPottsInput) :
    dartCountProgram.run input = input.val.dartCount := by
  simp [dartCountProgram, pairingProgram, Potts.numericPottsTables]

private noncomputable def numberedDarts : Program PlanarPottsInput (List (ℕ × ℕ)) Input (listBitEncoding NN) :=
  (enumerateFramedList N).comp pairingProgram

@[simp] private theorem numberedDarts_run (input : PlanarPottsInput) :
    numberedDarts.run input = (List.finRange input.val.dartCount).map
      (fun d => (d.val, (input.val.pairing d).val)) := by
  simp [numberedDarts, pairingProgram, Potts.numericPottsTables, List.mapIdx_eq_ofFn, List.ofFn_eq_map]

private noncomputable def twoEntries {X : Type} {enc : BitEncoding X}
    (first second : Program X ℕ enc N) : Program X (List ℕ) enc NL :=
  (appendFramedList N).comp (((singletonFramedList N).comp first).fanout ((singletonFramedList N).comp second))

@[simp] private theorem twoEntries_run {X : Type} {enc : BitEncoding X}
    (first second : Program X ℕ enc N) (input : X) :
    (twoEntries first second).run input = [first.run input, second.run input] := by
  simp [twoEntries]

private noncomputable def cubicRowProgram (label : ℕ) : Program (ℕ × (ℕ × ℕ)) NumericRow DartInput NR := by
  let size := projectFirst N NN
  let dart := (projectFirst N N).comp (projectSecond N NN)
  let second := add.comp (size.fanout dart)
  let third := add.comp (size.fanout second)
  let ports := (appendFramedList N).comp (((singletonFramedList N).comp dart).fanout (twoEntries second third))
  exact (constant DartInput N label).fanout ports

@[simp] private theorem cubicRowProgram_run (label size dart partner : ℕ) :
    (cubicRowProgram label).run (size, dart, partner) = (label, [dart, size + dart, 2 * size + dart]) := by
  simp [cubicRowProgram, add_run, two_mul, add_assoc]

private noncomputable def pairRowProgram : Program (ℕ × (ℕ × ℕ)) NumericRow DartInput NR := by
  let size := projectFirst N NN
  let darts := projectSecond N NN
  let twice := add.comp (size.fanout size)
  let first := add.comp (size.fanout ((projectFirst N N).comp darts))
  let second := add.comp (twice.fanout ((projectSecond N N).comp darts))
  exact (constant DartInput N 0).fanout (twoEntries first second)

@[simp] private theorem pairRowProgram_run (size dart partner : ℕ) :
    pairRowProgram.run (size, dart, partner) = (0, [size + dart, 2 * size + partner]) := by
  simp [pairRowProgram, add_run, two_mul]

private noncomputable def rowsForDarts (row : Program (ℕ × (ℕ × ℕ)) NumericRow DartInput NR) :
    Program PlanarPottsInput (List NumericRow) Input NRL :=
  (retainedWordRow row).comp (dartCountProgram.fanout numberedDarts)

private theorem rowsForDarts_run (row : Program (ℕ × (ℕ × ℕ)) NumericRow DartInput NR)
    (input : PlanarPottsInput) : (rowsForDarts row).run input =
      (List.finRange input.val.dartCount).map (fun d => row.run (input.val.dartCount, d.val, (input.val.pairing d).val)) := by
  simp [rowsForDarts, List.map_map, Function.comp_def]

private noncomputable def vertexRowsProgram : Program PlanarPottsInput (List NumericRow) Input NRL :=
  (mapFramedList ((constant NL N 0).fanout (Program.identity NL))).comp pottsSourceOrderedPortRowsProgram

private theorem vertexRowsProgram_run (input : PlanarPottsInput) : vertexRowsProgram.run input =
    (input.val.canonicalOrderedRowsCertificate input.property.1).rows.map (fun ports => (0, ports.map Fin.val)) := by
  simp only [vertexRowsProgram, Program.comp_run, mapFramedList_run, Program.fanout_run, constant_run,
    Program.identity_run, pottsSourceOrderedPortRowsProgram_correct, MapCode.canonicalOrderedRowsCertificate,
    canonicalOrbitRows, canonicalOrbitSeeds, List.map_map, Function.comp_def]
  have effect : input.val.rotation = ⇑(input.val.rotationPermutation input.property.1) :=
    funext (fun d => (input.val.rotationPermutation_apply input.property.1 d).symm)
  rw [effect]
  simp only [Fin.ext_iff]

/-- The numeric incidence tables printed for a graph: triples on the left,
the original cyclic vertex rows on the right, followed by the internal wires. -/
noncomputable def cubicQueryNumeric (label : ℕ) (input : PlanarPottsInput) : NumericCode :=
  let D := input.val.dartCount
  let left := (List.finRange D).map (fun d => (label, [d.val, D + d.val, 2 * D + d.val]))
  let vertex := (input.val.canonicalOrderedRowsCertificate input.property.1).rows.map (fun ports => (0, ports.map Fin.val))
  let pairs := (List.finRange D).map (fun d => (0, [D + d.val, 2 * D + (input.val.pairing d).val]))
  (3 * D, left, vertex ++ pairs)

/-- The two source tables pay for every output row and all the binary arithmetic. -/
@[no_expose]
noncomputable def cubicQueryNumericProgram (label : ℕ) : Program PlanarPottsInput NumericCode Input numericCodeBitEncoding := by
  let twoDarts := add.comp (dartCountProgram.fanout dartCountProgram)
  let edgeCount := add.comp (twoDarts.fanout dartCountProgram)
  let left := rowsForDarts (cubicRowProgram label)
  let right := (appendFramedList NR).comp (vertexRowsProgram.fanout (rowsForDarts pairRowProgram))
  exact edgeCount.fanout (left.fanout right)

@[simp] theorem cubicQueryNumericProgram_run (label : ℕ) (input : PlanarPottsInput) :
    (cubicQueryNumericProgram label).run input = cubicQueryNumeric label input := by
  simp [cubicQueryNumericProgram, cubicQueryNumeric, rowsForDarts_run, vertexRowsProgram_run, add_run]
  omega

/-- The official query word with the three-bit alphabet encoding. -/
noncomputable def cubicQueryWordProgram (label : ℕ) :
    Program PlanarPottsInput (List Statement.Alphabet) Input alphabetWordBitEncoding :=
  numericRawCodeSerializerProgram.comp (cubicQueryNumericProgram label)

@[simp] theorem cubicQueryWordProgram_run (label : ℕ) (input : PlanarPottsInput) :
    (cubicQueryWordProgram label).run input = numericRawCodeStatementWord (cubicQueryNumeric label input) := by
  simp [cubicQueryWordProgram, numericRawCodeSerializerProgram]

/-- The physical machine takes and returns the literal official alphabet words. -/
theorem cubicQueryWord_write_polytime (label : ℕ) :
    Nonempty (Turing.TM2ComputableInPolyTime encodePlanarPottsInput id
      (fun input => numericRawCodeStatementWord (cubicQueryNumeric label input))) := by
  have pre := AlphabetMachine.bitizeOutputWitness encodePlanarPottsInput encodePlanarPottsInput_injective
  have post := AlphabetDecodeMachine.decodeWordPolytimeWitness
  have first := TM2OutputSize.comp_polytime_witnesses ⟨pre⟩ (cubicQueryWordProgram label).polytime
  have middle : Nonempty (Turing.TM2ComputableInPolyTime encodePlanarPottsInput encodeAlphabetWord
      (fun input => numericRawCodeStatementWord (cubicQueryNumeric label input))) := by
    have run : (cubicQueryWordProgram label).run =
        fun input => numericRawCodeStatementWord (cubicQueryNumeric label input) :=
      funext (cubicQueryWordProgram_run label)
    simpa [alphabetWordBitEncoding, Function.comp_def, run] using first
  simpa only [Function.comp_id, Function.id_comp] using TM2OutputSize.comp_polytime_witnesses middle ⟨post⟩

end Undec.IntegerFiveValues
