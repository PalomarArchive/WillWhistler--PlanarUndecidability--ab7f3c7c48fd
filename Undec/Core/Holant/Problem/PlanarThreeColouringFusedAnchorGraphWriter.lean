module

public import Undec.Core.Holant.Problem.PlanarThreeColouringFusedAnchorNumberedGraph
public import Undec.Core.Holant.Problem.CountingOneInThreeCrossoverPublicSplice
public import Undec.Core.Holant.Problem.CountingUnaryCountTranscoder
public import Undec.Core.Holant.Problem.CountingCircuitFieldsSerializer
public import Undec.Core.Holant.Problem.CountingOneInThreeHardness
public import Undec.Core.Holant.Complexity.EncodingTransport
public import Undec.Core.Holant.Complexity.Structured.FixedProgramList
public import Undec.Core.Holant.Complexity.Structured.NaturalMultiplication
public import Undec.Core.Holant.Complexity.Structured.FramedListFlatten
public import Undec.Core.Holant.Complexity.Structured.FramedListEnumerate
public import Undec.Core.Holant.Complexity.Structured.UnaryBoundedConversion
public import Undec.Core.Holant.Complexity.Structured.UnaryArithmetic
public import Undec.Core.Holant.Complexity.Structured.UnaryRange
public import Undec.Core.Holant.Complexity.Structured.FramedListMap
public import Undec.Core.Holant.Complexity.Structured.RetainedWordRow

/-!
# Source-paid numeric writer for the fused-anchor graph

This module builds the complete numeric endpoint stream from the
public unary-width and clause triples of a positive one-in-three
formula. The source representation is parsed by its actual public
word scanner. Every arithmetic and row operation is a proof-carrying
standard-TM2 `Program`.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.FusedAnchorGraphWriter

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Bridge
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "Row" => listBitEncoding N
local notation "NN" => prodBitEncoding N N
local notation "Clause" => ℕ × ℕ × ℕ
local notation "Triple" => prodBitEncoding N NN
local notation "Clauses" => listBitEncoding Triple
local notation "U" => ThreeCNF.bitizedUnaryCountEncoding
local notation "Source" =>
  OneInThreePublicEncoding.bitizedFields
local notation "LocalInput" => prodBitEncoding NN Triple

private noncomputable def width :
    Program ((ℕ × ℕ) × Clause) ℕ LocalInput N :=
  (projectFirst N N).comp (projectFirst NN Triple)

private noncomputable def rowIndex :
    Program ((ℕ × ℕ) × Clause) ℕ LocalInput N :=
  (projectSecond N N).comp (projectFirst NN Triple)

private noncomputable def clause :
    Program ((ℕ × ℕ) × Clause) Clause LocalInput Triple :=
  projectSecond NN Triple

private noncomputable def clause0 :
    Program ((ℕ × ℕ) × Clause) ℕ LocalInput N :=
  (projectFirst N NN).comp clause

private noncomputable def clause1 :
    Program ((ℕ × ℕ) × Clause) ℕ LocalInput N :=
  ((projectFirst N N).comp (projectSecond N NN)).comp clause

private noncomputable def clause2 :
    Program ((ℕ × ℕ) × Clause) ℕ LocalInput N :=
  ((projectSecond N N).comp (projectSecond N NN)).comp clause

private noncomputable def addConstant (value : ℕ) :
    Program ℕ ℕ N N :=
  add.comp ((Program.identity N).fanout (constant N N value))

private noncomputable def privateBase :
    Program ((ℕ × ℕ) × Clause) ℕ LocalInput N :=
  add.comp
    (((addConstant 3).comp width).fanout
      (multiplication.comp
        (rowIndex.fanout (constant LocalInput N 5))))

/-- Source numeric index of one local clause vertex. -/
def rawClauseVertex (input : (ℕ × ℕ) × Clause)
    (index : Fin 11) : ℕ :=
  let n := input.1.1
  let row := input.1.2
  let cl := input.2
  match index.val with
  | 0 => 0 | 1 => 1 | 2 => 2
  | 3 => 3 + cl.1
  | 4 => 3 + cl.2.1
  | 5 => 3 + cl.2.2
  | k => 3 + n + row * 5 + (k - 6)

/-- Every one of the eleven local numeric vertex operations is an
actual finite composition of standard-TM2 arithmetic programs. -/
private noncomputable def localVertex (index : Fin 11) :
    Program ((ℕ × ℕ) × Clause) ℕ LocalInput N :=
  if h : index.val < 3 then
    constant LocalInput N index.val
  else if h : index.val < 6 then
    (addConstant 3).comp
      ((![clause0, clause1, clause2] : Fin 3 →
        Program ((ℕ × ℕ) × Clause) ℕ LocalInput N)
          ⟨index.val - 3, by omega⟩)
  else
    (addConstant (index.val - 6)).comp privateBase

@[simp] private theorem localVertex_run
    (input : (ℕ × ℕ) × Clause) (index : Fin 11) :
    (localVertex index).run input = rawClauseVertex input index := by
  fin_cases index <;>
    simp [localVertex, rawClauseVertex, privateBase,
      width, rowIndex, clause0, clause1, clause2,
      clause, addConstant, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- The fixed 34 local endpoint printers, in the exact order of
`oneInThreeClauseEdge`. -/
private noncomputable def localEdgePrograms :
    List (Program ((ℕ × ℕ) × Clause) ℕ LocalInput N) :=
  (List.finRange 17).flatMap fun edge =>
    [localVertex (oneInThreeClauseEdge edge).1,
     localVertex (oneInThreeClauseEdge edge).2]

/-- One physical clause row produces its 34 numeric endpoint values. -/
@[no_expose]
noncomputable def clauseEndpoints :
    Program ((ℕ × ℕ) × Clause) (List ℕ) LocalInput Row :=
  listFixedPrograms LocalInput N localEdgePrograms

def rawClauseEndpoints (input : (ℕ × ℕ) × Clause) : List ℕ :=
  (List.finRange 17).flatMap fun edge =>
    [rawClauseVertex input (oneInThreeClauseEdge edge).1,
     rawClauseVertex input (oneInThreeClauseEdge edge).2]

@[simp] theorem clauseEndpoints_run (input : (ℕ × ℕ) × Clause) :
    clauseEndpoints.run input = rawClauseEndpoints input := by
  simp [clauseEndpoints, localEdgePrograms, rawClauseEndpoints,
    List.map_flatMap, localVertex_run]

/-- Guard each source variable by one edge to anchor vertex `1`.
The input width is unary, so every emitted vertex record is paid for. -/
@[no_expose]
noncomputable def guardEndpoints :
    Program ℕ (List ℕ) unaryNatBitEncoding Row :=
  (flattenFramedList N).comp
    ((mapFramedList
      (listFixedPrograms N N [addConstant 3, constant N N 1])).comp
        unaryRange)

@[simp] theorem guardEndpoints_run (n : ℕ) :
    guardEndpoints.run n =
      (List.range n).flatMap (fun index => [3 + index, 1]) := by
  simp only [guardEndpoints, Program.comp_run, flattenFramedList_run,
    mapFramedList_run, unaryRange_run, List.flatMap]
  congr 1
  apply List.map_congr_left
  intro index _
  simp [addConstant, Nat.add_comm]

/-- Enumerate the physical clause frames, retain the source width,
print each 34-endpoint local block, then flatten those blocks. -/
noncomputable def allClauseEndpoints :
    Program (ℕ × List Clause) (List ℕ)
      (prodBitEncoding N Clauses) Row :=
  (flattenFramedList N).comp
    ((retainedWordRow
      (clauseEndpoints.comp (associateLeftProduct N N Triple))).comp
      ((Program.identity N).parallel (enumerateFramedList Triple)))

@[simp] theorem allClauseEndpoints_run
    (n : ℕ) (clauses : List Clause) :
    allClauseEndpoints.run (n, clauses) =
      (clauses.mapIdx (fun row cl => rawClauseEndpoints ((n, row), cl))).flatten := by
  simp [allClauseEndpoints, List.mapIdx_eq_zipIdx_map,
    List.map_map, Function.comp_def]

/-- The exact numeric endpoint sequence emitted for a raw formula. -/
def rawEndpoints (input : ℕ × List Clause) : List ℕ :=
  [0, 1, 0, 2, 1, 2] ++
  (List.range input.1).flatMap (fun index => [3 + index, 1]) ++
  (input.2.mapIdx (fun row cl => rawClauseEndpoints ((input.1, row), cl))).flatten

/-- Produce the complete endpoint sequence from parsed fields. -/
noncomputable def parsedEndpoints :
    Program (ℕ × List Clause) (List ℕ)
      (prodBitEncoding U Clauses) Row := by
  let n := projectFirst U Clauses
  let clauses := projectSecond U Clauses
  let guards := guardEndpoints.comp (PublicUnaryCount.toFramed.comp n)
  let clauseBlocks :=
    allClauseEndpoints.comp
      ((PublicUnaryCount.toBinary.comp n).fanout clauses)
  let tail := (appendFramedList N).comp (guards.fanout clauseBlocks)
  let anchor := constant (prodBitEncoding U Clauses) Row [0, 1, 0, 2, 1, 2]
  exact (appendFramedList N).comp (anchor.fanout tail)

@[simp] theorem parsedEndpoints_run (input : ℕ × List Clause) :
    parsedEndpoints.run input = rawEndpoints input := by
  rcases input with ⟨n, clauses⟩
  simp [parsedEndpoints, rawEndpoints]

/-- Source-paid endpoint writer, beginning at the actual public
positive-one-in-three formula word. -/
noncomputable def publicEndpoints :
    Program (ℕ × List Clause) (List ℕ) Source Row :=
  parsedEndpoints.comp OneInThreeCrossoverPublicSplice.formulaFields

@[simp] theorem publicEndpoints_run (input : ℕ × List Clause) :
    publicEndpoints.run input = rawEndpoints input := by
  rcases input with ⟨n, clauses⟩
  simp [publicEndpoints]

/-- The public vertex count is written in unary. The five vertices
per clause are paid for by the fivefold use of the physical clause
count, itself obtained by scanning the framed clause list. -/
noncomputable def parsedVertexCount :
    Program (ℕ × List Clause) ℕ
      (prodBitEncoding U Clauses) U := by
  let n := PublicUnaryCount.toFramed.comp (projectFirst U Clauses)
  let m := (framedListLengthUnary Triple).comp
    (projectSecond U Clauses)
  let twoM := addUnary.comp (m.fanout m)
  let fourM := addUnary.comp (twoM.fanout twoM)
  let fiveM := addUnary.comp (fourM.fanout m)
  let base := addUnary.comp (n.fanout fiveM)
  let three := constant (prodBitEncoding U Clauses) unaryNatBitEncoding 3
  exact PublicUnaryCount.FramedToPublic.toPublic.comp
    (addUnary.comp (three.fanout base))

@[simp] theorem parsedVertexCount_run (input : ℕ × List Clause) :
    parsedVertexCount.run input = 3 + (input.1 + input.2.length * 5) := by
  rcases input with ⟨n, clauses⟩
  simp [parsedVertexCount]
  omega

/-- The complete graph fields from the exact public source word. -/
noncomputable def publicGraphFields :
    Program (ℕ × List Clause) (ℕ × List ℕ)
      Source (prodBitEncoding U Row) :=
  (parsedVertexCount.fanout parsedEndpoints).comp
    OneInThreeCrossoverPublicSplice.formulaFields

@[simp] theorem publicGraphFields_run (input : ℕ × List Clause) :
    publicGraphFields.run input =
      (3 + (input.1 + input.2.length * 5), rawEndpoints input) := by
  rcases input with ⟨n, clauses⟩
  simp [publicGraphFields]

/-- Print the official unary-count/numeric-endpoint graph word.
All intermediate data and the output are covered by structured
standard-TM2 polynomial-time certificates. -/
noncomputable def publicGraphWord :
    Program (ℕ × List Clause) (List Alphabet)
      Source alphabetWordBitEncoding :=
  (CircuitFieldsSerializer.pairWords.comp
    (CircuitFieldsSerializer.unaryWord.parallel
      CircuitFieldsSerializer.naturalListWord)).comp
        publicGraphFields

@[simp] theorem publicGraphWord_run (input : ℕ × List Clause) :
    publicGraphWord.run input =
      encodePair ThreeCNF.encodeUnaryCount (encodeList encodeNat)
        (3 + (input.1 + input.2.length * 5), rawEndpoints input) := by
  rcases input with ⟨n, clauses⟩
  simp [publicGraphWord, publicGraphFields_run,
    CircuitFieldsSerializer.pairWords_run,
    CircuitFieldsSerializer.unaryWord,
    CircuitFieldsSerializer.naturalListWord, encodePair]

private theorem numeric_anchor
    (formula : PositiveOneInThreeCNF) (index : Fin 3) :
    (fusedAnchorNumericEquiv formula
      (.anchor formula index)).val = index.val := by
  change (Fin.castAdd
    (formula.varCount + formula.clauses.length * 5) index).val = index.val
  rfl

private theorem numeric_variable
    (formula : PositiveOneInThreeCNF)
    (index : Fin formula.varCount) :
    (fusedAnchorNumericEquiv formula
      (.varVertex formula index)).val = 3 + index.val := by
  change (Fin.natAdd 3
    (Fin.castAdd (formula.clauses.length * 5) index)).val =
      3 + index.val
  rfl

private theorem numeric_private
    (formula : PositiveOneInThreeCNF)
    (row : Fin formula.clauses.length) (index : Fin 5) :
    (fusedAnchorNumericEquiv formula
      (.privateVertex formula row index)).val =
        3 + formula.varCount + row.val * 5 + index.val := by
  change (Fin.natAdd 3
    (Fin.natAdd formula.varCount (finProdFinEquiv (row, index)))).val =
      3 + formula.varCount + row.val * 5 + index.val
  simp [finProdFinEquiv]
  omega

private theorem numeric_clause_vertex
    (formula : PositiveOneInThreeCNF)
    (row : Fin formula.clauses.length) (index : Fin 11) :
    (fusedAnchorNumericEquiv formula
      (fusedAnchorClauseVertex formula row index)).val =
    rawClauseVertex
      ((formula.varCount, row.val),
        OneInThreeWordProgram.rawClause (formula.clauses.get row))
      index := by
  fin_cases index <;>
    simp [fusedAnchorClauseVertex, rawClauseVertex,
      PositiveOneInThreeCNF.rowVariable,
      OneInThreeWordProgram.rawClause,
      numeric_anchor, numeric_variable, numeric_private,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- The structured writer's numeric endpoint stream is exactly the
canonical edge-list graph's official endpoint stream. -/
theorem rawEndpoints_typed (formula : PositiveOneInThreeCNF) :
    rawEndpoints
        (formula.varCount,
          formula.clauses.map OneInThreeWordProgram.rawClause) =
      (fusedAnchorNumberedGraph formula).numericEndpoints := by
  have hguard :
      (List.range formula.varCount).flatMap
          (fun index => [3 + index, 1]) =
        (List.finRange formula.varCount).flatMap
          (fun index => [3 + index.val, 1]) := by
    rw [← List.map_coe_finRange_eq_range]
    rw [List.flatMap_map]
  have hrows :
      ((formula.clauses.map OneInThreeWordProgram.rawClause).mapIdx
        (fun row cl => rawClauseEndpoints ((formula.varCount, row), cl))) =
      (List.finRange formula.clauses.length).map
        (fun row => rawClauseEndpoints
          ((formula.varCount, row.val),
            OneInThreeWordProgram.rawClause (formula.clauses.get row))) := by
    simp [List.mapIdx_eq_ofFn, List.ofFn_eq_map]
  simp [rawEndpoints, NumberedThreeColouringGraph.numericEndpoints,
    fusedAnchorNumberedGraph, fusedAnchorNumericEdges,
    fusedAnchorEdges, List.map_flatMap, List.flatMap_map,
    numeric_anchor, numeric_variable, hguard, hrows]
  change (List.finRange formula.clauses.length).flatMap
      (fun row => rawClauseEndpoints
        ((formula.varCount, row.val),
          OneInThreeWordProgram.rawClause (formula.clauses.get row))) = _
  rw [List.flatMap_assoc]
  apply List.flatMap_congr
  intro row _
  rw [List.flatMap_map]
  apply List.flatMap_congr
  intro edge _
  simp [numeric_clause_vertex]

/-- The full physical writer emits the exact official graph word,
including every isolated source variable and every repeated clause
occurrence. -/
theorem publicGraphWord_typed
    (formula : PositiveOneInThreeCNF) :
    publicGraphWord.run
      (formula.varCount,
        formula.clauses.map OneInThreeWordProgram.rawClause) =
      (fusedAnchorNumberedGraph formula).encode := by
  rw [publicGraphWord_run]
  simp [NumberedThreeColouringGraph.encode,
    fusedAnchorNumberedGraph_vertexCount,
    rawEndpoints_typed]

private def rawFields (formula : PositiveOneInThreeCNF) :
    ℕ × List Clause :=
  (formula.varCount,
    formula.clauses.map OneInThreeWordProgram.rawClause)

private theorem rawFields_encode (formula : PositiveOneInThreeCNF) :
    (Source).encode (rawFields formula) =
      PositiveOneInThreeHardness.targetEncoding.encode formula := by
  have hword := OneInThreeWordProgram.word_typed formula
  have hfields : OneInThreePublicEncoding.fieldsWord
      (rawFields formula) = formula.encode := by
    change OneInThreeWordProgram.word.run
      (formula.varCount,
        formula.clauses.map OneInThreeWordProgram.rawClause) =
          formula.encode
    exact hword
  change encodeAlphabetWord
      (OneInThreePublicEncoding.fieldsWord (rawFields formula)) =
    encodeAlphabetWord formula.encode
  exact congrArg encodeAlphabetWord hfields

/-- The source-paid word writer transported to the actual typed
positive-one-in-three input and its official public encoding. -/
@[no_expose]
noncomputable def typedGraphWord :
    Program PositiveOneInThreeCNF (List Alphabet)
      PositiveOneInThreeHardness.targetEncoding
      alphabetWordBitEncoding := by
  let output := fun formula : PositiveOneInThreeCNF =>
    publicGraphWord.run (rawFields formula)
  exact {
    run := output
    outputSize := PolynomialOutputSize.transport_encoding
      rawFields output rawFields_encode (fun _ => rfl)
        publicGraphWord.outputSize
    polytime := PolytimeComputable.transport_encoding
      rawFields output rawFields_encode (fun _ => rfl)
        publicGraphWord.polytime }

@[simp] theorem typedGraphWord_run (formula : PositiveOneInThreeCNF) :
    typedGraphWord.run formula =
      (fusedAnchorNumberedGraph formula).encode := by
  exact publicGraphWord_typed formula

end Undec.Core.Holant.Problem.FusedAnchorGraphWriter
