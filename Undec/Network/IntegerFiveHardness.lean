module

public import Undec.Network.IntegerFiveQueryEncoding
public import Undec.Network.IntegerFiveQueryValue
public import Undec.Network.PresentationHardness
public import Undec.Statement.Complexity
public import Undec.Core.Holant.Bridge.PottsCanonicalGraphCodeValue
public import Undec.Core.Holant.Bridge.PottsSeriesFactorProgram
public import Undec.Core.Holant.Bridge.PottsThickeningPublicEncoding
public import Undec.Core.Holant.Problem.NumberedThreeColouringHuntSharpAnchor

/-! The signed Potts reduction to the integer cubic constraint, with
costed query writing and exact recovery in the presented field. -/

@[expose] public section

namespace Undec.IntegerFiveValues

open Core.Holant Core.Holant.Bridge Core.Holant.Complexity Core.Holant.Complexity.Structured
open Core.Holant.Problem Core.Holant.Reduction.Exact
open scoped BigOperators

variable (P : Presentation 5) (mode : P.palette.equalities = true) (right : P.palette.right = [])
variable (j : Fin P.palette.left.length) (signature : P.palette.left.get j = cubicTensor P.K)

/-- The official one-query target for a signed Potts evaluation. -/
noncomputable def cubicQuery (input : PlanarPottsInput) : PlaneInput P :=
  ⟨cubicQueryCode j.val input, rfl, cubicQueryCode_wellFormed mode right j signature input,
    cubicQueryCode_isPlane mode right j signature input⟩

private theorem query_singleton_polytime :
    Nonempty (Turing.TM2ComputableInPolyTime encodePlanarPottsInput
      (Statement.encodeList (encodePlaneInput P)) (fun input => [cubicQuery P mode right j signature input])) := by
  let Q := bitizedEncoding (encodePlaneInput P) (encodePlaneInput_injective P)
  have hbit : PolytimeComputable pottsInputBitEncoding Q (cubicQuery P mode right j signature) := by
    apply PolytimeComputable.transport_encoding (inputMap := id)
      (function := cubicQuery P mode right j signature) (raw := (cubicQueryWordProgram j.val).polytime)
    · intro _
      rfl
    · intro input
      exact congrArg encodeAlphabetWord (cubicQueryWordProgram_correct j.val input)
  have hsource : Nonempty (Turing.TM2ComputableInPolyTime encodePlanarPottsInput
      pottsInputBitEncoding.encode (id : PlanarPottsInput → PlanarPottsInput)) :=
    ⟨AlphabetMachine.bitizeOutputWitness encodePlanarPottsInput encodePlanarPottsInput_injective⟩
  have hplane := TM2OutputSize.comp_polytime_witnesses hsource hbit
  have hframed := TM2OutputSize.comp_polytime_witnesses hplane (singletonFramedList Q).polytime
  have hpublic := TM2OutputSize.comp_polytime_witnesses hframed
    (framedListToStatementPolynomialTime Q (encodePlaneInput P) (fun _ => rfl))
  simpa only [singletonFramedList_run, Function.comp_def, id_eq] using hpublic

private noncomputable def signedRecoveryBitProgram :
    Program (PlanarPottsInput × List P.K) P.K
      (prodBitEncoding pottsInputBitEncoding (listBitEncoding (valueBitEncoding P.toHolant)))
      (valueBitEncoding P.toHolant) := by
  let V := valueBitEncoding P.toHolant
  let L := listBitEncoding V
  let I := prodBitEncoding pottsInputBitEncoding L
  let adapters := presentationValueEncodingAdapters P.toHolant
  let markers := pottsSourceEdgeMarkersProgram.comp (projectFirst pottsInputBitEncoding L)
  let scale := P.toHolant.fieldPowerMarkersProgram.comp
    ((constant I P.toHolant.bitEncoding (-3)).fanout markers)
  let first := (selectFramedListGetD V 0).comp
    ((constant I natBitEncoding 0).fanout (projectSecond pottsInputBitEncoding L))
  exact adapters.toStatementProgram.comp
    (P.toHolant.divisionProgram.comp ((adapters.toCoordinatesProgram.comp first).fanout scale))

private theorem signedRecoveryBitProgram_run (input : PlanarPottsInput) (answers : List P.K) :
    (signedRecoveryBitProgram P).run (input, answers) =
      answers[0]?.getD 0 / (-3 : P.K) ^ input.val.edgeCount := by
  have hcount : (planarPottsSortedEdgeRepresentatives input.val).length = input.val.edgeCount := by
    rw [planarPottsSortedEdgeRepresentatives_length,
      planarPottsEdgeRepresentatives_card_eq_edgeCount _ input.property.1]
  change answers[0]?.getD 0 /
    (P.toHolant.fieldPowerMarkersProgram.run (-3, pottsSourceEdgeMarkersProgram.run input)) = _
  rw [Statement.Presentation.fieldPowerMarkersProgram_run, pottsSourceEdgeMarkersProgram_run,
    List.length_replicate, hcount]
  rfl

private theorem signedRecovery_polytime :
    Nonempty (Turing.TM2ComputableInPolyTime
      (Statement.encodePair encodePlanarPottsInput (Statement.encodeList (encodeValue P)))
      (encodeValue P) (fun xy : PlanarPottsInput × List P.K =>
        xy.2[0]?.getD 0 / (-3 : P.K) ^ xy.1.val.edgeCount)) := by
  let Q := P.toHolant
  let parseAnswers := bitizedStatementListToFramedProgram
    (Statement.encodeValue Q) (Statement.encodeValue_injective Q)
    (Statement.encodeValueList_injective Q) (wrapped_encodeValue Q)
  let parsePair := parseAnswers.mapSecond pottsInputBitEncoding
  have parse : parsePair.run = (id : PlanarPottsInput × List P.K → _) := by
    funext pair
    cases pair
    rfl
  have wrapped (answers : List P.K) : WrappedBracketWord (encodeList (encodeValue P) answers) :=
    wrapped_encodeList _ answers (fun answer _ => (wrapped_encodeValue Q answer).bracketWord)
  have unpack := WrappedPairUnpacker.bothFields_polytime encodePlanarPottsInput
    (encodeList (encodeValue P)) encodePlanarPottsInput_injective
    (Statement.encodeValueList_injective Q) wrapped_encodePlanarPottsInput wrapped
  have packed := TM2OutputSize.comp_polytime_witnesses unpack parsePair.polytime
  rw [parse] at packed
  have compute := TM2OutputSize.comp_polytime_witnesses packed (signedRecoveryBitProgram P).polytime
  have word := TM2OutputSize.comp_polytime_witnesses compute
    ⟨AlphabetDecodeMachine.unbitizeAnyWitness (encodeValue P)⟩
  obtain ⟨machine⟩ := word
  refine ⟨⟨machine.toTM2ComputableAux, machine.time, fun xy => ?_⟩⟩
  obtain ⟨input, answers⟩ := xy
  have correct := machine.outputsFun (input, answers)
  change Turing.TM2OutputsInTime machine.tm _
    (some (List.map machine.outputAlphabet.invFun
      (encodeValue P ((signedRecoveryBitProgram P).run (input, answers))))) _ at correct
  rw [signedRecoveryBitProgram_run] at correct
  exact correct

private theorem signedGraphAnswer (P : Presentation 5) (input : PlanarPottsInput) :
    (-3 : P.K) ^ input.val.edgeCount * planarPottsQPointValue P.K 3 (-3) input =
      GraphMatrix.value (fun a b : Fin 3 => (-3 : P.K) * (pottsPointMatrix (-3) a b))
        (pottsCanonicalGraphCheckedCodeProgram.run input) := by
  let g := pottsCanonicalGraphCheckedCodeProgram.run input
  have edges : g.val.constraints.length = input.val.edgeCount := by
    unfold g
    rw [pottsCanonicalGraphCheckedCodeProgram_run, pottsCanonicalGraphCheckedCode_eq_ofEdges]
    change ((pottsCanonicalGraphPrintedEdges input).map _).length = _
    rw [List.length_map, (pottsCanonicalGraphPrintedEdges_perm_canonical input).length_eq,
      planarPottsCanonicalEdges_length_eq_representatives, Finset.length_toList,
      planarPottsEdgeRepresentatives_card_eq_edgeCount _ input.property.1]
  rw [planarPottsQPointValue_eq_printedGraphMatrix]
  change (-3 : P.K) ^ input.val.edgeCount * GraphMatrix.value (pottsPointMatrix (q := 3) (-3)) g = _
  rw [GraphMatrix.value_eq_sum, GraphMatrix.value_eq_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have scale : (-3 : P.K) ^ g.val.constraints.length = (-3 : P.K) ^ input.val.edgeCount :=
    congrArg (fun k => (-3 : P.K) ^ k) edges
  rw [scale]

private theorem query_responseLengthBound :
    ∃ bound : Polynomial ℕ, ∀ input : PlanarPottsInput,
      (Statement.encodeList (encodeValue P) [holant P.palette (cubicQuery P mode right j signature input).val]).length ≤
        bound.eval (encodePlanarPottsInput input).length := by
  let M : Fin 3 → Fin 3 → P.K := fun a b => (-3 : P.K) * pottsPointMatrix (-3) a b
  let graphs := (singletonFramedList GraphMatrix.bitEncoding).comp pottsCanonicalGraphCheckedCodeProgram
  obtain ⟨constant, exponent, hgraph⟩ := graphs.outputSize
  let coeff := GraphMatrix.graphResponseFactor P.toHolant M * constant
  let bound : Polynomial ℕ := Polynomial.C (4 * coeff) *
    (Polynomial.C 3 * Polynomial.X + Polynomial.C 1) ^ exponent
  refine ⟨bound, fun input => ?_⟩
  have run : graphs.run input = [pottsCanonicalGraphCheckedCodeProgram.run input] := rfl
  have answer : [holant P.palette (cubicQuery P mode right j signature input).val] =
      (graphs.run input).map (GraphMatrix.value M) := by
    rw [run, List.map_singleton]
    congr 1
    exact (cubicQueryCode_value mode right j signature input).trans (signedGraphAnswer P input)
  rw [answer]
  let E := listBitEncoding P.toHolant.bitEncoding
  have sourceSize : pottsInputBitEncoding.size input = 3 * (encodePlanarPottsInput input).length := by
    simp [pottsInputBitEncoding, bitizedEncoding_size]
  have size := Nat.mul_le_mul_left (GraphMatrix.graphResponseFactor P.toHolant M) (hgraph input)
  calc
    _ ≤ 4 * E.size ((graphs.run input).map (GraphMatrix.value M)) :=
      pottsThickening_answerList_length_le_framedSize P.toHolant _
    _ ≤ 4 * (GraphMatrix.graphResponseFactor P.toHolant M *
        ((listBitEncoding GraphMatrix.bitEncoding).size (graphs.run input))) :=
      Nat.mul_le_mul_left 4 (GraphMatrix.graphResponseList_size_le P.toHolant M _)
    _ ≤ 4 * (GraphMatrix.graphResponseFactor P.toHolant M *
        (constant * (pottsInputBitEncoding.size input + 1) ^ exponent)) := Nat.mul_le_mul_left 4 size
    _ = _ := by
      rw [sourceSize]
      simp only [bound, coeff, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_X]
      ring

/-- One signed Potts evaluation reduces to the actual cubic computation,
with all written query and answer words bounded in the source length. -/
private noncomputable def cubicEncodedFiniteQuery :
    EncodedFiniteQuery encodePlanarPottsInput (encodeValue P)
      (encodePlaneInput P) (encodeValue P)
      (planarPottsQPointValue P.K 3 (-3)) (fun query => holant P.palette query.val) where
  toFiniteQuery := {
    queries := fun input => [cubicQuery P mode right j signature input]
    recover := fun input answers => answers[0]?.getD 0 / (-3 : P.K) ^ input.val.edgeCount
    correct := by
      intro input
      let : CharZero P.K := Algebra.charZero_of_charZero ℚ P.K
      change holant P.palette (cubicQueryCode j.val input) / (-3 : P.K) ^ input.val.edgeCount = _
      rw [cubicQueryCode_value mode right j signature input]
      exact mul_div_cancel_left₀ _ (pow_ne_zero _ (by norm_num)) }
  queriesPolynomialTime := query_singleton_polytime P mode right j signature
  recoveryPolynomialTime := signedRecovery_polytime P
  queryLengthBound := by
    obtain ⟨machine⟩ := query_singleton_polytime P mode right j signature
    refine ⟨Polynomial.X + machine.time * Polynomial.C (TM2OutputSize.machinePushBudget machine.tm),
      fun input => ?_⟩
    simpa only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C] using
      TM2OutputSize.witness_output_length_le machine input
  responseLengthBound := query_responseLengthBound P mode right j signature

private theorem negTwo_nontorsion : ¬ IsOfFinOrder (-2 : P.K) := by
  intro finite
  obtain ⟨n, hn, hp⟩ := isOfFinOrder_iff_pow_eq_one.mp finite
  have rationals : (-2 : ℚ) ^ n = 1 := (algebraMap ℚ P.K).injective (by simpa using hp)
  have absolute := congrArg (fun x : ℚ => |x|) rationals
  norm_num [abs_pow] at absolute
  have impossible := (pow_right_injective₀ (by norm_num : (0 : ℚ) < 2)
    (by norm_num : (2 : ℚ) ≠ 1)) (show (2 : ℚ) ^ n = (2 : ℚ) ^ 0 by simpa using absolute)
  exact hn.ne' impossible

private theorem noComma (input : List Bool) (symbol : Alphabet) (mem : symbol ∈ encodeBits input) :
    symbol ≠ .comma := by
  obtain ⟨bit, _, rfl⟩ := List.mem_map.mp mem
  cases bit <;> decide

include mode right j signature in
/-- Exact costed truth-table hardness from the single integer cubic background tensor. -/
theorem cubic_truthTableHard : TruthTableHard P := by
  intro problem
  obtain ⟨initial⟩ := planarThreeColouringsSharpPComplete problem.toHolant
  let initialQuery : EncodedFiniteQuery encodeBits encodeNat encodePlanarPottsInput
      encodeNat problem.count planarThreeColouringCount :=
    ⟨initial.toFiniteQuery, initial.queriesPolynomialTime, initial.recoveryPolynomialTime,
      initial.queryLengthBound, initial.responseLengthBound⟩
  have qColouring : Nonempty (EncodedFiniteQuery encodeBits encodeNat encodePlanarPottsInput
      encodeNat problem.count (planarQColouringCount 3)) := by
    rw [funext planarQColouringCount_three]
    exact ⟨initialQuery⟩
  obtain ⟨colouring⟩ := qColouring
  let : CharZero P.K := Algebra.charZero_of_charZero ℚ P.K
  have nonzero : 1 + (-3 : P.K) ≠ 0 := by norm_num
  have nontorsion : ¬ IsOfFinOrder (1 + (-3 : P.K)) := by
    rw [show 1 + (-3 : P.K) = -2 by ring]
    exact negTwo_nontorsion P
  let point := EncodedFiniteQuery.comp colouring
    (pottsThickeningEncodedFiniteQuery P.toHolant 3 (-3) nonzero nontorsion)
    Statement.encodeBits_injective encodePlanarPottsInput_injective encodePlanarPottsInput_injective
    encodeNat_injective encodeNat_injective (encodeValue_injective P)
    Statement.encodeNatList_injective (Statement.encodeValueList_injective P.toHolant)
    wrapped_encodePlanarPottsInput wrapped_encodePlanarPottsInput (wrapped_encodeValue P.toHolant) noComma
  have wrapped (q : PlaneInput P) : WrappedBracketWord (encodePlaneInput P q) := by
    simpa only [encodePlaneInput, encodeRawCode_toHolant] using wrapped_encodeRawCode q.val.toHolant
  let reduction := EncodedFiniteQuery.comp point (cubicEncodedFiniteQuery P mode right j signature)
    Statement.encodeBits_injective encodePlanarPottsInput_injective (encodePlaneInput_injective P)
    encodeNat_injective (encodeValue_injective P) (encodeValue_injective P)
    (Statement.encodeValueList_injective P.toHolant) (Statement.encodeValueList_injective P.toHolant)
    wrapped_encodePlanarPottsInput wrapped (wrapped_encodeValue P.toHolant) noComma
  exact ⟨⟨reduction.queries, (fun xy => reduction.recover xy.1 xy.2), reduction.queriesPolynomialTime,
    reduction.recoveryPolynomialTime, reduction.queryLengthBound, reduction.responseLengthBound,
    reduction.correct⟩⟩

end Undec.IntegerFiveValues
