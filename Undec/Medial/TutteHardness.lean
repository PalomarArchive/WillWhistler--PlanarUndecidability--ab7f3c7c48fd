module

public import Undec.Medial.Tutte

/-! The costed reduction from square-domain Potts to the connected Tutte diagonal. -/

@[expose] public section

namespace Undec.Medial

open Undec.Core.Holant
open Undec.Core.Holant.Bridge
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Problem
open Undec.Core.Holant.Reduction.Exact
open Undec.Core.Holant.Statement

private theorem singletonPottsQuery_polytime :
    Nonempty (Turing.TM2ComputableInPolyTime encodePlanarPottsInput
      (encodeList encodePlanarPottsInput) (fun input => [input])) := by
  have hbit : Nonempty (Turing.TM2ComputableInPolyTime encodePlanarPottsInput
      pottsInputBitEncoding.encode (id : PlanarPottsInput → PlanarPottsInput)) :=
    ⟨AlphabetMachine.bitizeOutputWitness encodePlanarPottsInput encodePlanarPottsInput_injective⟩
  have hframed := TM2OutputSize.comp_polytime_witnesses hbit
    (singletonFramedList pottsInputBitEncoding).polytime
  have hbracketed := TM2OutputSize.comp_polytime_witnesses hframed
    (framedListToStatementPolynomialTime pottsInputBitEncoding encodePlanarPottsInput (fun _ => rfl))
  have run : (singletonFramedList pottsInputBitEncoding).run = fun input => [input] := rfl
  simpa only [Function.comp_id, Function.id_comp, run] using hbracketed

private theorem singletonPottsQuery_lengthBound :
    ∃ bound : Polynomial ℕ, ∀ input,
      (encodeList encodePlanarPottsInput [input]).length ≤
        bound.eval (encodePlanarPottsInput input).length := by
  refine ⟨Polynomial.C 3 + Polynomial.X, fun input => ?_⟩
  rw [encodeList_length_cons, encodeList_length]
  simp only [List.map_nil, List.sum_nil, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
  omega

private theorem listScaling_polytime {q : ℕ} (P : Presentation q) (scalar : P.K) :
    Nonempty (Turing.TM2ComputableInPolyTime
      (encodeList (encodeValue P)) (encodeList (encodeValue P)) (List.map (scalar * ·))) := by
  have hframed := TM2OutputSize.comp_polytime_witnesses
    ⟨ListReserializer.valueListWitness P⟩ (mapFramedList (constantScaleProgram P scalar)).polytime
  have run : (mapFramedList (constantScaleProgram P scalar)).run = List.map (scalar * ·) := by
    funext answers
    rw [mapFramedList_run]
    exact congrArg (fun f => answers.map f) (funext (constantScaleProgram_run P scalar))
  simpa only [Function.comp_id, Function.id_comp, run] using
    TM2OutputSize.comp_polytime_witnesses hframed (ListDeserializer.valueListWitness P)

/-- The connected Tutte evaluation encoded as an exact presentation value. -/
noncomputable def tutteDiagonalPoint {q : ℕ} (P : Presentation q) (input : PlanarPottsInput) : P.K :=
  tutteValue P.K input (q + 1) (q + 1)

private theorem tutteDiagonal_responseLengthBound {q : ℕ} (P : Presentation q) (hq : 0 < q) :
    ∃ bound : Polynomial ℕ, ∀ input,
      (encodeList (encodeValue P) [tutteDiagonalPoint P input]).length ≤
        bound.eval (encodePlanarPottsInput input).length := by
  let T := weightedMedialTables P 1 1 1 Nat.zero_lt_one
  obtain ⟨bound, hbound⟩ := (loopEncodedFiniteQuery T).responseLengthBound
  obtain ⟨scale⟩ := listScaling_polytime P ((q : P.K)⁻¹)
  let scaleBound := Polynomial.X + scale.time * Polynomial.C (TM2OutputSize.machinePushBudget scale.tm)
  refine ⟨scaleBound.comp bound, fun input => ?_⟩
  let answer : P.K :=
    holant (weightedMedialPresentation P 1 1 1).palette (weightedQuery T input).val
  have hanswer : answer = (q : P.K) * tutteDiagonalPoint P input :=
    loopQuery_eq_tutteDiagonal T hq input
  let _ : CharZero P.K := Algebra.charZero_of_charZero ℚ P.K
  have hqK : (q : P.K) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hscale : (q : P.K)⁻¹ * answer = tutteDiagonalPoint P input := by
    rw [hanswer, ← mul_assoc, inv_mul_cancel₀ hqK, one_mul]
  have hlength := TM2OutputSize.witness_output_length_le scale [answer]
  have hl : (encodeList (encodeValue P) [tutteDiagonalPoint P input]).length ≤
      scaleBound.eval (encodeList (encodeValue P) [answer]).length := by
    simpa only [List.map_cons, List.map_nil, hscale, scaleBound, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C] using hlength
  rw [Polynomial.eval_comp]
  exact hl.trans (polynomial_eval_mono scaleBound (hbound input))

/-- One connected Tutte query gives the square-domain Potts value by exact source-paid scaling. -/
noncomputable def tutteDiagonalEncodedFiniteQuery {q : ℕ} (P : Presentation q) (hq : 0 < q) :
    EncodedFiniteQuery encodePlanarPottsInput (encodeValue P)
      encodePlanarPottsInput (encodeValue P)
      (planarPottsQPointValue P.K (q ^ 2) (q : P.K)) (tutteDiagonalPoint P) where
  toFiniteQuery := {
    queries := fun input => [input]
    recover := fun input answers => (q : P.K) * ((q : P.K) ^ input.val.vertexCount * answers[0]?.getD 0)
    correct := by
      intro input
      change (q : P.K) * ((q : P.K) ^ input.val.vertexCount * tutteDiagonalPoint P input) = _
      rw [mul_left_comm]
      exact tutteDiagonal_eq_pottsPoint P.K input q }
  queriesPolynomialTime := by exact singletonPottsQuery_polytime
  recoveryPolynomialTime := scaledLoopRecovery_polytime P q
  queryLengthBound := by exact singletonPottsQuery_lengthBound
  responseLengthBound := by exact tutteDiagonal_responseLengthBound P hq

/-- For every `q ≥ 2`, evaluating `T(H; q+1, q+1)` on connected plane graphs is `#P`-hard. -/
theorem tutteDiagonal_hard {q : ℕ} (P : Presentation q) (hq : 2 ≤ q) (problem : CountingProblem) :
    Nonempty (EncodedFiniteQuery encodeBits encodeNat encodePlanarPottsInput (encodeValue P)
      problem.count (tutteDiagonalPoint P)) := by
  obtain ⟨initial⟩ := planarPartitionLoopPottsPointSharpPComplete_retarget P q hq problem
  exact ⟨EncodedFiniteQuery.comp initial (tutteDiagonalEncodedFiniteQuery P (by omega))
    encodeBits_injective
    encodePlanarPottsInput_injective
    encodePlanarPottsInput_injective
    encodeNat_injective
    (encodeValue_injective P)
    (encodeValue_injective P)
    (encodeValueList_injective P)
    (encodeValueList_injective P)
    wrapped_encodePlanarPottsInput
    wrapped_encodePlanarPottsInput
    (wrapped_encodeValue P)
    (by
      intro input symbol hsymbol
      obtain ⟨bit, _, rfl⟩ := List.mem_map.mp hsymbol
      cases bit <;> decide)⟩

end Undec.Medial
