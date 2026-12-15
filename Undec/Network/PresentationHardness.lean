module

public import Undec.Network.PresentationAlgorithms

/-! Exact response conversion for costed truth-table reductions. -/

@[expose] public section

namespace Undec

open Undec.Core.Holant
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

variable {d : ℕ}

private theorem valueListLinearMapPolynomialTime (P Q : Presentation d) (f : P.K →ₗ[ℚ] Q.K) :
    Nonempty (Turing.TM2ComputableInPolyTime (encodeList (encodeValue P))
      (encodeList (encodeValue Q)) (List.map f)) := by
  let converter := Bridge.bitizedRationalLinearProgram P.toHolant Q.toHolant f
  have mapped : Nonempty (Turing.TM2ComputableInPolyTime
      (listBitEncoding (Bridge.valueBitEncoding P.toHolant)).encode
      (listBitEncoding (Bridge.valueBitEncoding Q.toHolant)).encode (List.map f)) :=
    (mapFramedList converter).polytime
  have composed := TM2OutputSize.comp_polytime_witnesses
    (TM2OutputSize.comp_polytime_witnesses
      ⟨Bridge.ListReserializer.valueListWitness P.toHolant⟩ mapped)
    (Bridge.ListDeserializer.valueListWitness Q.toHolant)
  exact composed

private theorem recoverWithValueMapPolynomialTime (P Q : Presentation d) (f : Q.K →ₗ[ℚ] P.K)
    (recover : List Bool × List P.K → ℕ)
    (polytime : Nonempty (Turing.TM2ComputableInPolyTime
      (encodeRecoveryInput P) encodeNat recover)) :
    Nonempty (Turing.TM2ComputableInPolyTime (encodeRecoveryInput Q) encodeNat
      (fun pair => recover (pair.1, pair.2.map f))) := by
  let converter := Bridge.bitizedRationalLinearProgram Q.toHolant P.toHolant f
  let parseList := Bridge.bitizedStatementListToFramedProgram
    (encodeValue Q) (encodeValue_injective Q) (Statement.encodeValueList_injective Q.toHolant)
    (Bridge.wrapped_encodeValue Q.toHolant)
  let convertPair := ((mapFramedList converter).comp parseList).mapSecond
    Bridge.statementBitsBitEncoding
  let recoverBits := Bridge.publicRecoveryProgram encodeBits (encodeValue P) encodeNat
    Statement.encodeBits_injective (encodeValue_injective P)
    (Statement.encodeValueList_injective P.toHolant) encodeNat_injective recover polytime
  have noComma (word : List Bool) (symbol : Alphabet) (hs : symbol ∈ encodeBits word) :
      symbol ≠ .comma := by
    obtain ⟨bit, _, rfl⟩ := List.mem_map.mp hs
    cases bit <;> decide
  let unpack := Bridge.PublicPairUnpacker.pairPolytimeWitness encodeBits (encodeList (encodeValue Q))
    Statement.encodeBits_injective (Statement.encodeValueList_injective Q.toHolant) noComma
  have run : (recoverBits.comp convertPair).run = fun pair => recover (pair.1, pair.2.map f) := rfl
  have composed := TM2OutputSize.comp_polytime_witnesses
    ⟨unpack⟩ (recoverBits.comp convertPair).polytime
  rw [run] at composed
  have decoded := TM2OutputSize.comp_polytime_witnesses composed
    ⟨Bridge.AlphabetDecodeMachine.unbitizeInputWitness encodeNat encodeNat_injective⟩
  exact decoded

/-- Transport a reduction along a coefficient change which preserves query words and for which
both conversions of true oracle answers are fixed rational-linear maps. -/
private def TruthTableReduction.transportCoefficients (P Q : Presentation d)
    (input : PlaneInput P → PlaneInput Q)
    (hcode : ∀ a, encodePlaneInput Q (input a) = encodePlaneInput P a)
    (forward : P.K →ₗ[ℚ] Q.K) (backward : Q.K →ₗ[ℚ] P.K)
    (hforward : ∀ a, holant Q.palette (input a).val = forward (holant P.palette a.val))
    (hbackward : ∀ a, backward (holant Q.palette (input a).val) = holant P.palette a.val)
    {source : List Bool → ℕ} (R : TruthTableReduction P source) :
    TruthTableReduction Q source := by
  let queries (x : List Bool) := (R.queries x).map input
  have encoded (x : List Bool) : encodeList (encodePlaneInput Q) (queries x) =
      encodeList (encodePlaneInput P) (R.queries x) := by
    simp [queries, encodeList, List.flatMap_map, hcode]
  have forwardAnswers (x : List Bool) :
      (queries x).map (fun a => holant Q.palette a.val) =
        ((R.queries x).map (fun a => holant P.palette a.val)).map forward := by
    simp only [queries, List.map_map, Function.comp_def, hforward]
  have backwardAnswers (x : List Bool) :
      ((queries x).map (fun a => holant Q.palette a.val)).map backward =
        (R.queries x).map (fun a => holant P.palette a.val) := by
    simp only [queries, List.map_map, Function.comp_def, hbackward]
  refine ⟨queries, fun pair => R.recover (pair.1, pair.2.map backward), ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨m⟩ := R.queriesPolynomialTime
    refine ⟨⟨m.toTM2ComputableAux, m.time, fun x => ?_⟩⟩
    rw [encoded]
    exact m.outputsFun x
  · exact recoverWithValueMapPolynomialTime P Q backward R.recover R.recoveryPolynomialTime
  · obtain ⟨bound, hbound⟩ := R.queryLengthBound
    exact ⟨bound, fun x => by rw [encoded]; exact hbound x⟩
  · obtain ⟨bound, hbound⟩ := R.responseLengthBound
    obtain ⟨machine⟩ := valueListLinearMapPolynomialTime P Q forward
    let outputBound := Polynomial.X + machine.time *
      Polynomial.C (TM2OutputSize.machinePushBudget machine.tm)
    refine ⟨outputBound.comp bound, fun x => ?_⟩
    rw [forwardAnswers, Polynomial.eval_comp]
    have len := TM2OutputSize.witness_output_length_le machine
      ((R.queries x).map fun a => holant P.palette a.val)
    refine (show _ ≤ outputBound.eval _ from ?_).trans (polynomial_eval_mono outputBound (hbound x))
    simpa only [outputBound, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_mul, Polynomial.eval_C] using len
  · intro x
    rw [backwardAnswers]
    exact R.correct x

/-- Hardness by reductions which write every query in advance and recover from the complete
encoded answer list. -/
def TruthTableHard (P : Presentation d) : Prop :=
  ∀ problem : CountingProblem, Nonempty (TruthTableReduction P problem.count)

theorem TruthTableHard.isTuringHard {P : Presentation d} (h : TruthTableHard P) : IsTuringHard P :=
  fun problem => Or.inl (h problem)

/-- Truth-table hardness is invariant under exact field extensions. -/
theorem truthTableHard_fieldEmbedding_iff (P Q : Presentation d)
    (f : P.K →ₐ[ℚ] Q.K) (hpalette : Q.palette = P.palette.map f.toRingHom) :
    TruthTableHard Q ↔ TruthTableHard P := by
  let e := Presentation.planeInputEquiv P Q f.toRingHom hpalette
  let retraction : Q.K →ₗ[ℚ] P.K := Statement.fieldEmbeddingRetraction P.toHolant Q.toHolant f
  have hforward (p : PlaneInput P) :
      holant Q.palette (e p).val = f.toLinearMap (holant P.palette p.val) :=
    Presentation.holant_planeInputEquiv P Q f.toRingHom hpalette p
  have hbackward (p : PlaneInput P) :
      retraction (holant Q.palette (e p).val) = holant P.palette p.val :=
    (congrArg (fun v : Q.K => retraction v) (hforward p)).trans
      (Statement.fieldEmbeddingRetraction_apply P.toHolant Q.toHolant f _)
  constructor
  · intro h problem
    obtain ⟨r⟩ := h problem
    refine ⟨TruthTableReduction.transportCoefficients Q P e.symm (fun _ => rfl)
      retraction f.toLinearMap ?_ ?_ r⟩
    · intro q
      have eq := (hbackward (e.symm q)).symm
      rwa [e.apply_symm_apply] at eq
    · intro q
      have eq := (hforward (e.symm q)).symm
      rwa [e.apply_symm_apply] at eq
  · intro h problem
    obtain ⟨r⟩ := h problem
    exact ⟨TruthTableReduction.transportCoefficients P Q e (fun _ => rfl)
      f.toLinearMap retraction hforward hbackward r⟩

/-- A truth-table reduction in one exact presentation yields public hardness in every
presentation of the same palette. -/
theorem Presentation.sharpPHard_of_truthTableHard (P : Presentation d) (h : TruthTableHard P) :
    P.denotation.SharpPHard := by
  refine ⟨⟨P, rfl⟩, fun Q eq => ?_⟩
  obtain ⟨R, f, g, hf, hg⟩ := P.exists_common_extension Q eq.symm
  exact ((truthTableHard_fieldEmbedding_iff Q R g hg).mp
    ((truthTableHard_fieldEmbedding_iff P R f hf).mpr h)).isTuringHard

end Undec
