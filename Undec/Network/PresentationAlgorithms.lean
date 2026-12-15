module

public import Undec.Network.Presentations
public import Undec.Statement.Encoding
public import Undec.Core.Holant.Bridge.CoefficientTransportHardness

/-! Polynomial-time evaluation across exact presentations. -/

@[expose] public section

namespace Undec

open Undec.Core.Holant
open Undec.Core.Holant.Complexity

variable {d : ℕ}

/-- The core rational-matrix program computes a linear map in the public value encodings. -/
theorem valueLinearMapPolynomialTime (P Q : Presentation d) (f : P.K →ₗ[ℚ] Q.K) :
    Nonempty (Turing.TM2ComputableInPolyTime (encodeValue P) (encodeValue Q) f) := by
  have toBits : Nonempty (Turing.TM2ComputableInPolyTime (encodeValue P)
      (Bridge.valueBitEncoding P.toHolant).encode (id : P.K → P.K)) :=
    ⟨Bridge.AlphabetMachine.bitizeOutputWitness (encodeValue P) (encodeValue_injective P)⟩
  have matrix : Nonempty (Turing.TM2ComputableInPolyTime
      (Bridge.valueBitEncoding P.toHolant).encode (Bridge.valueBitEncoding Q.toHolant).encode f) :=
    (Bridge.bitizedRationalLinearProgram P.toHolant Q.toHolant f).polytime
  have fromBits : Nonempty (Turing.TM2ComputableInPolyTime
      (Bridge.valueBitEncoding Q.toHolant).encode (encodeValue Q) (id : Q.K → Q.K)) :=
    ⟨Bridge.AlphabetDecodeMachine.unbitizeInputWitness (encodeValue Q) (encodeValue_injective Q)⟩
  have converted := TM2OutputSize.comp_polytime_witnesses
    (TM2OutputSize.comp_polytime_witnesses toBits matrix) fromBits
  exact converted

private theorem algorithm_of_valueConverter (P Q : Presentation d)
    (input : PlaneInput Q → PlaneInput P)
    (hcode : ∀ q, encodePlaneInput P (input q) = encodePlaneInput Q q)
    (converter : P.K →ₗ[ℚ] Q.K)
    (hvalue : ∀ q, converter (holant P.palette (input q).val) = holant Q.palette q.val)
    (algorithm : HasPolynomialTimeAlgorithm P) : HasPolynomialTimeAlgorithm Q := by
  have old : Nonempty (Turing.TM2ComputableInPolyTime (encodePlaneInput Q)
      (encodeValue P) (fun q => holant P.palette (input q).val)) := by
    obtain ⟨m⟩ := algorithm
    refine ⟨⟨m.toTM2ComputableAux, m.time, fun q => ?_⟩⟩
    rw [← hcode q]
    exact m.outputsFun (input q)
  have composed := TM2OutputSize.comp_polytime_witnesses old
    (valueLinearMapPolynomialTime P Q converter)
  simpa only [HasPolynomialTimeAlgorithm, Function.comp_def, hvalue] using composed

/-- Exact evaluation is polynomial time in either coefficient presentation along a field
embedding, with the same network codes and with a fixed linear converter for the answers. -/
theorem hasPolynomialTimeAlgorithm_fieldEmbedding_iff (P Q : Presentation d)
    (f : P.K →ₐ[ℚ] Q.K) (hpalette : Q.palette = P.palette.map f.toRingHom) :
    HasPolynomialTimeAlgorithm Q ↔ HasPolynomialTimeAlgorithm P := by
  let e := Presentation.planeInputEquiv P Q f.toRingHom hpalette
  have hvalue (a : PlaneInput P) : holant Q.palette (e a).val = f (holant P.palette a.val) :=
    Presentation.holant_planeInputEquiv P Q f.toRingHom hpalette a
  constructor
  · intro algorithm
    let retraction := Statement.fieldEmbeddingRetraction P.toHolant Q.toHolant f
    apply algorithm_of_valueConverter Q P e (fun _ => rfl) retraction _ algorithm
    intro a
    rw [hvalue]
    exact Statement.fieldEmbeddingRetraction_apply P.toHolant Q.toHolant f _
  · intro algorithm
    apply algorithm_of_valueConverter P Q e.symm (fun _ => rfl) f.toLinearMap _ algorithm
    intro a
    exact (hvalue (e.symm a)).symm.trans
      (congrArg (fun q : PlaneInput Q => holant Q.palette q.val) (e.apply_symm_apply a))

/-- It suffices to give an evaluator in a working exact presentation. -/
theorem Presentation.polynomialTime_iff (P : Presentation d) :
    P.denotation.PolynomialTime ↔ HasPolynomialTimeAlgorithm P := by
  constructor
  · intro h
    exact h.2 P rfl
  · intro h
    refine ⟨⟨P, rfl⟩, fun Q eq => ?_⟩
    obtain ⟨R, f, g, hf, hg⟩ := P.exists_common_extension Q eq.symm
    exact (hasPolynomialTimeAlgorithm_fieldEmbedding_iff Q R g hg).mp
      ((hasPolynomialTimeAlgorithm_fieldEmbedding_iff P R f hf).mpr h)

end Undec
