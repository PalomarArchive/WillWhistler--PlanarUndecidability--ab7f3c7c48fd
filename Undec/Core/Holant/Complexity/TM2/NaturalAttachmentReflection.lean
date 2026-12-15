module

public import Undec.Core.Holant.Complexity.TM2.BinaryAttachmentReflection
public import Undec.Core.Holant.Complexity.TM2.NaturalGuardedReflection

/-!
# Reflection of one canonically encoded boundary attachment

This module specialises the raw attachment machine to canonical binary
naturals.  An even natural is an internal-vertex tag and is retained
literally.  An odd natural has the form `2b+1`; its boundary index `b` is
guarded-reflected below the supplied boundary count and the odd tag is
restored.

The proof deliberately factors through the independently audited guarded
reflection machine.  In particular, an odd attachment whose decoded boundary
index is out of range is retained rather than truncated.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2NaturalAttachmentReflection

open Turing
open Undec.Core.Holant.Complexity.TM2Run

/-- Total reflection of one natural-number attachment entry. -/
def reflectAttachment
    (values : ℕ × ℕ) : ℕ :=
  if values.2 % 2 = 1 then
    2 *
        TM2NaturalGuardedReflection.guardedReflect
          (values.1, values.2 / 2) +
      1
  else
    values.2

/-- The arbitrary-word attachment operation agrees literally with canonical
natural encoding. -/
theorem attachmentReflectionWords_encodeNat
    (boundaryCount entry : ℕ) :
    TM2BinaryAttachmentReflection.attachmentReflectionWords
        (natBitEncoding.encode boundaryCount,
          natBitEncoding.encode entry) =
      natBitEncoding.encode
        (reflectAttachment (boundaryCount, entry)) := by
  cases hentry : natBitEncoding.encode entry with
  | nil =>
      have hzero : entry = 0 :=
        (natBitEncoding_encode_eq_nil_iff entry).mp hentry
      subst entry
      rfl
  | cons tag remaining =>
      have htail :
          natBitEncoding.encode (entry / 2) =
            remaining := by
        rw [natBitEncoding_encode_div_two, hentry]
        rfl
      have hhead :=
        natBitEncoding_head_eq_mod_two entry
      rw [hentry] at hhead
      simp only [List.head?_cons,
        Option.getD_some] at hhead
      cases tag with
      | false =>
          have heven : entry % 2 ≠ 1 := by
            intro hodd
            simp [hodd] at hhead
          rw [TM2BinaryAttachmentReflection.attachmentReflectionWords]
          rw [reflectAttachment, ite_eq_right heven]
          exact hentry.symm
      | true =>
          have hodd : entry % 2 = 1 := by
            simpa using hhead
          rw [TM2BinaryAttachmentReflection.attachmentReflectionWords]
          change
            true ::
                TM2BinaryGuardedReflection.guardedReflectionWords
                  (natBitEncoding.encode boundaryCount,
                    remaining) =
              natBitEncoding.encode
                (reflectAttachment (boundaryCount, entry))
          rw [← htail,
            TM2NaturalGuardedReflection.guardedReflectionWords_encodeNat]
          simp only [reflectAttachment, hodd, ↓reduceIte,
            natBitEncoding_encode_two_mul_add_one]

/-- Exact canonical run inherited from the raw attachment machine. -/
def reflectAttachment_evalsInTime
    (boundaryCount entry : ℕ) :
    StateTransition.EvalsToInTime
      TM2BinaryAttachmentReflection.machine.step
      (Turing.initList
        TM2BinaryAttachmentReflection.machine
        ((prodBitEncoding
            natBitEncoding natBitEncoding).encode
          (boundaryCount, entry)))
      (some
        (Turing.haltList
          TM2BinaryAttachmentReflection.machine
          (natBitEncoding.encode
            (reflectAttachment
              (boundaryCount, entry)))))
      (TM2BinaryAttachmentReflection.attachmentTime
        (natBitEncoding.encode boundaryCount)
        (natBitEncoding.encode entry)) := by
  have run :=
    TM2BinaryAttachmentReflection.attachmentReflectionWords_evalsInTime
      (natBitEncoding.encode boundaryCount)
      (natBitEncoding.encode entry)
  simpa only [prodBitEncoding_encode,
    bitstringEncoding_encode,
    attachmentReflectionWords_encodeNat] using run

/-- The inherited exact run fits `4X+1` in canonical encoded-pair length. -/
theorem reflectAttachment_time_le
    (boundaryCount entry : ℕ) :
    TM2BinaryAttachmentReflection.attachmentTime
        (natBitEncoding.encode boundaryCount)
        (natBitEncoding.encode entry) ≤
      4 *
          (prodBitEncoding
              natBitEncoding natBitEncoding).size
            (boundaryCount, entry) +
        1 := by
  have bound :=
    TM2BinaryAttachmentReflection.attachmentTime_le
      (natBitEncoding.encode boundaryCount)
      (natBitEncoding.encode entry)
  simpa only [BitEncoding.size,
    prodBitEncoding_encode,
    bitstringEncoding_encode] using bound

/-- Canonical attachment reflection is no longer than its encoded input
pair. -/
theorem reflectAttachment_size_le
    (boundaryCount entry : ℕ) :
    natBitEncoding.size
        (reflectAttachment (boundaryCount, entry)) ≤
      (prodBitEncoding
        natBitEncoding natBitEncoding).size
          (boundaryCount, entry) := by
  have raw :=
    TM2BinaryAttachmentReflection.attachmentReflectionWords_size_le
      (natBitEncoding.encode boundaryCount,
        natBitEncoding.encode entry)
  simpa only [BitEncoding.size,
    attachmentReflectionWords_encodeNat,
    prodBitEncoding_encode,
    bitstringEncoding_encode] using raw

/-- Canonical attachment reflection has polynomial output size. -/
theorem reflectAttachment_polynomialOutputSize :
    PolynomialOutputSize
      (prodBitEncoding natBitEncoding natBitEncoding)
      natBitEncoding
      reflectAttachment := by
  refine ⟨1, 1, ?_⟩
  rintro ⟨boundaryCount, entry⟩
  have size :=
    reflectAttachment_size_le boundaryCount entry
  simpa using size.trans
    (Nat.le_add_right
      ((prodBitEncoding
        natBitEncoding natBitEncoding).size
          (boundaryCount, entry))
      1)

/-- Explicit standard-machine witness for canonical attachment reflection. -/
noncomputable def reflectAttachmentPolytimeWitness :
    Turing.TM2ComputableInPolyTime
      (prodBitEncoding
        natBitEncoding natBitEncoding).encode
      natBitEncoding.encode
      reflectAttachment where
  tm := TM2BinaryAttachmentReflection.machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 4 * Polynomial.X + 1
  outputsFun values := by
    rcases values with ⟨boundaryCount, entry⟩
    unfold Turing.TM2OutputsInTime
    have run :=
      EvalsToInTime.mono
        (secondBound :=
          Polynomial.eval
            ((prodBitEncoding
                natBitEncoding natBitEncoding).encode
              (boundaryCount, entry)).length
            (4 * Polynomial.X + 1))
        (reflectAttachment_evalsInTime
          boundaryCount entry)
        (by
          simp only [Polynomial.eval_add,
            Polynomial.eval_mul,
            Polynomial.eval_ofNat,
            Polynomial.eval_X]
          simpa [BitEncoding.size] using
            reflectAttachment_time_le
              boundaryCount entry)
    convert run using 1
    all_goals simp

/-- Canonical attachment reflection reaches Undec.Core.Holant's standard
polynomial-time endpoint. -/
theorem reflectAttachment_polytime :
    PolytimeComputable
      (prodBitEncoding natBitEncoding natBitEncoding)
      natBitEncoding
      reflectAttachment :=
  ⟨reflectAttachmentPolytimeWitness⟩

end Undec.Core.Holant.Complexity.TM2NaturalAttachmentReflection
