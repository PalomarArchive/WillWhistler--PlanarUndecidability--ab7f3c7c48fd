module

public import Undec.Core.Holant.Bridge.ChallengePaletteRawRecoveryEvaluation
public import Undec.Core.Holant.Bridge.ChallengeRawCodeEncoding
public import Undec.Core.Holant.Bridge.ChallengeClosedRawBackedSize
public import Undec.Core.Holant.Complexity.PolynomialBound

/-!
# Certified recovery and its official output length

A closed certified labelled code recovers a certified planar statement
input. This module equips the certified source with its existing numeric
encoding and proves that the recovered input has polynomial length under
the statement's official three-bit encoding. The corresponding TM2 is
constructed in `ChallengePaletteRawRecoveryOfficialMachine`.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Diagram
open Undec.Core.Holant.Complexity

/-- A certified closed planar palette code on which raw recovery is valid. -/
abbrev ClosedPaletteCode {d : ℕ} (P : Presentation d) :=
  { code : LabelledCode (fun _ => Bool × ℕ) //
    PalettePlaneCode P.palette code ∧ code.shape.boundaryCount = 0 }

/-- The certified subtype has the same bytes as its underlying labelled
numeric code; decoding checks the erased certificate. -/
noncomputable def closedPaletteCodeBitEncoding
    {d : ℕ} (P : Presentation d) :
    BitEncoding (ClosedPaletteCode P) := by
  classical
  exact
    { encode := fun input => closedLabelledBitEncoding.encode input.val
      decode := fun bits => do
        let code ← closedLabelledBitEncoding.decode bits
        if h : PalettePlaneCode P.palette code ∧
            code.shape.boundaryCount = 0 then
          some ⟨code, h⟩
        else none
      decode_encode := by
        intro input
        rcases input with ⟨code, h⟩
        simp [closedLabelledBitEncoding.decode_encode, h] }

/-- The same certified source with raw-backed numeric shape bytes, matching
the output representation of the existing gadget machines. -/
noncomputable def closedPaletteCodeRawBackedBitEncoding
    {d : ℕ} (P : Presentation d) :
    BitEncoding (ClosedPaletteCode P) := by
  classical
  exact
    { encode := fun input =>
        closedLabelledRawBackedBitEncoding.encode input.val
      decode := fun bits => do
        let code ← closedLabelledRawBackedBitEncoding.decode bits
        if h : PalettePlaneCode P.palette code ∧
            code.shape.boundaryCount = 0 then
          some ⟨code, h⟩
        else none
      decode_encode := by
        intro input
        rcases input with ⟨code, h⟩
        simp [closedLabelledRawBackedBitEncoding.decode_encode, h] }

/-- Recover a statement input with its palette and planarity certificate. -/
def recoverClosedPaletteInput
    {d : ℕ} (P : Presentation d)
    (input : ClosedPaletteCode P) : PlaneInput P :=
  input.property.1.recoveredPlaneInput P input.val input.property.2

/-- The recovered official query has quadratic encoded length in the
labelled numeric source size, with a constant fixed by the palette. -/
theorem recoverClosedPaletteInput_polynomialOutputSize
    {d : ℕ} (P : Presentation d) :
    PolynomialOutputSize
      (closedPaletteCodeBitEncoding P)
      (planeInputBitEncoding P)
      (recoverClosedPaletteInput P) := by
  let m := 7 + max P.palette.left.length P.palette.right.length
  refine ⟨24 * (m + 11), 2, ?_⟩
  intro input
  let n := closedLabelledBitEncoding.size input.val
  have hraw := recoverClosedRawCode_bitSize_le P.palette input.val
    input.property.1.wellFormed input.property.2
    input.property.1.colorConsistent
  have houtput := planeInputBitEncoding_size_le_three_rawCodeBitEncoding
    P (recoverClosedPaletteInput P input)
  have hn : n ≤ (n + 1) ^ 2 := by nlinarith
  have hone : 1 ≤ (n + 1) ^ 2 := by nlinarith
  have hprod : (n + 1) * n ≤ (n + 1) ^ 2 := by
    nlinarith
  have hnine : 9 ≤ 9 * (n + 1) ^ 2 := by
    nlinarith
  have hm : m * n ≤ m * (n + 1) ^ 2 :=
    Nat.mul_le_mul_left m hn
  have hpoly :
      9 + n + m * n + (n + 1) * n ≤
        (m + 11) * (n + 1) ^ 2 := by
    nlinarith
  change
    (planeInputBitEncoding P).size (recoverClosedPaletteInput P input) ≤
      24 * (m + 11) *
        ((closedPaletteCodeBitEncoding P).size input + 1) ^ 2
  have hsource :
      (closedPaletteCodeBitEncoding P).size input = n := rfl
  have htarget :
      (recoverClosedPaletteInput P input).val =
        recoverClosedRawCode input.val input.property.1.wellFormed
          input.property.2 input.property.1.colorConsistent.2 := rfl
  rw [hsource]
  rw [htarget] at houtput
  change rawCodeBitEncoding.size
      (recoverClosedRawCode input.val input.property.1.wellFormed
        input.property.2 input.property.1.colorConsistent.2) ≤
      8 * (9 + n + m * n + (n + 1) * n) at hraw
  nlinarith

/-- Recovery also has polynomial output length from the raw-backed labelled
representation emitted by the concrete gadget constructors. -/
theorem recoverClosedPaletteInput_polynomialOutputSize_rawBacked
    {d : ℕ} (P : Presentation d) :
    PolynomialOutputSize
      (closedPaletteCodeRawBackedBitEncoding P)
      (planeInputBitEncoding P)
      (recoverClosedPaletteInput P) := by
  have hchange : PolynomiallyBoundedBy
      (fun input : ClosedPaletteCode P =>
        (closedPaletteCodeBitEncoding P).size input)
      (fun input : ClosedPaletteCode P =>
        (closedPaletteCodeRawBackedBitEncoding P).size input) := by
    refine ⟨250001, 3, ?_⟩
    intro input
    exact LabelledCode.direct_size_le_rawBacked_cubic
      closedVertexLabelEncoding input.val
  exact (recoverClosedPaletteInput_polynomialOutputSize P).trans hchange

end Undec.Core.Holant.Bridge
