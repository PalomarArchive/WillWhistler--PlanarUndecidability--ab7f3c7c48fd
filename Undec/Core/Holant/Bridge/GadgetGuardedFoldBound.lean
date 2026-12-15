module

public import Undec.Core.Holant.Bridge.GadgetGuardedFactorBits

/-!
# Uniform state-size envelope for the gadget fold

The standard threaded TM2 host requires one bound for every initial state
and every consumed prefix of its physical driver list. The anchor is
unchanged, the current host has a degree-nine raw-backed word bound, and
the factor list grows linearly from its initial encoded word. All three
initial words and the driver length are paid for by the public input.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Diagram
open Undec.Core.Holant.Encoding
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.TM2ThreadedListFold

variable {d : ℕ} (P : Presentation d)
variable (newLeft newRight : List (Statement.Signature P.K d))
variable (family : FixedPaletteSubstitution P newLeft newRight)

/-- The fixed coefficient in the raw-backed current-host bound. -/
def guardedHostSizeCoefficient (bound : ℕ) : ℕ :=
  2001 * (((2 *
    ((P.palette.extend newLeft newRight).left.length +
      (P.palette.extend newLeft newRight).right.length + 6) + 5) *
      (1000 * (4 * bound + 5) ^ 3 + 1) + 1) ^ 3)

/-- The exact bit length of an anchored host with its correction list. -/
theorem guardedFactorStateBitEncoding_size
    (state : GuardedFactorState P newLeft newRight) :
    (guardedFactorStateBitEncoding P newLeft newRight).size state =
      2 * (2 *
        (positiveClosedPaletteHostBitEncoding
          P newLeft newRight).size state.1.1 + 1 +
        (closedPalettePlaneCodeBitEncoding
          (P.palette.extend newLeft newRight)).size state.1.2) + 1 +
        (listBitEncoding (valueBitEncoding P)).size state.2 := by
  simp [guardedFactorStateBitEncoding, prodBitEncoding_size]

/-- A fixed degree-nine monomial controls every complete fold state. -/
theorem guardedFactorStep_prefixBound
    (bound : ℕ)
    (hbound : family.StructuralBound P newLeft newRight bound) :
    IntermediateStateSizeBound
      (guardedFactorStateBitEncoding P newLeft newRight)
      unitBitEncoding
      (guardedFactorStepProgram P newLeft newRight family).run
      (monomialMajorant
        (2 * guardedHostSizeCoefficient
            P newLeft newRight bound * 512 +
          2 * guardedFactorBitBound
            P newLeft newRight family + 10) 9) := by
  intro initial entries consumed remaining hsplit
  let S := guardedFactorStateBitEncoding P newLeft newRight
  let E := listBitEncoding unitBitEncoding
  let N := (inputEncoding S unitBitEncoding).size (initial, entries)
  let q := (N + 1) ^ 9
  let H := guardedHostSizeCoefficient P newLeft newRight bound
  let B := guardedFactorBitBound P newLeft newRight family
  let current := guardedFactorStateAfter
    P newLeft newRight family initial consumed
  have hN : N + 1 ≤ q := by
    dsimp [q]
    simpa only [pow_one] using Nat.pow_le_pow_right
      (show 1 ≤ N + 1 by omega) (show 1 ≤ 9 by omega)
  have hinitial := guardedFactorStateBitEncoding_size
    P newLeft newRight initial
  have hinput : N = 2 * S.size initial + 1 + E.size entries := by
    simp only [N, E, prodBitEncoding_size]
  have hanchor :
      (positiveClosedPaletteHostBitEncoding P newLeft newRight).size
        current.1.1 ≤ N := by
    have hretain := guardedFactorStateAfter_anchor
      P newLeft newRight family initial consumed
    change current.1.1 = initial.1.1 at hretain
    rw [hretain]
    change S.size initial =
      2 * (2 *
        (positiveClosedPaletteHostBitEncoding
          P newLeft newRight).size initial.1.1 + 1 +
        (closedPalettePlaneCodeBitEncoding
          (P.palette.extend newLeft newRight)).size initial.1.2) + 1 +
        (listBitEncoding (valueBitEncoding P)).size initial.2 at hinitial
    omega
  have hinitialRawShape :
      ShapeCode.rawBackedBitEncoding.size
        initial.1.2.code.shape ≤ N := by
    have hraw := LabelledCode.rawBackedBitEncoding_size
      closedVertexLabelEncoding initial.1.2.code
    have hstate := guardedFactorStateBitEncoding_size
      P newLeft newRight initial
    have hhost :
        (closedPalettePlaneCodeBitEncoding
          (P.palette.extend newLeft newRight)).size initial.1.2 =
          closedLabelledRawBackedBitEncoding.size initial.1.2.code := rfl
    rw [hinput, hstate, hhost]
    change closedLabelledRawBackedBitEncoding.size initial.1.2.code =
      2 * ShapeCode.rawBackedBitEncoding.size initial.1.2.code.shape +
        1 + (finitePiBitEncoding
          (fun vertex : Fin initial.1.2.code.shape.vertexCount =>
            closedVertexLabelEncoding
              (initial.1.2.code.shape.arity vertex))).size
                initial.1.2.code.signatureCode at hraw
    omega
  have hinitialFactors :
      (listBitEncoding (valueBitEncoding P)).size initial.2 ≤ N := by
    rw [hinput, guardedFactorStateBitEncoding_size]
    omega
  have hentries : E.size entries ≤ N := by
    rw [hinput]
    omega
  have hconsumed : E.size consumed ≤ E.size entries := by
    rw [hsplit]
    change (listBitEncoding unitBitEncoding).size consumed ≤
      (listBitEncoding unitBitEncoding).size (consumed ++ remaining)
    simpa using listBitEncoding_size_take_le unitBitEncoding
      (consumed ++ remaining) consumed.length
  have hmarkers : consumed.length ≤ N := by
    have hlength := length_le_listBitEncodingSize
      unitBitEncoding consumed
    change consumed.length ≤ E.size consumed at hlength
    omega
  have hcurrent := guardedFactorStateAfter_rawBitSize_le
    P newLeft newRight family bound hbound initial consumed
  have hcurrent' :
      (closedPalettePlaneCodeBitEncoding
        (P.palette.extend newLeft newRight)).size current.1.2 ≤
        (H * 512) * q := by
    change closedLabelledRawBackedBitEncoding.size current.1.2.code ≤
      H * (ShapeCode.rawBackedBitEncoding.size
        initial.1.2.code.shape + consumed.length + 1) ^ 9 at hcurrent
    change closedLabelledRawBackedBitEncoding.size current.1.2.code ≤ _
    calc
      _ ≤ H * (ShapeCode.rawBackedBitEncoding.size
          initial.1.2.code.shape + consumed.length + 1) ^ 9 := hcurrent
      _ ≤ H * (2 * (N + 1)) ^ 9 := by
        gcongr
        omega
      _ = (H * 512) * q := by
        change H * (2 * (N + 1)) ^ 9 =
          (H * 512) * (N + 1) ^ 9
        rw [mul_pow]
        norm_num [mul_assoc]
  have hfactors := guardedFactorStateAfter_factorBits_le
    P newLeft newRight family initial consumed
  have hfactors' :
      (listBitEncoding (valueBitEncoding P)).size current.2 ≤
        (2 * B + 3) * N := by
    change (listBitEncoding (valueBitEncoding P)).size current.2 ≤
      (listBitEncoding (valueBitEncoding P)).size initial.2 +
        2 * (B + 1) * consumed.length at hfactors
    have hcost :
        2 * (B + 1) * consumed.length ≤
          2 * (B + 1) * N :=
      Nat.mul_le_mul_left _ hmarkers
    calc
      _ ≤ (listBitEncoding (valueBitEncoding P)).size initial.2 +
          2 * (B + 1) * consumed.length := hfactors
      _ ≤ N + 2 * (B + 1) * N := by omega
      _ = (2 * B + 3) * N := by ring
  have hstate := guardedFactorStateBitEncoding_size
    P newLeft newRight current
  change S.size current ≤ _
  rw [monomialMajorant_eval]
  change S.size current ≤
    (2 * H * 512 + 2 * B + 10) * q
  rw [hstate]
  calc
    2 * (2 *
        (positiveClosedPaletteHostBitEncoding
          P newLeft newRight).size current.1.1 + 1 +
        (closedPalettePlaneCodeBitEncoding
          (P.palette.extend newLeft newRight)).size current.1.2) +
        1 + (listBitEncoding (valueBitEncoding P)).size current.2 ≤
      (2 * H * 512) * q + (2 * B + 7) * N + 3 := by
      have hscaled :
          2 * ((H * 512) * q) =
            (2 * H * 512) * q := by ring
      have hcombined :
          (2 * B + 3) * N + 4 * N =
            (2 * B + 7) * N := by ring
      have hanchor4 := Nat.mul_le_mul_left 4 hanchor
      have hcurrent2 := Nat.mul_le_mul_left 2 hcurrent'
      omega
    _ ≤ (2 * H * 512 + 2 * B + 10) * q := by
      have hN' : N ≤ q := by omega
      have hconstant := Nat.mul_le_mul_left (2 * B + 7) hN'
      have hthree : 3 ≤ 3 * q := by omega
      calc
        (2 * H * 512) * q + (2 * B + 7) * N + 3 ≤
            (2 * H * 512) * q + (2 * B + 7) * q + 3 * q := by
          omega
        _ = (2 * H * 512 + 2 * B + 10) * q := by ring

end Undec.Core.Holant.Bridge
