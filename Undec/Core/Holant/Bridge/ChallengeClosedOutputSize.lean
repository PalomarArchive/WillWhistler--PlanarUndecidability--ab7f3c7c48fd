module

public import Undec.Core.Holant.Bridge.ChallengeClosedLabelled
public import Undec.Core.Holant.Bridge.ChallengeRawCodeEncoding
public import Undec.Core.Holant.Complexity.SizeRelation

/-!
# Polynomial output growth of the closed-code constructor

The executable constructor has a proved cubic encoded-output bound. This
packages that concrete inequality into the project's generic polynomial
size interface. It does not assert a polynomial-time TM2 implementation.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity

/-- The encoded closed diagram grows polynomially in the Boolean raw-code
representation of its certified input. -/
theorem closedPlaneInput_polynomialOutputSize_rawCode
    {d : ℕ} (P : Presentation d) :
    PolynomiallyBoundedBy
      (fun input : PlaneInput P =>
        (encodeClosedPlaneInput P input).length)
      (fun input : PlaneInput P =>
        rawCodeBitEncoding.size input.val) := by
  let m := P.palette.left.length + P.palette.right.length + 7
  refine ⟨432003 + 2 * m, 3, ?_⟩
  intro input
  let n := rawCodeBitEncoding.size input.val
  let base := n + 1
  have hsource := encodeClosedPlaneInput_length_le_rawBitEncoding P input
  have hcube : (5 * n + 1) ^ 3 ≤ 216 * base ^ 3 := by
    have h : 5 * n + 1 ≤ 6 * base := by
      dsimp [base]
      omega
    have hp := Nat.pow_le_pow_left h 3
    simpa [mul_pow] using hp
  have hbase : 1 ≤ base ^ 3 := by
    exact Nat.one_le_pow 3 base (by dsimp [base]; omega)
  have hn : n ≤ base ^ 3 := by
    have h : base ≤ base ^ 3 := by
      simpa only [pow_one] using
        (pow_le_pow_right' (by dsimp [base]; omega) (show 1 ≤ 3 by omega) :
          base ^ 1 ≤ base ^ 3)
    change n + 1 ≤ (n + 1) ^ 3 at h
    change n ≤ (n + 1) ^ 3
    omega
  have hlabels : n * m ≤ base ^ 3 * m :=
    Nat.mul_le_mul_right m hn
  change (encodeClosedPlaneInput P input).length ≤
    (432003 + 2 * m) * base ^ 3
  dsimp [n, m] at hsource ⊢
  nlinarith [hcube, hlabels, hbase]

/-- The constructor also meets the standard output-size obligation under
the challenge's three-bit planar-input representation. -/
theorem closedPlaneInput_polynomialOutputSize_bitized
    {d : ℕ} (P : Presentation d) :
    PolynomialOutputSize
      (planeInputBitEncoding P)
      closedLabelledBitEncoding
      (closedLabelledPlaneInput P) := by
  change PolynomiallyBoundedBy
    (fun input : PlaneInput P =>
      (encodeClosedPlaneInput P input).length)
    (fun input : PlaneInput P =>
      (planeInputBitEncoding P).size input)
  have hraw : PolynomiallyBoundedBy
      (fun input : PlaneInput P => rawCodeBitEncoding.size input.val)
      (fun input : PlaneInput P =>
        (planeInputBitEncoding P).size input) := by
    refine ⟨3, 1, ?_⟩
    intro input
    have h := rawCodeBitEncoding_size_le_three_planeInputBitEncoding
      P input
    simp only [pow_one]
    omega
  exact (closedPlaneInput_polynomialOutputSize_rawCode P).trans hraw

end Undec.Core.Holant.Bridge
