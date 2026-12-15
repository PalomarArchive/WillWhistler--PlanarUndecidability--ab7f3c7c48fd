module

public import Undec.Core.Holant.Bridge.ChallengeClosedOfficialEncoding
public import Undec.Core.Holant.Bridge.ChallengeDisjoint
public import Undec.Core.Holant.Statement.DisjointUnionMachine
public import Undec.Core.Holant.Complexity.Structured.ProductRouting

/-!
# Certified planar-input disjoint union as a finite machine

The official three-bit statement input is translated to the raw Boolean code
and then sent through the statement-code union program. The output uses a
decodable raw-backed encoding of the certified planar subtype. The semantic
constructor and its planarity proof are from `ChallengeDisjoint`.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

/-- A certified planar input with the same bytes as its reusable raw code.
The decoder validates the certificate; only the encoder is used by the TM2
time statement. -/
noncomputable def planeInputRawBackedBitEncoding
    {d : ℕ} (P : Presentation d) :
    BitEncoding (PlaneInput P) := by
  classical
  exact
    { encode := fun input => rawCodeBitEncoding.encode input.val
      decode := fun bits => do
        let code ← rawCodeBitEncoding.decode bits
        if h : code.WellFormed P.palette ∧ code.IsPlane then
          some ⟨code, h⟩
        else none
      decode_encode := by
        intro input
        rcases input with ⟨code, h⟩
        simp [rawCodeBitEncoding.decode_encode, h] }

/-- Exact input-word translation from one official certified code to its
raw-backed statement record. -/
noncomputable def erasePlaneInputProgram
    {d : ℕ} (P : Presentation d) :
    Program (PlaneInput P) RawCode
      (planeInputBitEncoding P) rawCodeBitEncoding where
  run input := input.val
  outputSize := ClosedOfficialEncoding.planeInput_rawCode_outputSize P
  polytime := ClosedOfficialEncoding.planeInput_rawCode_polytime P

/-- Parallel input translation followed by the total raw-code union TM2. -/
noncomputable def planeInputDisjointUnionRawProgram
    {d : ℕ} (P : Presentation d) :
    Program (PlaneInput P × PlaneInput P) RawCode
      (prodBitEncoding (planeInputBitEncoding P)
        (planeInputBitEncoding P))
      rawCodeBitEncoding :=
  ({ run := fun pair : RawCode × RawCode =>
        pair.1.disjointUnion pair.2
     outputSize := RawCode.disjointUnion_polynomialOutputSize
     polytime := RawCode.disjointUnion_polytime } :
      Program (RawCode × RawCode) RawCode
        (prodBitEncoding rawCodeBitEncoding rawCodeBitEncoding)
        rawCodeBitEncoding).comp
    ((erasePlaneInputProgram P).parallel
      (erasePlaneInputProgram P))

/-- The complete certified union has a finite polynomial-time TM2 under
official input bits and decodable raw-backed output bits. -/
theorem planeInputDisjointUnion_polytime_rawBacked
    {d : ℕ} (P : Presentation d) :
    PolytimeComputable
      (prodBitEncoding (planeInputBitEncoding P)
        (planeInputBitEncoding P))
      (planeInputRawBackedBitEncoding P)
      (fun input : PlaneInput P × PlaneInput P =>
        planeInputDisjointUnion P input.1 input.2) := by
  exact PolytimeComputable.transport_encoding
    (inputMap := id)
    (rawFunction := (planeInputDisjointUnionRawProgram P).run)
    (function := fun input : PlaneInput P × PlaneInput P =>
      planeInputDisjointUnion P input.1 input.2)
    (fun _ => rfl)
    (fun input => by
      rcases input with ⟨first, second⟩
      rfl)
    (planeInputDisjointUnionRawProgram P).polytime

/-- The same composition gives polynomial encoded growth for the certified
output on the official input encoding. -/
theorem planeInputDisjointUnion_polynomialOutputSize_rawBacked
    {d : ℕ} (P : Presentation d) :
    PolynomialOutputSize
      (prodBitEncoding (planeInputBitEncoding P)
        (planeInputBitEncoding P))
      (planeInputRawBackedBitEncoding P)
      (fun input : PlaneInput P × PlaneInput P =>
        planeInputDisjointUnion P input.1 input.2) := by
  exact PolynomialOutputSize.transport_encoding
    (inputMap := id)
    (rawFunction := (planeInputDisjointUnionRawProgram P).run)
    (function := fun input : PlaneInput P × PlaneInput P =>
      planeInputDisjointUnion P input.1 input.2)
    (fun _ => rfl)
    (fun input => by
      rcases input with ⟨first, second⟩
      rfl)
    (planeInputDisjointUnionRawProgram P).outputSize

/-- The raw-backed subtype encoding also makes repeated planar unions
composable without returning to the official bracketed alphabet. -/
theorem planeInputDisjointUnion_polytime_rawBackedInput
    {d : ℕ} (P : Presentation d) :
    PolytimeComputable
      (prodBitEncoding (planeInputRawBackedBitEncoding P)
        (planeInputRawBackedBitEncoding P))
      (planeInputRawBackedBitEncoding P)
      (fun input : PlaneInput P × PlaneInput P =>
        planeInputDisjointUnion P input.1 input.2) := by
  exact PolytimeComputable.transport_encoding
    (inputMap := fun input : PlaneInput P × PlaneInput P =>
      (input.1.val, input.2.val))
    (rawFunction := fun input : RawCode × RawCode =>
      input.1.disjointUnion input.2)
    (function := fun input : PlaneInput P × PlaneInput P =>
      planeInputDisjointUnion P input.1 input.2)
    (fun input => by
      rcases input with ⟨first, second⟩
      rfl)
    (fun input => by
      rcases input with ⟨first, second⟩
      rfl)
    RawCode.disjointUnion_polytime

/-- Polynomial output growth for the composable certified union. -/
theorem planeInputDisjointUnion_polynomialOutputSize_rawBackedInput
    {d : ℕ} (P : Presentation d) :
    PolynomialOutputSize
      (prodBitEncoding (planeInputRawBackedBitEncoding P)
        (planeInputRawBackedBitEncoding P))
      (planeInputRawBackedBitEncoding P)
      (fun input : PlaneInput P × PlaneInput P =>
        planeInputDisjointUnion P input.1 input.2) := by
  exact PolynomialOutputSize.transport_encoding
    (inputMap := fun input : PlaneInput P × PlaneInput P =>
      (input.1.val, input.2.val))
    (rawFunction := fun input : RawCode × RawCode =>
      input.1.disjointUnion input.2)
    (function := fun input : PlaneInput P × PlaneInput P =>
      planeInputDisjointUnion P input.1 input.2)
    (fun input => by
      rcases input with ⟨first, second⟩
      rfl)
    (fun input => by
      rcases input with ⟨first, second⟩
      rfl)
    RawCode.disjointUnion_polynomialOutputSize

/-- Proof-carrying certified union for subsequent raw-backed gadget
programs. -/
noncomputable def planeInputDisjointUnionRawBackedProgram
    {d : ℕ} (P : Presentation d) :
    Program (PlaneInput P × PlaneInput P) (PlaneInput P)
      (prodBitEncoding (planeInputRawBackedBitEncoding P)
        (planeInputRawBackedBitEncoding P))
      (planeInputRawBackedBitEncoding P) where
  run input := planeInputDisjointUnion P input.1 input.2
  outputSize :=
    planeInputDisjointUnion_polynomialOutputSize_rawBackedInput P
  polytime :=
    planeInputDisjointUnion_polytime_rawBackedInput P

end Undec.Core.Holant.Bridge
