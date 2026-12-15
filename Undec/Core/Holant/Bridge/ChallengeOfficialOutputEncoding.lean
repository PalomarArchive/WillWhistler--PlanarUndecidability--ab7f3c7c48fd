module

public import Undec.Core.Holant.Bridge.ChallengeRawCodeSerializer
public import Undec.Core.Holant.Bridge.ChallengeRelabelMachine

/-!
# Official output words for certified planar code operations

The raw-backed planar subtype is useful for structured machines. The exact
serializer above converts its output to the original challenge encoding.
Thus the existing disjoint-union and edge-relabeling implementations can
return official planar-input words, with no representation assumption hidden
in a polynomial-time claim.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

/-- Reencode one certified planar input from reusable raw bytes to its
official three-bit statement word. -/
theorem planeInput_rawBackedToOfficial_polytime
    {d : ℕ} (P : Presentation d) :
    PolytimeComputable
      (planeInputRawBackedBitEncoding P)
      (planeInputBitEncoding P)
      (id : PlaneInput P → PlaneInput P) := by
  exact PolytimeComputable.transport_encoding
    (rawInputEncoding := rawCodeBitEncoding)
    (rawOutputEncoding :=
      bitizedEncoding encodeRawCode encodeRawCode_injective)
    (rawFunction := id)
    (inputMap := fun input : PlaneInput P => input.val)
    (function := id)
    (fun _ => rfl)
    (fun _ => rfl)
    rawCode_official_serializer_polytime

theorem planeInput_rawBackedToOfficial_outputSize
    {d : ℕ} (P : Presentation d) :
    PolynomialOutputSize
      (planeInputRawBackedBitEncoding P)
      (planeInputBitEncoding P)
      (id : PlaneInput P → PlaneInput P) := by
  exact PolynomialOutputSize.transport_encoding
    (rawInputEncoding := rawCodeBitEncoding)
    (rawOutputEncoding :=
      bitizedEncoding encodeRawCode encodeRawCode_injective)
    (rawFunction := id)
    (inputMap := fun input : PlaneInput P => input.val)
    (function := id)
    (fun _ => rfl)
    (fun _ => rfl)
    rawCode_official_serializer_outputSize

noncomputable def planeInputRawBackedToOfficialProgram
    {d : ℕ} (P : Presentation d) :
    Program (PlaneInput P) (PlaneInput P)
      (planeInputRawBackedBitEncoding P)
      (planeInputBitEncoding P) where
  run := id
  outputSize := planeInput_rawBackedToOfficial_outputSize P
  polytime := planeInput_rawBackedToOfficial_polytime P

/-- Ordered disjoint union has a standard polynomial-time machine with
official input and official output encodings. -/
theorem planeInputDisjointUnion_polytime_official
    {d : ℕ} (P : Presentation d) :
    PolytimeComputable
      (prodBitEncoding (planeInputBitEncoding P)
        (planeInputBitEncoding P))
      (planeInputBitEncoding P)
      (fun input : PlaneInput P × PlaneInput P =>
        planeInputDisjointUnion P input.1 input.2) := by
  simpa only [Function.comp_def, id_eq] using
    (PolytimeComputable.comp
      (planeInput_rawBackedToOfficial_polytime P)
      (planeInputDisjointUnion_polytime_rawBacked P)
      (planeInputDisjointUnion_polynomialOutputSize_rawBacked P))

theorem planeInputDisjointUnion_outputSize_official
    {d : ℕ} (P : Presentation d) :
    PolynomialOutputSize
      (prodBitEncoding (planeInputBitEncoding P)
        (planeInputBitEncoding P))
      (planeInputBitEncoding P)
      (fun input : PlaneInput P × PlaneInput P =>
        planeInputDisjointUnion P input.1 input.2) := by
  simpa only [Function.comp_def, id_eq] using
    (PolynomialOutputSize.comp
      (planeInput_rawBackedToOfficial_outputSize P)
      (planeInputDisjointUnion_polynomialOutputSize_rawBacked P))

noncomputable def planeInputDisjointUnionOfficialProgram
    {d : ℕ} (P : Presentation d) :
    Program (PlaneInput P × PlaneInput P) (PlaneInput P)
      (prodBitEncoding (planeInputBitEncoding P)
        (planeInputBitEncoding P))
      (planeInputBitEncoding P) where
  run input := planeInputDisjointUnion P input.1 input.2
  outputSize := planeInputDisjointUnion_outputSize_official P
  polytime := planeInputDisjointUnion_polytime_official P

/-- The certified edge-relabeling request retains its raw-backed input
representation, and now emits the official planar-input representation. -/
theorem planeRelabel_polytime_officialOutput
    {d : ℕ} (P : Presentation d) :
    PolytimeComputable
      (planeRelabelRawBackedBitEncoding P)
      (planeInputBitEncoding P)
      (PlaneRelabelRequest.relabel (P := P)) := by
  simpa only [Function.comp_def, id_eq] using
    (PolytimeComputable.comp
      (planeInput_rawBackedToOfficial_polytime P)
      (planeRelabel_polytime_rawBacked P)
      (planeRelabel_polynomialOutputSize_rawBacked P))

theorem planeRelabel_outputSize_officialOutput
    {d : ℕ} (P : Presentation d) :
    PolynomialOutputSize
      (planeRelabelRawBackedBitEncoding P)
      (planeInputBitEncoding P)
      (PlaneRelabelRequest.relabel (P := P)) := by
  simpa only [Function.comp_def, id_eq] using
    (PolynomialOutputSize.comp
      (planeInput_rawBackedToOfficial_outputSize P)
      (planeRelabel_polynomialOutputSize_rawBacked P))

noncomputable def planeRelabelOfficialOutputProgram
    {d : ℕ} (P : Presentation d) :
    Program (PlaneRelabelRequest P) (PlaneInput P)
      (planeRelabelRawBackedBitEncoding P)
      (planeInputBitEncoding P) where
  run := PlaneRelabelRequest.relabel
  outputSize := planeRelabel_outputSize_officialOutput P
  polytime := planeRelabel_polytime_officialOutput P

/-- The official request frames the explicit image table together with an
official planar input; the result is an official planar input as well. -/
theorem planeRelabel_polytime_official
    {d : ℕ} (P : Presentation d) :
    PolytimeComputable
      (planeRelabelOfficialBitEncoding P)
      (planeInputBitEncoding P)
      (PlaneRelabelRequest.relabel (P := P)) := by
  simpa only [Function.comp_def, id_eq] using
    (PolytimeComputable.comp
      (planeInput_rawBackedToOfficial_polytime P)
      (planeRelabel_polytime_officialInput P)
      (planeRelabel_polynomialOutputSize_officialInput P))

theorem planeRelabel_outputSize_official
    {d : ℕ} (P : Presentation d) :
    PolynomialOutputSize
      (planeRelabelOfficialBitEncoding P)
      (planeInputBitEncoding P)
      (PlaneRelabelRequest.relabel (P := P)) := by
  simpa only [Function.comp_def, id_eq] using
    (PolynomialOutputSize.comp
      (planeInput_rawBackedToOfficial_outputSize P)
      (planeRelabel_polynomialOutputSize_officialInput P))

noncomputable def planeRelabelFullyOfficialProgram
    {d : ℕ} (P : Presentation d) :
    Program (PlaneRelabelRequest P) (PlaneInput P)
      (planeRelabelOfficialBitEncoding P)
      (planeInputBitEncoding P) where
  run := PlaneRelabelRequest.relabel
  outputSize := planeRelabel_outputSize_official P
  polytime := planeRelabel_polytime_official P

end Undec.Core.Holant.Bridge
