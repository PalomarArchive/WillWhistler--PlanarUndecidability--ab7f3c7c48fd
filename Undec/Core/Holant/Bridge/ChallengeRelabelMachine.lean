module

public import Undec.Core.Holant.Bridge.ChallengeDisjointMachine
public import Undec.Core.Holant.Bridge.ChallengeRelabel
public import Undec.Core.Holant.Statement.RelabelMachine

/-!
# Certified planar edge relabeling by an explicit image table

The finite raw machine reads one image index for each edge and performs
defaulted table lookups. The input certificate says that the image table is a
permutation; it has no role in the running-time bound. The planar constructor
from `ChallengeRelabel` supplies the valid output subtype.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

/-- A certified planar input together with a complete edge-permutation
table. -/
structure PlaneRelabelRequest {d : ℕ} (P : Presentation d) where
  raw : RawRelabelRequest
  certified :
    raw.code.WellFormed P.palette ∧ raw.code.IsPlane

def PlaneRelabelRequest.planeInput
    {d : ℕ} {P : Presentation d}
    (request : PlaneRelabelRequest P) : PlaneInput P :=
  ⟨request.raw.code, request.certified⟩

noncomputable def PlaneRelabelRequest.relabel
    {d : ℕ} {P : Presentation d}
    (request : PlaneRelabelRequest P) : PlaneInput P :=
  planeInputRenameEdges P request.planeInput
    request.raw.permutation

/-- Package an existing mathematical permutation as an explicit table
alongside a certified planar query. -/
def PlaneRelabelRequest.ofPermutation
    {d : ℕ} (P : Presentation d)
    (input : PlaneInput P)
    (rename : Equiv.Perm (Fin input.val.edgeCount)) :
    PlaneRelabelRequest P where
  raw := RawRelabelRequest.ofPermutation input.val rename
  certified := input.property

@[simp] theorem PlaneRelabelRequest.relabel_ofPermutation
    {d : ℕ} (P : Presentation d)
    (input : PlaneInput P)
    (rename : Equiv.Perm (Fin input.val.edgeCount)) :
    (PlaneRelabelRequest.ofPermutation P input rename).relabel =
      planeInputRenameEdges P input rename := by
  apply Subtype.ext
  exact RawRelabelRequest.relabel_ofPermutation input.val rename

/-- Machine-level relabeling preserves the exact Holant value of the
certified planar input. -/
theorem holant_planeRelabelRequest
    {d : ℕ} (P : Presentation d)
    (request : PlaneRelabelRequest P) :
    holant P.palette request.relabel.val =
      holant P.palette request.planeInput.val :=
  holant_planeInputRenameEdges P
    request.planeInput request.raw.permutation

/-- Decodable raw-backed input representation. -/
noncomputable def planeRelabelRawBackedBitEncoding
    {d : ℕ} (P : Presentation d) :
    BitEncoding (PlaneRelabelRequest P) := by
  classical
  exact
    { encode request :=
        rawRelabelRequestBitEncoding.encode request.raw
      decode bits := do
        let raw ← rawRelabelRequestBitEncoding.decode bits
        if h : raw.code.WellFormed P.palette ∧
            raw.code.IsPlane then
          some ⟨raw, h⟩
        else none
      decode_encode := by
        intro request
        rcases request with ⟨raw, certified⟩
        simp [rawRelabelRequestBitEncoding.decode_encode,
          certified] }

/-- A certified planar relabeling has exactly the same input and output
bytes as the raw relabeling program. -/
theorem planeRelabel_polytime_rawBacked
    {d : ℕ} (P : Presentation d) :
    PolytimeComputable
      (planeRelabelRawBackedBitEncoding P)
      (planeInputRawBackedBitEncoding P)
      (PlaneRelabelRequest.relabel (P := P)) := by
  exact PolytimeComputable.transport_encoding
    (inputMap := fun request : PlaneRelabelRequest P => request.raw)
    (rawFunction := RawRelabelRequest.relabel)
    (function := PlaneRelabelRequest.relabel (P := P))
    (fun _ => rfl)
    (fun _ => rfl)
    RawRelabelRequest.relabel_polytime

/-- Polynomial encoded growth for the same certified operation. -/
theorem planeRelabel_polynomialOutputSize_rawBacked
    {d : ℕ} (P : Presentation d) :
    PolynomialOutputSize
      (planeRelabelRawBackedBitEncoding P)
      (planeInputRawBackedBitEncoding P)
      (PlaneRelabelRequest.relabel (P := P)) := by
  exact PolynomialOutputSize.transport_encoding
    (inputMap := fun request : PlaneRelabelRequest P => request.raw)
    (rawFunction := RawRelabelRequest.relabel)
    (function := PlaneRelabelRequest.relabel (P := P))
    (fun _ => rfl)
    (fun _ => rfl)
    RawRelabelRequest.relabel_polynomialOutputSize

noncomputable def planeRelabelRawBackedProgram
    {d : ℕ} (P : Presentation d) :
    Program (PlaneRelabelRequest P) (PlaneInput P)
      (planeRelabelRawBackedBitEncoding P)
      (planeInputRawBackedBitEncoding P) where
  run := PlaneRelabelRequest.relabel
  outputSize := planeRelabel_polynomialOutputSize_rawBacked P
  polytime := planeRelabel_polytime_rawBacked P

/-- The permutation table is Boolean-framed and the certified input code
uses the challenge's exact official three-bit alphabet encoding. -/
noncomputable def planeRelabelOfficialBitEncoding
    {d : ℕ} (P : Presentation d) :
    BitEncoding (PlaneRelabelRequest P) := by
  classical
  let base :=
    prodBitEncoding (listBitEncoding natBitEncoding)
      (planeInputBitEncoding P)
  exact
    { encode request :=
        base.encode (request.raw.images, request.planeInput)
      decode bits := do
        let (images, input) ← base.decode bits
        if h : ∃ rename : Equiv.Perm (Fin input.val.edgeCount),
            images = List.ofFn
              (fun edge : Fin input.val.edgeCount =>
                (rename edge).val) then
          some ⟨⟨input.val, images, h⟩, input.property⟩
        else none
      decode_encode := by
        intro request
        rcases request with
          ⟨⟨code, images, valid⟩, certified⟩
        change (do
          let (images', input') ← base.decode
            (base.encode
              (images, (⟨code, certified⟩ : PlaneInput P)))
          if h : ∃ rename : Equiv.Perm
              (Fin input'.val.edgeCount),
              images' = List.ofFn
                (fun edge : Fin input'.val.edgeCount =>
                  (rename edge).val) then
            some (PlaneRelabelRequest.mk
              (RawRelabelRequest.mk input'.val images' h)
              input'.property)
          else none) =
            some (PlaneRelabelRequest.mk
              (RawRelabelRequest.mk code images valid)
              certified)
        rw [base.decode_encode]
        simp [valid] }

/-- The official representation translates to the same raw request bytes
by copying the table and running the proved official input scanner. -/
noncomputable def planeRelabelOfficialToRawProgram
    {d : ℕ} (P : Presentation d) :
    Program (PlaneRelabelRequest P) RawRelabelRequest
      (planeRelabelOfficialBitEncoding P)
      rawRelabelRequestBitEncoding := by
  let parallel :=
    (Program.identity (listBitEncoding natBitEncoding)).parallel
      (erasePlaneInputProgram P)
  let inputMap : PlaneRelabelRequest P →
      List ℕ × PlaneInput P :=
    fun request => (request.raw.images, request.planeInput)
  have hinput (request : PlaneRelabelRequest P) :
      (prodBitEncoding (listBitEncoding natBitEncoding)
        (planeInputBitEncoding P)).encode (inputMap request) =
      (planeRelabelOfficialBitEncoding P).encode request :=
    rfl
  have houtput (request : PlaneRelabelRequest P) :
      (prodBitEncoding (listBitEncoding natBitEncoding)
        rawCodeBitEncoding).encode
          (request.raw.images, request.planeInput.val) =
        rawRelabelRequestBitEncoding.encode request.raw :=
    rfl
  exact
    { run := fun request => request.raw
      outputSize :=
        PolynomialOutputSize.transport_encoding
          (inputMap := inputMap)
          (rawFunction := fun pair : List ℕ × PlaneInput P =>
            (pair.1, pair.2.val))
          (function := fun request : PlaneRelabelRequest P =>
            request.raw)
          hinput houtput parallel.outputSize
      polytime :=
        PolytimeComputable.transport_encoding
          (inputMap := inputMap)
          (rawFunction := fun pair : List ℕ × PlaneInput P =>
            (pair.1, pair.2.val))
          (function := fun request : PlaneRelabelRequest P =>
            request.raw)
          hinput houtput parallel.polytime }

/-- The official-input scanner and raw relabeling TM2 compose with their
intermediate output-size certificate. -/
noncomputable def planeRelabelOfficialRawProgram
    {d : ℕ} (P : Presentation d) :
    Program (PlaneRelabelRequest P) RawCode
      (planeRelabelOfficialBitEncoding P)
      rawCodeBitEncoding :=
  ({ run := RawRelabelRequest.relabel
     outputSize := RawRelabelRequest.relabel_polynomialOutputSize
     polytime := RawRelabelRequest.relabel_polytime } :
      Program RawRelabelRequest RawCode
        rawRelabelRequestBitEncoding rawCodeBitEncoding).comp
    (planeRelabelOfficialToRawProgram P)

/-- Arbitrary certified edge relabeling has a standard polynomial-time
TM2 from the challenge's official planar-input bits to a decodable
raw-backed planar output. -/
theorem planeRelabel_polytime_officialInput
    {d : ℕ} (P : Presentation d) :
    PolytimeComputable
      (planeRelabelOfficialBitEncoding P)
      (planeInputRawBackedBitEncoding P)
      (PlaneRelabelRequest.relabel (P := P)) := by
  exact PolytimeComputable.transport_encoding
    (inputMap := id)
    (rawFunction := (planeRelabelOfficialRawProgram P).run)
    (function := PlaneRelabelRequest.relabel (P := P))
    (fun _ => rfl)
    (fun _ => rfl)
    (planeRelabelOfficialRawProgram P).polytime

/-- Polynomial encoded growth under the exact official input bits. -/
theorem planeRelabel_polynomialOutputSize_officialInput
    {d : ℕ} (P : Presentation d) :
    PolynomialOutputSize
      (planeRelabelOfficialBitEncoding P)
      (planeInputRawBackedBitEncoding P)
      (PlaneRelabelRequest.relabel (P := P)) := by
  exact PolynomialOutputSize.transport_encoding
    (inputMap := id)
    (rawFunction := (planeRelabelOfficialRawProgram P).run)
    (function := PlaneRelabelRequest.relabel (P := P))
    (fun _ => rfl)
    (fun _ => rfl)
    (planeRelabelOfficialRawProgram P).outputSize

/-- Proof-carrying official-input adapter for reduction constructors. -/
noncomputable def planeRelabelOfficialProgram
    {d : ℕ} (P : Presentation d) :
    Program (PlaneRelabelRequest P) (PlaneInput P)
      (planeRelabelOfficialBitEncoding P)
      (planeInputRawBackedBitEncoding P) where
  run := PlaneRelabelRequest.relabel
  outputSize := planeRelabel_polynomialOutputSize_officialInput P
  polytime := planeRelabel_polytime_officialInput P

end Undec.Core.Holant.Bridge
