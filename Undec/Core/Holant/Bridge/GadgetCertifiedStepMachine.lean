module

public import Undec.Core.Holant.Bridge.GadgetFirstForeignStepMachine
public import Undec.Core.Holant.Bridge.GadgetScalarFactors

/-!
# A proof-carrying one-step replacement program

The machine from the previous module emits raw code and scalar bytes. This
module equips the output with the closed-planar extended-palette proof that
the semantic substitution already supplies. The certificate changes no
encoded bits, so the same standard TM2 and polynomial bound apply.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Diagram
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Encoding

/-- Decodable raw-backed encoding of a closed certified palette code. -/
noncomputable def closedPalettePlaneCodeBitEncoding
    {K : Type} {d : ℕ} (palette : Palette K d) :
    BitEncoding (ClosedPalettePlaneCode palette) := by
  classical
  exact
    { encode host := closedLabelledRawBackedBitEncoding.encode host.code
      decode bits := do
        let code ← closedLabelledRawBackedBitEncoding.decode bits
        if hplane : PalettePlaneCode palette code then
          if hclosed : code.shape.boundaryCount = 0 then
            some ⟨code, hplane, hclosed⟩
          else none
        else none
      decode_encode host := by
        rcases host with ⟨code, hplane, hclosed⟩
        simp [hplane, hclosed] }

variable {d : ℕ} (P : Presentation d)
variable (newLeft newRight : List (Statement.Signature P.K d))

/-- A closed certified host with at least one foreign vertex. -/
abbrev PositiveClosedPaletteHost :=
  { host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight) //
    0 < foreignVertexCount P.palette host.code }

noncomputable def positiveClosedPaletteHostBitEncoding :
    BitEncoding (PositiveClosedPaletteHost P newLeft newRight) :=
  BitEncoding.restrict
    (closedPalettePlaneCodeBitEncoding
      (P.palette.extend newLeft newRight))
    (fun host => 0 < foreignVertexCount P.palette host.code)

/-- Forget the redundant proof packaging while keeping exactly the same
raw-backed code word. -/
def PositiveClosedPaletteHost.toPositiveForeignHost
    (input : PositiveClosedPaletteHost P newLeft newRight) :
    PositiveForeignHost P newLeft newRight :=
  ⟨input.val.code,
    input.val.plane, input.val.closed, input.property⟩

/-- The semantic certified next host and the scalar found by the same
first-foreign scanner. -/
noncomputable def PositiveClosedPaletteHost.step
    (family : FixedPaletteSubstitution P newLeft newRight)
    (input : PositiveClosedPaletteHost P newLeft newRight) :
    ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight) × P.K :=
  let removed := firstForeignVertex
    P.palette input.val.code input.property
  let hforeign := firstForeignVertex_foreign
    P.palette input.val.code input.property
  (input.val.replaceForeign
      P newLeft newRight family removed hforeign,
    (input.val.replacement
      P newLeft newRight family removed hforeign).scalar)

/-- A standard polynomial-time TM2 computes one certified replacement and
its exact scalar. The proof-carrying output has the raw code's byte word. -/
noncomputable def certifiedFirstForeignStepProgram
    (family : FixedPaletteSubstitution P newLeft newRight) :
    Undec.Core.Holant.Complexity.Structured.Program
      (PositiveClosedPaletteHost P newLeft newRight)
      (ClosedPalettePlaneCode
        (P.palette.extend newLeft newRight) × P.K)
      (positiveClosedPaletteHostBitEncoding P newLeft newRight)
      (prodBitEncoding
        (closedPalettePlaneCodeBitEncoding
          (P.palette.extend newLeft newRight))
        (valueBitEncoding P)) where
  run := PositiveClosedPaletteHost.step
    P newLeft newRight family
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := PositiveClosedPaletteHost.toPositiveForeignHost
        P newLeft newRight)
      (function := PositiveClosedPaletteHost.step
        P newLeft newRight family)
      (raw := (firstForeignSubstitutionProgram
        P newLeft newRight family).outputSize)
    · intro input
      rfl
    · intro input
      rw [firstForeignSubstitutionProgram_run]
      rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := PositiveClosedPaletteHost.toPositiveForeignHost
        P newLeft newRight)
      (function := PositiveClosedPaletteHost.step
        P newLeft newRight family)
      (raw := (firstForeignSubstitutionProgram
        P newLeft newRight family).polytime)
    · intro input
      rfl
    · intro input
      rw [firstForeignSubstitutionProgram_run]
      rfl

/-- Each certified machine step removes one foreign occurrence. -/
theorem certifiedFirstForeignStep_count_lt
    (family : FixedPaletteSubstitution P newLeft newRight)
    (input : PositiveClosedPaletteHost P newLeft newRight) :
    foreignVertexCount P.palette
        ((certifiedFirstForeignStepProgram
          P newLeft newRight family).run input).1.code <
      foreignVertexCount P.palette input.val.code := by
  exact input.val.replaceForeign_count_lt
    P newLeft newRight family
    (firstForeignVertex P.palette input.val.code input.property)
    (firstForeignVertex_foreign P.palette input.val.code
      input.property)

/-- The foreign count drops by exactly one, so a loop started with `n`
foreign vertices has precisely `n` genuine replacement steps. -/
theorem certifiedFirstForeignStep_count_add_one
    (family : FixedPaletteSubstitution P newLeft newRight)
    (input : PositiveClosedPaletteHost P newLeft newRight) :
    foreignVertexCount P.palette
        ((certifiedFirstForeignStepProgram
          P newLeft newRight family).run input).1.code + 1 =
      foreignVertexCount P.palette input.val.code := by
  let removed := firstForeignVertex
    P.palette input.val.code input.property
  let hforeign := firstForeignVertex_foreign
    P.palette input.val.code input.property
  let replacement := input.val.replacement
    P newLeft newRight family removed hforeign
  have hcount := foreignVertexCount_insert_add_one
    P.palette
    (input.val.replacementInput P newLeft newRight
      family removed hforeign)
    hforeign replacement.plane.colorConsistent.1
  exact hcount

/-- The returned scalar is nonzero, as required for exact recovery. -/
theorem certifiedFirstForeignStep_scalar_ne_zero
    (family : FixedPaletteSubstitution P newLeft newRight)
    (input : PositiveClosedPaletteHost P newLeft newRight) :
    ((certifiedFirstForeignStepProgram
      P newLeft newRight family).run input).2 ≠ 0 := by
  exact (input.val.replacement P newLeft newRight family
    (firstForeignVertex P.palette input.val.code input.property)
    (firstForeignVertex_foreign P.palette input.val.code
      input.property)).scalar_ne_zero

/-- Its inverse belongs to the fixed finite correction vocabulary. -/
theorem certifiedFirstForeignStep_inverse_mem
    (family : FixedPaletteSubstitution P newLeft newRight)
    (input : PositiveClosedPaletteHost P newLeft newRight) :
    ((certifiedFirstForeignStepProgram
      P newLeft newRight family).run input).2⁻¹ ∈
      family.inverseScalarWeights P newLeft newRight := by
  exact family.replacement_inverseScalar_mem
    P newLeft newRight input.val
    (firstForeignVertex P.palette input.val.code input.property)
    (firstForeignVertex_foreign P.palette input.val.code
      input.property)

/-- The certified step's scalar is exactly the one multiplying the host
diagram value after insertion. -/
theorem certifiedFirstForeignStep_value
    (family : FixedPaletteSubstitution P newLeft newRight)
    (input : PositiveClosedPaletteHost P newLeft newRight) :
    ((certifiedFirstForeignStepProgram
      P newLeft newRight family).run input).1.diagramValue =
      ((certifiedFirstForeignStepProgram
        P newLeft newRight family).run input).2 *
        input.val.diagramValue := by
  exact input.val.replaceForeign_diagramValue
    P newLeft newRight family
    (firstForeignVertex P.palette input.val.code input.property)
    (firstForeignVertex_foreign P.palette input.val.code
      input.property)

end Undec.Core.Holant.Bridge
