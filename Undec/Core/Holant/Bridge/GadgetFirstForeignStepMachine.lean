module

public import Undec.Core.Holant.Bridge.GadgetSelectedSubstitutionMachine

/-!
# One complete machine step at the first foreign vertex

The input is a closed planar extended-palette labelled code with at least
one foreign vertex. Its raw-backed word contains only the code. A costed
scanner chooses the first foreign physical vertex and pairs that index with
the original word. The selected-host replacement program then performs the
checked insertion and returns its exact scalar.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Diagram
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Encoding

variable {d : ℕ} (P : Presentation d)
variable (newLeft newRight : List (Statement.Signature P.K d))

/-- A certified closed host with a positive foreign-label count. Its
input bytes are just the raw-backed labelled code. -/
abbrev PositiveForeignHost :=
  { code : LabelledCode (fun _ => Bool × ℕ) //
    PalettePlaneCode (P.palette.extend newLeft newRight) code ∧
      code.shape.boundaryCount = 0 ∧
      0 < foreignVertexCount P.palette code }

noncomputable def positiveForeignHostBitEncoding :
    BitEncoding (PositiveForeignHost P newLeft newRight) :=
  BitEncoding.restrict closedLabelledRawBackedBitEncoding
    (fun code =>
      PalettePlaneCode (P.palette.extend newLeft newRight) code ∧
      code.shape.boundaryCount = 0 ∧
      0 < foreignVertexCount P.palette code)

def PositiveForeignHost.toClosed
    (input : PositiveForeignHost P newLeft newRight) :
    ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight) :=
  ⟨input.val, input.property.1, input.property.2.1⟩

/-- The typed selected host has the scanner's exact numeric output as
its index. The bound and foreignness proofs add no encoded bytes. -/
noncomputable def PositiveForeignHost.firstSelected
    (input : PositiveForeignHost P newLeft newRight) :
    ForeignSelectedHost P newLeft newRight :=
  ⟨⟨input.val, input.property.1.wellFormed,
      firstForeignVertex P.palette input.val input.property.2.2⟩,
    input.property.1,
    input.property.2.1,
    firstForeignVertex_foreign P.palette input.val
      input.property.2.2⟩

private noncomputable def rawFirstForeignProgram :
    Program (LabelledCode (fun _ => Bool × ℕ))
      (LabelledCode (fun _ => Bool × ℕ) × ℕ)
      closedLabelledRawBackedBitEncoding
      (prodBitEncoding closedLabelledRawBackedBitEncoding
        natBitEncoding) :=
  (Program.identity closedLabelledRawBackedBitEncoding).fanout
    (firstForeignVertexProgram P.palette)

/-- A standard polynomial-time TM2 turns the raw-backed host word into
the selected-host word required by the lookup and insertion compiler. -/
noncomputable def firstForeignSelectedHostProgram :
    Program (PositiveForeignHost P newLeft newRight)
      (ForeignSelectedHost P newLeft newRight)
      (positiveForeignHostBitEncoding P newLeft newRight)
      (foreignSelectedHostBitEncoding P newLeft newRight) where
  run := PositiveForeignHost.firstSelected P newLeft newRight
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := Subtype.val)
      (function := PositiveForeignHost.firstSelected
        P newLeft newRight)
      (raw := (rawFirstForeignProgram P).outputSize)
    · intro input
      rfl
    · intro input
      rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := Subtype.val)
      (function := PositiveForeignHost.firstSelected
        P newLeft newRight)
      (raw := (rawFirstForeignProgram P).polytime)
    · intro input
      rfl
    · intro input
      rfl

/-- The complete standard TM2 one-step substitution from a positive
closed host, with exact projective scalar retained in the output word. -/
noncomputable def firstForeignSubstitutionProgram
    (family : FixedPaletteSubstitution P newLeft newRight) :
    Program (PositiveForeignHost P newLeft newRight)
      (LabelledCode (fun _ => Bool × ℕ) × P.K)
      (positiveForeignHostBitEncoding P newLeft newRight)
      (prodBitEncoding closedLabelledRawBackedBitEncoding
        (valueBitEncoding P)) :=
  (foreignReplacementStepProgram P newLeft newRight family).comp
    (firstForeignSelectedHostProgram P newLeft newRight)

/-- The step machine agrees exactly with the semantic replacement
selected by the same scanner. -/
theorem firstForeignSubstitutionProgram_run
    (family : FixedPaletteSubstitution P newLeft newRight)
    (input : PositiveForeignHost P newLeft newRight) :
    (firstForeignSubstitutionProgram
      P newLeft newRight family).run input =
      let host := input.toClosed P newLeft newRight
      let removed := firstForeignVertex
        P.palette input.val input.property.2.2
      let hforeign := firstForeignVertex_foreign
        P.palette input.val input.property.2.2
      ((host.replaceForeign P newLeft newRight
          family removed hforeign).code,
        (host.replacement P newLeft newRight
          family removed hforeign).scalar) := by
  exact foreignReplacementStepProgram_run
    P newLeft newRight family
      (input.firstSelected P newLeft newRight)

/-- One machine step strictly decreases the number of foreign vertices
in its output code. -/
theorem firstForeignSubstitutionProgram_count_lt
    (family : FixedPaletteSubstitution P newLeft newRight)
    (input : PositiveForeignHost P newLeft newRight) :
    foreignVertexCount P.palette
        ((firstForeignSubstitutionProgram
          P newLeft newRight family).run input).1 <
      foreignVertexCount P.palette input.val := by
  rw [firstForeignSubstitutionProgram_run]
  exact (input.toClosed P newLeft newRight).replaceForeign_count_lt
    P newLeft newRight family
    (firstForeignVertex P.palette input.val input.property.2.2)
    (firstForeignVertex_foreign P.palette input.val
      input.property.2.2)

end Undec.Core.Holant.Bridge
