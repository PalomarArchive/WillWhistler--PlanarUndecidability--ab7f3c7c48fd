module

public import Undec.Core.Holant.Bridge.GadgetForeignPresenceMachine
public import Undec.Core.Holant.Complexity.Structured.Conditional

/-!
# Total guarded substitution with a positive anchor

The one-step substitution circuit requires a positive foreign count. For
iteration, an input retains one original positive host as an anchor. When
the current host has no foreign label, the selector supplies that anchor
to the circuit and then chooses the idle output `(current, 1)`. Every
component, including the branch test and final selection, is a standard
polynomial-time TM2. The anchor is carried in the state for later folds.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Encoding

variable {d : ℕ} (P : Presentation d)
variable (newLeft newRight : List (Statement.Signature P.K d))

local notation:max "closedEncoding" P:arg newLeft:arg newRight:arg =>
  closedPalettePlaneCodeBitEncoding
    (Palette.extend (Presentation.palette P) newLeft newRight)

local notation:max "positiveEncoding" P:arg newLeft:arg newRight:arg =>
  positiveClosedPaletteHostBitEncoding P newLeft newRight

local notation:max "anchoredEncoding" P:arg newLeft:arg newRight:arg =>
  prodBitEncoding
    (positiveEncoding P newLeft newRight)
    (closedEncoding P newLeft newRight)

local notation:max "stepOutputEncoding" P:arg newLeft:arg newRight:arg =>
  prodBitEncoding
    (closedEncoding P newLeft newRight)
    (valueBitEncoding P)

/-- The anchor is a certified positive host; the current host may have
zero foreign labels. -/
abbrev AnchoredHost :=
  PositiveClosedPaletteHost P newLeft newRight ×
    ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight)

private noncomputable def anchorCodeProgram :
    Program
      (PositiveClosedPaletteHost P newLeft newRight)
      (ClosedPalettePlaneCode
        (P.palette.extend newLeft newRight))
      (positiveEncoding P newLeft newRight)
      (closedEncoding P newLeft newRight) where
  run := Subtype.val
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := Subtype.val)
      (function := Subtype.val)
      (raw := (Program.identity
        (closedEncoding P newLeft newRight)).outputSize)
    · intro input
      rfl
    · intro input
      rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := Subtype.val)
      (function := Subtype.val)
      (raw := (Program.identity
        (closedEncoding P newLeft newRight)).polytime)
    · intro input
      rfl
    · intro input
      rfl

private noncomputable def currentCodeProgram :
    Program (AnchoredHost P newLeft newRight)
      (ClosedPalettePlaneCode
        (P.palette.extend newLeft newRight))
      (anchoredEncoding P newLeft newRight)
      (closedEncoding P newLeft newRight) :=
  projectSecond
    (positiveEncoding P newLeft newRight)
    (closedEncoding P newLeft newRight)

private noncomputable def anchorFromPairProgram :
    Program (AnchoredHost P newLeft newRight)
      (ClosedPalettePlaneCode
        (P.palette.extend newLeft newRight))
      (anchoredEncoding P newLeft newRight)
      (closedEncoding P newLeft newRight) :=
  (anchorCodeProgram P newLeft newRight).comp
    (projectFirst
      (positiveEncoding P newLeft newRight)
      (closedEncoding P newLeft newRight))

private noncomputable def currentForeignProgram :
    Program (AnchoredHost P newLeft newRight) Bool
      (anchoredEncoding P newLeft newRight)
      boolBitEncoding :=
  (closedForeignPresentProgram P newLeft newRight).comp
    (currentCodeProgram P newLeft newRight)

private noncomputable def rawChoosePositiveProgram :
    Program (AnchoredHost P newLeft newRight)
      (ClosedPalettePlaneCode
        (P.palette.extend newLeft newRight))
      (anchoredEncoding P newLeft newRight)
      (closedEncoding P newLeft newRight) :=
  (selectByBool (closedEncoding P newLeft newRight)).comp
    ((currentForeignProgram P newLeft newRight).fanout
      ((currentCodeProgram P newLeft newRight).fanout
        (anchorFromPairProgram P newLeft newRight)))

/-- Choose the current host when positive and otherwise choose the
positive anchor. The chosen host always satisfies the one-step input
predicate. -/
noncomputable def AnchoredHost.choosePositive
    (input : AnchoredHost P newLeft newRight) :
    PositiveClosedPaletteHost P newLeft newRight := by
  by_cases hpositive : 0 <
      foreignVertexCount P.palette input.2.code
  · exact ⟨input.2, hpositive⟩
  · exact input.1

/-- Costed selection of a valid positive host for the replacement
circuit, including the zero-foreign idle case. -/
noncomputable def choosePositiveProgram :
    Program (AnchoredHost P newLeft newRight)
      (PositiveClosedPaletteHost P newLeft newRight)
      (anchoredEncoding P newLeft newRight)
      (positiveEncoding P newLeft newRight) where
  run := AnchoredHost.choosePositive P newLeft newRight
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := id)
      (function := AnchoredHost.choosePositive
        P newLeft newRight)
      (raw := (rawChoosePositiveProgram
        P newLeft newRight).outputSize)
    · intro input
      rfl
    · intro input
      by_cases hpositive :
          0 < foreignVertexCount P.palette input.2.code
      · simp [rawChoosePositiveProgram,
          currentForeignProgram,
          currentCodeProgram, anchorFromPairProgram,
          anchorCodeProgram, closedForeignPresentProgram,
          AnchoredHost.choosePositive, hpositive]; rfl
      · simp [rawChoosePositiveProgram,
          currentForeignProgram,
          currentCodeProgram, anchorFromPairProgram,
          anchorCodeProgram, closedForeignPresentProgram,
          AnchoredHost.choosePositive, hpositive]; rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := id)
      (function := AnchoredHost.choosePositive
        P newLeft newRight)
      (raw := (rawChoosePositiveProgram
        P newLeft newRight).polytime)
    · intro input
      rfl
    · intro input
      by_cases hpositive :
          0 < foreignVertexCount P.palette input.2.code
      · simp [rawChoosePositiveProgram,
          currentForeignProgram,
          currentCodeProgram, anchorFromPairProgram,
          anchorCodeProgram, closedForeignPresentProgram,
          AnchoredHost.choosePositive, hpositive]; rfl
      · simp [rawChoosePositiveProgram,
          currentForeignProgram,
          currentCodeProgram, anchorFromPairProgram,
          anchorCodeProgram, closedForeignPresentProgram,
          AnchoredHost.choosePositive, hpositive]; rfl

private noncomputable def idleStepProgram :
    Program (AnchoredHost P newLeft newRight)
      (ClosedPalettePlaneCode
        (P.palette.extend newLeft newRight) × P.K)
      (anchoredEncoding P newLeft newRight)
      (stepOutputEncoding P newLeft newRight) :=
  (currentCodeProgram P newLeft newRight).fanout
    (constant (anchoredEncoding P newLeft newRight)
      (valueBitEncoding P) 1)

private noncomputable def rawGuardedStepProgram
    (family : FixedPaletteSubstitution P newLeft newRight) :
    Program (AnchoredHost P newLeft newRight)
      (ClosedPalettePlaneCode
        (P.palette.extend newLeft newRight) × P.K)
      (anchoredEncoding P newLeft newRight)
      (stepOutputEncoding P newLeft newRight) :=
  (selectByBool (stepOutputEncoding P newLeft newRight)).comp
    ((currentForeignProgram P newLeft newRight).fanout
      (((certifiedFirstForeignStepProgram
        P newLeft newRight family).comp
          (choosePositiveProgram P newLeft newRight)).fanout
        (idleStepProgram P newLeft newRight)))

/-- The total semantic update used by a bounded fold. -/
noncomputable def AnchoredHost.guardedStep
    (family : FixedPaletteSubstitution P newLeft newRight)
    (input : AnchoredHost P newLeft newRight) :
    ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight) × P.K :=
  if hpositive : 0 < foreignVertexCount P.palette input.2.code then
    (certifiedFirstForeignStepProgram
      P newLeft newRight family).run ⟨input.2, hpositive⟩
  else
    (input.2, 1)

/-- A standard polynomial-time TM2 performs a replacement while foreign
labels remain and otherwise returns the current host and scalar one. -/
@[no_expose]
noncomputable def guardedStepProgram
    (family : FixedPaletteSubstitution P newLeft newRight) :
    Program (AnchoredHost P newLeft newRight)
      (ClosedPalettePlaneCode
        (P.palette.extend newLeft newRight) × P.K)
      (anchoredEncoding P newLeft newRight)
      (stepOutputEncoding P newLeft newRight) :=
  (rawGuardedStepProgram P newLeft newRight family).transport
    (AnchoredHost.guardedStep P newLeft newRight family)
    (by
      intro input
      by_cases hpositive :
          0 < foreignVertexCount P.palette input.2.code
      · simp [rawGuardedStepProgram,
          currentForeignProgram, choosePositiveProgram,
          currentCodeProgram, idleStepProgram,
          AnchoredHost.guardedStep, AnchoredHost.choosePositive,
          closedForeignPresentProgram, hpositive]
      · simp [rawGuardedStepProgram,
          currentForeignProgram, choosePositiveProgram,
          currentCodeProgram, idleStepProgram,
          AnchoredHost.guardedStep, AnchoredHost.choosePositive,
          closedForeignPresentProgram, hpositive])

/-- The guarded step is idle exactly when the current host has no
foreign vertex. -/
theorem guardedStepProgram_zero
    (family : FixedPaletteSubstitution P newLeft newRight)
    (input : AnchoredHost P newLeft newRight)
    (hzero : foreignVertexCount P.palette input.2.code = 0) :
    (guardedStepProgram P newLeft newRight family).run input =
      (input.2, 1) := by
  simp [guardedStepProgram, AnchoredHost.guardedStep,
    hzero]

/-- On a positive current host, the guarded step runs the certified
first-foreign replacement. -/
theorem guardedStepProgram_pos
    (family : FixedPaletteSubstitution P newLeft newRight)
    (input : AnchoredHost P newLeft newRight)
    (hpositive : 0 < foreignVertexCount P.palette input.2.code) :
    (guardedStepProgram P newLeft newRight family).run input =
      (certifiedFirstForeignStepProgram
        P newLeft newRight family).run ⟨input.2, hpositive⟩ := by
  simp [guardedStepProgram, AnchoredHost.guardedStep,
    hpositive]

/-- The total update decreases the foreign count by one while positive
and otherwise leaves the count at zero. -/
theorem guardedStepProgram_count
    (family : FixedPaletteSubstitution P newLeft newRight)
    (input : AnchoredHost P newLeft newRight) :
    foreignVertexCount P.palette
        ((guardedStepProgram P newLeft newRight
          family).run input).1.code =
      foreignVertexCount P.palette input.2.code - 1 := by
  by_cases hpositive :
      0 < foreignVertexCount P.palette input.2.code
  · rw [guardedStepProgram_pos P newLeft newRight
      family input hpositive]
    have hcount := certifiedFirstForeignStep_count_add_one
      P newLeft newRight family
      (⟨input.2, hpositive⟩ :
        PositiveClosedPaletteHost P newLeft newRight)
    change foreignVertexCount P.palette
        ((certifiedFirstForeignStepProgram
          P newLeft newRight family).run
            (⟨input.2, hpositive⟩ :
              PositiveClosedPaletteHost P newLeft newRight)).1.code + 1 =
      foreignVertexCount P.palette input.2.code at hcount
    omega
  · have hzero : foreignVertexCount P.palette input.2.code = 0 :=
      Nat.eq_zero_of_not_pos hpositive
    rw [guardedStepProgram_zero P newLeft newRight
      family input hzero]
    simp [hzero]

/-- Every branch returns a nonzero scalar. -/
theorem guardedStepProgram_scalar_ne_zero
    (family : FixedPaletteSubstitution P newLeft newRight)
    (input : AnchoredHost P newLeft newRight) :
    ((guardedStepProgram P newLeft newRight
      family).run input).2 ≠ 0 := by
  by_cases hpositive :
      0 < foreignVertexCount P.palette input.2.code
  · rw [guardedStepProgram_pos P newLeft newRight
      family input hpositive]
    exact certifiedFirstForeignStep_scalar_ne_zero
      P newLeft newRight family ⟨input.2, hpositive⟩
  · have hzero : foreignVertexCount P.palette input.2.code = 0 :=
      Nat.eq_zero_of_not_pos hpositive
    rw [guardedStepProgram_zero P newLeft newRight
      family input hzero]
    exact one_ne_zero

/-- The value relation remains exact across the idle branch. -/
theorem guardedStepProgram_value
    (family : FixedPaletteSubstitution P newLeft newRight)
    (input : AnchoredHost P newLeft newRight) :
    ((guardedStepProgram P newLeft newRight
      family).run input).1.diagramValue =
      ((guardedStepProgram P newLeft newRight
        family).run input).2 * input.2.diagramValue := by
  by_cases hpositive :
      0 < foreignVertexCount P.palette input.2.code
  · rw [guardedStepProgram_pos P newLeft newRight
      family input hpositive]
    exact certifiedFirstForeignStep_value
      P newLeft newRight family ⟨input.2, hpositive⟩
  · have hzero : foreignVertexCount P.palette input.2.code = 0 :=
      Nat.eq_zero_of_not_pos hpositive
    rw [guardedStepProgram_zero P newLeft newRight
      family input hzero]
    simp

end Undec.Core.Holant.Bridge
