module

public import Undec.Core.Holant.Bridge.GadgetFoldInputMachine
public import Undec.Core.Holant.Bridge.GadgetSubstitutionEncodingSize

/-!
# Resource bounds for every guarded substitution prefix

The generic threaded fold requires bounds for arbitrary initial states,
including states whose current host differs from the retained anchor.
Each genuine replacement adds at most one fixed structural budget to the
vertex and flag counts and to the binary length of the circle counter.
Idle calls preserve the host. These bounds hold after every unit prefix.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Diagram
open Undec.Core.Holant.Encoding

variable {d : ℕ} (P : Presentation d)
variable (newLeft newRight : List (Statement.Signature P.K d))
variable (family : FixedPaletteSubstitution P newLeft newRight)
variable (bound : ℕ)
variable (hbound : family.StructuralBound P newLeft newRight bound)

/-- One guarded call adds at most the fixed vertex budget. -/
theorem guardedStep_vertexCount_le
    (hbound : family.StructuralBound P newLeft newRight bound)
    (input : AnchoredHost P newLeft newRight) :
    ((guardedStepProgram P newLeft newRight family).run
      input).1.code.shape.vertexCount ≤
        input.2.code.shape.vertexCount + bound := by
  by_cases hpositive : 0 < foreignVertexCount P.palette input.2.code
  · rw [guardedStepProgram_pos P newLeft newRight family input hpositive]
    let removed := firstForeignVertex P.palette input.2.code hpositive
    let hforeign := firstForeignVertex_foreign
      P.palette input.2.code hpositive
    have hvertex := input.2.replaceForeign_vertexCount_le
      P newLeft newRight family bound
      (hbound.vertexBound P newLeft newRight family bound)
      removed hforeign
    change (input.2.replaceForeign P newLeft newRight
        family removed hforeign).code.shape.vertexCount ≤
      input.2.code.shape.vertexCount + bound
    omega
  · have hzero : foreignVertexCount P.palette input.2.code = 0 :=
      Nat.eq_zero_of_not_pos hpositive
    rw [guardedStepProgram_zero P newLeft newRight family input hzero]
    simp

/-- One guarded call adds at most the fixed flag budget. -/
theorem guardedStep_flagCount_le
    (hbound : family.StructuralBound P newLeft newRight bound)
    (input : AnchoredHost P newLeft newRight) :
    ((guardedStepProgram P newLeft newRight family).run
      input).1.code.shape.flagCount ≤
        input.2.code.shape.flagCount + bound := by
  by_cases hpositive : 0 < foreignVertexCount P.palette input.2.code
  · rw [guardedStepProgram_pos P newLeft newRight family input hpositive]
    let removed := firstForeignVertex P.palette input.2.code hpositive
    let hforeign := firstForeignVertex_foreign
      P.palette input.2.code hpositive
    have hflag := input.2.replaceForeign_flagCount_le
      P newLeft newRight family removed hforeign
    have hcost := hbound _ _
      (input.2.plane.colorConsistent.1 removed) hforeign
    change ((certifiedFirstForeignStepProgram
        P newLeft newRight family).run
          (⟨input.2, hpositive⟩ :
            PositiveClosedPaletteHost P newLeft newRight)).1.code.shape.flagCount ≤
      input.2.code.shape.flagCount +
        (input.2.replacement P newLeft newRight
          family removed hforeign).gadget.shape.flagCount at hflag
    change gadgetStructuralCost
      (input.2.replacement P newLeft newRight
        family removed hforeign).gadget ≤ bound at hcost
    simp only [gadgetStructuralCost] at hcost
    omega
  · have hzero : foreignVertexCount P.palette input.2.code = 0 :=
      Nat.eq_zero_of_not_pos hpositive
    rw [guardedStepProgram_zero P newLeft newRight family input hzero]
    simp

/-- The numerical circle count increases by at most the fixed gadget
budget in one guarded call. This bound is useful when the initial code
is canonical and has zero free circles. -/
theorem guardedStep_circles_le
    (hbound : family.StructuralBound P newLeft newRight bound)
    (input : AnchoredHost P newLeft newRight) :
    ((guardedStepProgram P newLeft newRight family).run
      input).1.code.shape.circles ≤
        input.2.code.shape.circles + bound := by
  by_cases hpositive : 0 < foreignVertexCount P.palette input.2.code
  · rw [guardedStepProgram_pos P newLeft newRight family input hpositive]
    let removed := firstForeignVertex P.palette input.2.code hpositive
    let hforeign := firstForeignVertex_foreign
      P.palette input.2.code hpositive
    let gadget := (input.2.replacement P newLeft newRight
      family removed hforeign).gadget
    have hcircle := input.2.replaceForeign_circles_le
      P newLeft newRight family removed hforeign
    have harity := input.2.replacement_arity_le_flagCount
      P newLeft newRight family removed hforeign
    have hcost := hbound _ _
      (input.2.plane.colorConsistent.1 removed) hforeign
    change gadgetStructuralCost gadget ≤ bound at hcost
    simp only [gadgetStructuralCost] at hcost
    change ((input.2.replaceForeign P newLeft newRight
      family removed hforeign).code.shape.circles) ≤
        input.2.code.shape.circles + bound
    change (input.2.replaceForeign P newLeft newRight
      family removed hforeign).code.shape.circles ≤
        input.2.code.shape.circles +
          gadget.shape.circles + input.2.code.shape.arity removed at hcircle
    change input.2.code.shape.arity removed ≤
      gadget.shape.flagCount at harity
    omega
  · have hzero : foreignVertexCount P.palette input.2.code = 0 :=
      Nat.eq_zero_of_not_pos hpositive
    rw [guardedStepProgram_zero P newLeft newRight family input hzero]
    simp

/-- The circle counter's *binary word length* increases by at most the
fixed budget. No bound on the numerical value of the input counter is
assumed. -/
theorem guardedStep_circleBits_le
    (hbound : family.StructuralBound P newLeft newRight bound)
    (input : AnchoredHost P newLeft newRight) :
    natBitEncoding.size
      ((guardedStepProgram P newLeft newRight family).run
        input).1.code.shape.circles ≤
          natBitEncoding.size input.2.code.shape.circles + bound := by
  exact (natBitEncoding_size_mono
    (guardedStep_circles_le
      P newLeft newRight family bound hbound input)).trans
        (natBitEncoding_size_add_le _ _)

/-- Every prefix of the factor client has at most linear vertex growth
from the initial current host, independent of the anchor's size. -/
theorem guardedFactorStateAfter_vertexCount_le
    (hbound : family.StructuralBound P newLeft newRight bound)
    (initial : GuardedFactorState P newLeft newRight)
    (markers : List Unit) :
    (guardedFactorStateAfter P newLeft newRight
      family initial markers).1.2.code.shape.vertexCount ≤
      initial.1.2.code.shape.vertexCount + bound * markers.length := by
  induction markers generalizing initial with
  | nil => simp
  | cons marker rest ih =>
      rw [guardedFactorStateAfter_cons]
      have hprefix := ih (initial.step P newLeft newRight family)
      have hstep := guardedStep_vertexCount_le
        P newLeft newRight family bound hbound initial.1
      change (initial.step P newLeft newRight
        family).1.2.code.shape.vertexCount ≤
          initial.1.2.code.shape.vertexCount + bound at hstep
      simp only [List.length_cons]
      nlinarith

/-- Every prefix has at most linear flag growth. -/
theorem guardedFactorStateAfter_flagCount_le
    (hbound : family.StructuralBound P newLeft newRight bound)
    (initial : GuardedFactorState P newLeft newRight)
    (markers : List Unit) :
    (guardedFactorStateAfter P newLeft newRight
      family initial markers).1.2.code.shape.flagCount ≤
      initial.1.2.code.shape.flagCount + bound * markers.length := by
  induction markers generalizing initial with
  | nil => simp
  | cons marker rest ih =>
      rw [guardedFactorStateAfter_cons]
      have hprefix := ih (initial.step P newLeft newRight family)
      have hstep := guardedStep_flagCount_le
        P newLeft newRight family bound hbound initial.1
      change (initial.step P newLeft newRight
        family).1.2.code.shape.flagCount ≤
          initial.1.2.code.shape.flagCount + bound at hstep
      simp only [List.length_cons]
      nlinarith

/-- The numerical free-circle count grows linearly from an arbitrary
initial host. On canonical challenge inputs the initial count is zero. -/
theorem guardedFactorStateAfter_circles_le
    (hbound : family.StructuralBound P newLeft newRight bound)
    (initial : GuardedFactorState P newLeft newRight)
    (markers : List Unit) :
    (guardedFactorStateAfter P newLeft newRight
      family initial markers).1.2.code.shape.circles ≤
      initial.1.2.code.shape.circles + bound * markers.length := by
  induction markers generalizing initial with
  | nil => simp
  | cons marker rest ih =>
      rw [guardedFactorStateAfter_cons]
      have hprefix := ih (initial.step P newLeft newRight family)
      have hstep := guardedStep_circles_le
        P newLeft newRight family bound hbound initial.1
      change (initial.step P newLeft newRight
        family).1.2.code.shape.circles ≤
          initial.1.2.code.shape.circles + bound at hstep
      simp only [List.length_cons]
      nlinarith

/-- The completed factor fold has at most one fixed circle budget per
initial foreign vertex. -/
theorem positiveFactorFoldOutput_circles_le
    (hbound : family.StructuralBound P newLeft newRight bound)
    (input : PositiveClosedPaletteHost P newLeft newRight) :
    (positiveFactorFoldOutput P newLeft newRight
      family input).1.2.code.shape.circles ≤
      input.val.code.shape.circles +
        bound * foreignVertexCount P.palette input.val.code := by
  unfold positiveFactorFoldOutput
  have h := guardedFactorStateAfter_circles_le
    P newLeft newRight family bound hbound
      ((input, input.val), [])
      (List.replicate
        (foreignVertexCount P.palette input.val.code) ())
  simpa using h

/-- The binary circle-counter length, rather than its possibly huge
numerical value, has linear prefix growth. -/
theorem guardedFactorStateAfter_circleBits_le
    (hbound : family.StructuralBound P newLeft newRight bound)
    (initial : GuardedFactorState P newLeft newRight)
    (markers : List Unit) :
    natBitEncoding.size
        (guardedFactorStateAfter P newLeft newRight
          family initial markers).1.2.code.shape.circles ≤
      natBitEncoding.size initial.1.2.code.shape.circles +
        bound * markers.length := by
  induction markers generalizing initial with
  | nil => simp
  | cons marker rest ih =>
      rw [guardedFactorStateAfter_cons]
      have hprefix := ih (initial.step P newLeft newRight family)
      have hstep := guardedStep_circleBits_le
        P newLeft newRight family bound hbound initial.1
      change natBitEncoding.size
          (initial.step P newLeft newRight
            family).1.2.code.shape.circles ≤
        natBitEncoding.size initial.1.2.code.shape.circles +
          bound at hstep
      simp only [List.length_cons]
      nlinarith

end Undec.Core.Holant.Bridge
