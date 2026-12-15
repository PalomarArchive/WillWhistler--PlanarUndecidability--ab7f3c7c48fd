module

public import Undec.Core.Holant.Bridge.GadgetGuardedBitSize

/-!
# Encoded correction-list size during guarded substitution

The fold state permits an arbitrary initial factor list. Each subsequent
factor comes from a fixed finite table or is the idle factor one. Its
framed list word therefore grows linearly from the *encoded* initial list,
without an assumption about the initial factors' arithmetic height.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Encoding

variable {d : ℕ} (P : Presentation d)
variable (newLeft newRight : List (Statement.Signature P.K d))
variable (family : FixedPaletteSubstitution P newLeft newRight)

/-- Fixed maximum public word length of any newly introduced factor. -/
noncomputable def guardedFactorBitBound : ℕ :=
  (guardedFactorVocabulary P newLeft newRight family).sup
    (fun factor => (valueBitEncoding P).size factor)

theorem guardedFactorStep_head_size_le
    (state : GuardedFactorState P newLeft newRight) :
    (valueBitEncoding P).size
        ((guardedStepProgram P newLeft newRight family).run
          state.1).2⁻¹ ≤
      guardedFactorBitBound P newLeft newRight family := by
  classical
  have hmember := guardedFactorStep_head_mem
    P newLeft newRight family state
  have hfinite :
      ((guardedStepProgram P newLeft newRight family).run
          state.1).2⁻¹ ∈
        guardedFactorVocabulary P newLeft newRight family := by
    change _ = 1 ∨ _ ∈ family.inverseScalarWeights
      P newLeft newRight at hmember
    rcases hmember with hone | htable
    · exact Finset.mem_insert.mpr (Or.inl hone)
    · exact Finset.mem_insert.mpr (Or.inr htable)
  exact Finset.le_sup hfinite

/-- One step adds only the framed word of one fixed-vocabulary factor. -/
theorem guardedFactorStep_factorBits_le
    (state : GuardedFactorState P newLeft newRight) :
    (listBitEncoding (valueBitEncoding P)).size
        (state.step P newLeft newRight family).2 ≤
      (listBitEncoding (valueBitEncoding P)).size state.2 +
        2 * (guardedFactorBitBound
          P newLeft newRight family + 1) := by
  let factor := ((guardedStepProgram
    P newLeft newRight family).run state.1).2⁻¹
  have hsize := guardedFactorStep_head_size_le
    P newLeft newRight family state
  change (valueBitEncoding P).size factor ≤
    guardedFactorBitBound P newLeft newRight family at hsize
  change (listBitEncoding (valueBitEncoding P)).size
      (factor :: state.2) ≤ _
  rw [listBitEncoding_size, listBitEncoding_size]
  simp only [listEncodingTokenCount]
  omega

/-- Every prefix has a linear factor-list word-size bound from the
arbitrary initial encoded list. -/
theorem guardedFactorStateAfter_factorBits_le
    (initial : GuardedFactorState P newLeft newRight)
    (markers : List Unit) :
    (listBitEncoding (valueBitEncoding P)).size
        (guardedFactorStateAfter P newLeft newRight
          family initial markers).2 ≤
      (listBitEncoding (valueBitEncoding P)).size initial.2 +
        2 * (guardedFactorBitBound
          P newLeft newRight family + 1) * markers.length := by
  induction markers generalizing initial with
  | nil => simp
  | cons marker rest ih =>
      rw [guardedFactorStateAfter_cons]
      have hprefix := ih (initial.step P newLeft newRight family)
      have hstep := guardedFactorStep_factorBits_le
        P newLeft newRight family initial
      simp only [List.length_cons]
      rw [Nat.mul_succ]
      omega

end Undec.Core.Holant.Bridge
