module

public import Undec.Network.Reflection.ThreePalette

/-! The exact working presentation of the reflected three-value palette. -/

@[expose] public section

namespace Undec.Reflection.Three

open SmallPresentationStatements (FP Word)

variable {n m : ℕ} (i : Qbar) (hi : IsPrimitiveRoot i 4) (P : FP n m) (w : Word n)

set_option allowUnsafeReducibility true in
attribute [local reducible] reflectionHolantSetting

/-- The same label and entry lists, interpreted in the field `ℚ(i)`. -/
noncomputable def workingPresentation : Presentation 3 :=
  reflectionHolantPresentation i hi (reflectionFamilyCode (background P) (switch w) (mirror w))

theorem workingPresentation_denotation :
    (workingPresentation i hi P w).denotation = family i P w :=
  reflectionHolantPresentation_denotation i hi _

theorem workingPresentation_finite : (workingPresentation i hi P w).palette.equalities = false :=
  rfl

theorem workingPresentation_right : (workingPresentation i hi P w).palette.right =
    [equality (workingPresentation i hi P w).K 3 2] := rfl

end Undec.Reflection.Three
