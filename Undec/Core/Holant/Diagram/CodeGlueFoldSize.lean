module

public import Undec.Core.Holant.Diagram.CodeGlueFold

/-!
# Structural growth of interface gluing

Each pair-glue removes two flags, keeps all vertices, and creates at most one
free circle. The circle bound here is enough to control the total number of
structural table items in an inserted gadget. It is not a binary encoding
bound or a machine-time theorem.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.ShapeCode.InterfaceCode

/-- One interface step creates at most one free circle. -/
theorem step_circles_le {outerBoundaryCount n : ℕ}
    (input : InterfaceCode outerBoundaryCount (n + 1)) :
    input.step.code.circles ≤ input.code.circles + 1 := by
  change
    (input.code.gluePair input.wellFormed
      input.leftLastIndex input.rightLastIndex
      input.leftLastIndex_ne_rightLastIndex).circles ≤
        input.code.circles + 1
  rw [ShapeCode.gluePair_circles]
  split_ifs <;> omega

/-- Closing an interface of arity `n` creates at most `n` free circles. -/
theorem close_circles_le {outerBoundaryCount : ℕ}
    (interfaceArity : ℕ)
    (input : InterfaceCode outerBoundaryCount interfaceArity) :
    (close interfaceArity input).code.circles ≤
      input.code.circles + interfaceArity := by
  induction interfaceArity with
  | zero =>
      simp
  | succ n induction =>
      calc
        (close (n + 1) input).code.circles =
            (close n input.step).code.circles := rfl
        _ ≤ input.step.code.circles + n := induction input.step
        _ ≤ input.code.circles + (n + 1) := by
          have hstep := input.step_circles_le
          omega

/-- The public glued code obeys the same circle bound. -/
theorem glueInterface_circles_le
    {outerBoundaryCount interfaceArity : ℕ}
    (input : InterfaceCode outerBoundaryCount interfaceArity) :
    input.glueInterface.circles ≤
      input.code.circles + interfaceArity :=
  close_circles_le interfaceArity input

end Undec.Core.Holant.Diagram.ShapeCode.InterfaceCode
