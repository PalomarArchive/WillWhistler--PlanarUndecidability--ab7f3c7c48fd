module

public import Undec.Core.Holant.Diagram.CodeGlueFoldBoundaryFlagEmbedding

/-!
# Far-end pairing at every interface port

The pair glue removes interface positions from the end. A selected
pair's far ends become one edge, and the remaining boundary flags
retain their origins. Induction propagates this pairing statement to
any named interface port. The final flags are required to have the
stated exact initial origins; a physical vertex-port origin theorem
provides these in actual gadget insertion.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.ShapeCode.InterfaceCode

open Undec.Core.Holant.Diagram.ShapeCode

def leftInterfaceFlag
    {outer n : ℕ}
    (input : InterfaceCode outer n)
    (port : Fin n) : Fin input.code.flagCount :=
  input.code.boundaryFlag
    (Fin.cast input.boundaryCount_eq.symm
      (leftInterfaceIndex (outerBoundaryCount := outer) port))

def rightInterfaceFlag
    {outer n : ℕ}
    (input : InterfaceCode outer n)
    (port : Fin n) : Fin input.code.flagCount :=
  input.code.boundaryFlag
    (Fin.cast input.boundaryCount_eq.symm
      (rightInterfaceIndex (outerBoundaryCount := outer) port))

@[simp] theorem leftInterfaceFlag_last
    {outer n : ℕ}
    (input : InterfaceCode outer (n + 1)) :
    input.leftInterfaceFlag (Fin.last n) =
      input.code.boundaryFlag input.leftLastIndex := rfl

@[simp] theorem rightInterfaceFlag_last
    {outer n : ℕ}
    (input : InterfaceCode outer (n + 1)) :
    input.rightInterfaceFlag (Fin.last n) =
      input.code.boundaryFlag input.rightLastIndex := rfl

theorem stepFlagEmbedding_leftInterfaceFlag
    {outer n : ℕ}
    (input : InterfaceCode outer (n + 1))
    (port : Fin n) :
    input.stepFlagEmbedding (input.step.leftInterfaceFlag port) =
      input.leftInterfaceFlag port.castSucc := by
  exact input.stepFlagEmbedding_leftBoundaryFlag port

theorem stepFlagEmbedding_rightInterfaceFlag
    {outer n : ℕ}
    (input : InterfaceCode outer (n + 1))
    (port : Fin n) :
    input.stepFlagEmbedding (input.step.rightInterfaceFlag port) =
      input.rightInterfaceFlag port.castSucc := by
  exact input.stepFlagEmbedding_rightBoundaryFlag port

/-- At every interface position, the final flags originating at the
two old boundary far ends form one paired output edge. The origin
premises are fulfilled by surviving physical vertex ports; they rule
out a free boundary strand or a deleted far endpoint. -/
theorem close_pairing_interfaceFar
    {outer : ℕ}
    (arity : ℕ)
    (input : InterfaceCode outer arity)
    (port : Fin arity)
    (firstFinal secondFinal : Fin
      (input.close arity).code.flagCount)
    (hfirstOrigin :
      input.closeFlagEmbedding arity firstFinal =
        input.code.pairing (input.leftInterfaceFlag port))
    (hsecondOrigin :
      input.closeFlagEmbedding arity secondFinal =
        input.code.pairing (input.rightInterfaceFlag port)) :
    (input.close arity).code.pairing firstFinal = secondFinal := by
  induction arity with
  | zero => exact port.elim0
  | succ n ih =>
      by_cases hlast : port = Fin.last n
      · subst port
        exact close_pairing_boundaryFar_lastStep input
          firstFinal secondFinal hfirstOrigin hsecondOrigin
      · have hlt : port.val < n := by
          have hne : port.val ≠ n := by
            intro heq
            apply hlast
            apply Fin.ext
            exact heq
          omega
        let oldPort : Fin n := ⟨port.val, hlt⟩
        have hport : oldPort.castSucc = port := Fin.ext rfl
        rw [← hport] at hfirstOrigin hsecondOrigin
        apply ih input.step oldPort firstFinal secondFinal
        · have hpair :
              input.step.code.pairing
                  (input.step.leftInterfaceFlag oldPort) =
                input.step.closeFlagEmbedding n firstFinal := by
            apply step_pairing_of_survivingMate input
            rw [stepFlagEmbedding_leftInterfaceFlag]
            exact hfirstOrigin.symm
          exact hpair.symm
        · have hpair :
              input.step.code.pairing
                  (input.step.rightInterfaceFlag oldPort) =
                input.step.closeFlagEmbedding n secondFinal := by
            apply step_pairing_of_survivingMate input
            rw [stepFlagEmbedding_rightInterfaceFlag]
            exact hsecondOrigin.symm
          exact hpair.symm

end Undec.Core.Holant.Diagram.ShapeCode.InterfaceCode
