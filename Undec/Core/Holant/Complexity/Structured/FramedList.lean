module

public import Undec.Core.Holant.Complexity.Structured.Definition
public import Undec.Core.Holant.Complexity.TM2.FramedList

/-!
# Structured self-delimiting-list primitives

Registration of the independently realised framed-list reversal machine at
the proof-carrying structured-program interface.  The primitive is generic
in the element encoding and never decodes an element payload.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.Structured

/-- Structured program for reversing a canonically framed semantic list. -/
def reverseFramedList {α : Type}
    (encoding : BitEncoding α) :
    Program (List α) (List α)
      (listBitEncoding encoding)
      (listBitEncoding encoding) where
  run := List.reverse
  outputSize :=
    TM2FramedList.reverse_polynomialOutputSize
      encoding
  polytime :=
    TM2FramedList.reverse_polytime encoding

@[simp]
theorem reverseFramedList_run {α : Type}
    (encoding : BitEncoding α)
    (values : List α) :
    (reverseFramedList encoding).run values =
      values.reverse :=
  rfl

/-- Reversing a row enumerated by `Fin` reverses its index. This relates the
physical port-table order to the statement's row-port convention. -/
theorem reverseOfFnRev {α : Type} {n : ℕ} (f : Fin n → α) :
    (List.ofFn f).reverse =
      List.ofFn (fun index => f (Fin.rev index)) := by
  apply List.ext_getElem
  · simp
  · intro index hleft hright
    rw [List.getElem_reverse]
    simp [Fin.rev]
    congr 1
    apply Fin.ext
    have hindex : index < n := by simpa using hleft
    change n - 1 - index = n - (index + 1)
    omega

end Undec.Core.Holant.Complexity.Structured
