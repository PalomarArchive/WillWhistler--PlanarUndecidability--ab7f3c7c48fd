module

public import Undec.Core.Holant.Problem.PlanarThreeColouringOneInThreeClauseDisc
public import Undec.Core.Holant.Problem.PlanarPottsPendantWordSize

/-!
# Official output interface for an ordered clause-disc insertion

The shape-level insertion is already componentwise planar. An explicit
connectedness proof makes its canonical map a `PlanarPottsInput`. The
official public word then has a quadratic length bound in the original
public map word. This does not construct a TM2 printer; source-paid
output length alone is insufficient for a polynomial-time reduction.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

set_option maxRecDepth 4096

variable {code : MapCode}
    (presentation : MapOrderedShapePresentation code)
    (hplane : code.IsPlane)
    (clause : Fin presentation.vertexCount)
    (hdegree : presentation.arity clause = 3)

/-- The exact closed map produced by the ordered clause-disc insertion. -/
noncomputable def oneInThreeClauseDiscMap : MapCode :=
  canonicalMap
    (insertOneInThreeClauseDisc presentation hplane clause hdegree)
    (insertOneInThreeClauseDisc_wellFormed
      presentation hplane clause hdegree)

theorem oneInThreeClauseDiscMap_dartCount :
    (oneInThreeClauseDiscMap
      presentation hplane clause hdegree).dartCount =
        code.dartCount + 34 :=
  (insertOneInThreeClauseDisc_sizes
    presentation hplane clause hdegree).1

theorem oneInThreeClauseDiscMap_isPlanar :
    (oneInThreeClauseDiscMap
      presentation hplane clause hdegree).IsPlanar :=
  insertOneInThreeClauseDisc_isPlanar
    presentation hplane clause hdegree

/-- The single remaining source condition for this constructed map to
be an official connected planar Potts input is stated explicitly. -/
noncomputable def oneInThreeClauseDiscInput
    (hconnected : (oneInThreeClauseDiscMap
      presentation hplane clause hdegree).Connected) :
    PlanarPottsInput := by
  let output := oneInThreeClauseDiscMap
    presentation hplane clause hdegree
  have hpositive : 0 < output.dartCount := by
    rw [oneInThreeClauseDiscMap_dartCount]
    omega
  exact ⟨output,
    (output.isPlanar_iff_isPlane_of_connected
      hconnected hpositive).1
        (oneInThreeClauseDiscMap_isPlanar
          presentation hplane clause hdegree)⟩

@[simp] theorem oneInThreeClauseDiscInput_dartCount
    (hconnected : (oneInThreeClauseDiscMap
      presentation hplane clause hdegree).Connected) :
    (oneInThreeClauseDiscInput
      presentation hplane clause hdegree hconnected).val.dartCount =
        code.dartCount + 34 :=
  oneInThreeClauseDiscMap_dartCount
    presentation hplane clause hdegree

/-- Once connectedness is supplied, the official binary public word
has a concrete quadratic length bound in the old public word. -/
theorem oneInThreeClauseDiscInput_wordLength_le
    (hconnected : (oneInThreeClauseDiscMap
      presentation hplane clause hdegree).Connected) :
    (encodePlanarPottsInput
      (oneInThreeClauseDiscInput
        presentation hplane clause hdegree hconnected)).length ≤
      2 * ((encodePlanarPottsInput
        (⟨code, hplane⟩ : PlanarPottsInput)).length + 35) ^ 2 + 4 := by
  let output := oneInThreeClauseDiscInput
    presentation hplane clause hdegree hconnected
  have hnew := encodePlanarPottsInput_length_le_dartCount output
  have hcount : output.val.dartCount = code.dartCount + 34 :=
    oneInThreeClauseDiscInput_dartCount
      presentation hplane clause hdegree hconnected
  have hnew' :
      (encodePlanarPottsInput output).length ≤
        2 * (code.dartCount + 35) ^ 2 + 4 := by
    rw [hcount] at hnew
    convert hnew using 1
  have hold := dartCount_le_encodePlanarPottsInput_length
    (⟨code, hplane⟩ : PlanarPottsInput)
  have hold' : code.dartCount ≤
      (encodePlanarPottsInput
        (⟨code, hplane⟩ : PlanarPottsInput)).length := by
    simpa using hold
  have hpow : (code.dartCount + 35) ^ 2 ≤
      ((encodePlanarPottsInput
        (⟨code, hplane⟩ : PlanarPottsInput)).length + 35) ^ 2 :=
    Nat.pow_le_pow_left (by omega) _
  exact hnew'.trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hpow) 4)

end Undec.Core.Holant.Problem
