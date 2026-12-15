module

public import Undec.Core.Holant.Statement.LagrangeCoefficientRowSemantics
public import Undec.Core.Holant.Statement.FieldListDotProductProgram
public import Undec.Core.Holant.Complexity.Structured.ProductRouting

/-!
# One Lagrange recovered class count

The indexed coefficient-row program is followed by the variable-length
field dot product. The input keeps the moment row available while the
coefficient row is constructed.
-/

@[expose] public section

namespace Undec.Core.Holant.Statement

open scoped Classical BigOperators
open Undec.Core.Holant.Complexity.Structured
open Polynomial

variable {d : ℕ} (P : Presentation d)

/-- Recover one class count from candidate nodes and power moments in
polynomial time over the fixed presented field. -/
noncomputable def Presentation.lagrangeClassCountProgram :
    Program ((ℕ × List P.K) × List P.K) P.K
      (prodBitEncoding
        (prodBitEncoding natBitEncoding
          (listBitEncoding P.bitEncoding))
        (listBitEncoding P.bitEncoding))
      P.bitEncoding :=
  P.fieldListDotProductProgram.comp
    (P.lagrangeCoefficientRowProgram.mapFirst
      (listBitEncoding P.bitEncoding))

@[simp] theorem Presentation.lagrangeClassCountProgram_run
    (index : ℕ) (nodes moments : List P.K) :
    P.lagrangeClassCountProgram.run
        ((index, nodes), moments) =
      P.fieldListDotProductProgram.run
        (P.lagrangeCoefficientRowProgram.run (index, nodes), moments) :=
  rfl

/-- At an in-range index, the machine evaluates exactly the Lagrange
recovery formula; short moment rows contribute zero in missing places. -/
theorem Presentation.lagrangeClassCountProgram_run_fin
    (nodes moments : List P.K) (i : Fin nodes.length) :
    P.lagrangeClassCountProgram.run
        ((i.val, nodes), moments) =
      ∑ k : Fin nodes.length,
        (Lagrange.basis Finset.univ nodes.get i).coeff k.val *
          moments[k.val]?.getD 0 := by
  rw [P.lagrangeClassCountProgram_run,
    P.fieldListDotProductProgram_run_range]
  have hlength := P.lagrangeCoefficientRowProgram_length nodes i
  rw [hlength]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro index _
  have hindex' : index.val < nodes.length := index.isLt
  have hcoeff := P.lagrangeCoefficientRowProgram_getElem
    nodes i index
  rw [List.getElem?_eq_getElem (by rw [hlength]; exact hindex')]
  simpa using congrArg (fun value => value * moments[index]?.getD 0)
    hcoeff

end Undec.Core.Holant.Statement
