module

public import Undec.Core.Holant.Bridge.PottsThickeningResponseSize
public import Undec.Core.Holant.Reduction.StructuredFiniteQuery

/-!
# Structured fixed-scalar Potts interpolation reduction

At a fixed algebraic edge weight with non-torsion `1+v`, the public
parallel map row and the exact-field recovery program form a complete
finite-query reduction from planar `q`-colourings to the fixed-`q`
Potts point problem. This is a reduction between these two explicit
map problems; it asserts no classification of the scalar point.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Problem
open Undec.Core.Holant.Problem.Potts
open Undec.Core.Holant.Reduction.Exact

variable {d : ℕ} (P : Presentation d)

/-- Exact costed reduction using the official planar-map query objects,
fixed-field point answers, and standard-TM2 programs for both stages. -/
noncomputable def pottsThickeningStructuredFiniteQuery
    (q : ℕ) (v : P.K)
    (hy0 : 1 + v ≠ 0)
    (hy : ¬ IsOfFinOrder (1 + v)) :
    StructuredFiniteQuery pottsInputBitEncoding
      pottsInputBitEncoding natBitEncoding P.bitEncoding
      (planarQColouringCount q)
      (planarPottsQPointValue P.K q v) where
  queries := parallelSampleQueryListProgram.run
  recover input answers :=
    (pottsThickeningPublicRecoveryProgram P v).run (input, answers)
  correct input :=
    pottsThickeningPublicRecoveryProgram_correct P q v hy0 hy input
  queryProgram := parallelSampleQueryListProgram
  recoveryProgram := pottsThickeningPublicRecoveryProgram P v
  queryProgram_run _ := rfl
  recoveryProgram_run _ := rfl

/-- A polynomial in the public source-map bit length bounds the
complete fixed-field answer transcript for this reduction. -/
theorem pottsThickeningStructuredFiniteQuery_responseBound
    (q : ℕ) (v : P.K)
    (hy0 : 1 + v ≠ 0)
    (hy : ¬ IsOfFinOrder (1 + v)) :
    ∃ bound : Polynomial ℕ,
      ∀ input : PlanarPottsInput,
        (listBitEncoding P.bitEncoding).size
          (((pottsThickeningStructuredFiniteQuery P q v hy0 hy).queries input).map
            (planarPottsQPointValue P.K q v)) ≤
          bound.eval (pottsInputBitEncoding.size input) := by
  simpa only [pottsThickeningStructuredFiniteQuery] using
    pottsThickeningPublicAnswers_exists_polynomial_bound P q v

end Undec.Core.Holant.Bridge
