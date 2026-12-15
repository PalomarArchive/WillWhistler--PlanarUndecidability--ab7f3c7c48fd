module

public import Undec.Core.Holant.Complexity.Structured.FixedRationalCircuit
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Tactic

/-!
# Determinants of fixed-size rational matrix circuits

For a fixed matrix size, the Leibniz formula is a fixed finite circuit.
This module compiles it from proof-carrying rational entry programs, using
finite products for each permutation and a finite sum over permutations.
The permutation family is fixed by the matrix dimension, so it is not a
runtime enumeration supplied by the input.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.Structured

/-- One signed Leibniz product for a fixed permutation. -/
noncomputable def permutationDeterminantTermProgram
    {Input : Type}
    (inputEncoding : BitEncoding Input)
    (dimension : ℕ)
    (entry : Fin dimension → Fin dimension →
      Program Input ℚ
        inputEncoding ratBitEncoding)
    (permutation : Equiv.Perm (Fin dimension)) :
    Program Input ℚ
      inputEncoding ratBitEncoding := by
  classical
  let product :=
    productFixedFinsetPrograms
      inputEncoding Finset.univ
      (fun index : Fin dimension =>
        entry (permutation index) index)
  let sign :=
    constant inputEncoding ratBitEncoding
      ((↑↑(Equiv.Perm.sign permutation)) : ℚ)
  exact
    rationalMultiplication.comp
      (sign.fanout product)

@[simp] theorem permutationDeterminantTermProgram_run
    {Input : Type}
    (inputEncoding : BitEncoding Input)
    (dimension : ℕ)
    (entry : Fin dimension → Fin dimension →
      Program Input ℚ
        inputEncoding ratBitEncoding)
    (permutation : Equiv.Perm (Fin dimension))
    (input : Input) :
    (permutationDeterminantTermProgram
      inputEncoding dimension entry permutation).run
        input =
      ((↑↑(Equiv.Perm.sign permutation)) : ℚ) *
        ∏ index : Fin dimension,
          (entry (permutation index) index).run
            input := by
  classical
  simp [permutationDeterminantTermProgram]

/-- A fixed-size rational matrix supplied by scalar entry circuits has
a determinant circuit with a standard polynomial-time TM2. -/
noncomputable def fixedRationalDeterminantProgram
    {Input : Type}
    (inputEncoding : BitEncoding Input)
    (dimension : ℕ)
    (entry : Fin dimension → Fin dimension →
      Program Input ℚ
        inputEncoding ratBitEncoding) :
    Program Input ℚ
      inputEncoding ratBitEncoding := by
  classical
  exact
    sumFixedFinsetPrograms
      inputEncoding Finset.univ
      (permutationDeterminantTermProgram
        inputEncoding dimension entry)

@[simp] theorem fixedRationalDeterminantProgram_run
    {Input : Type}
    (inputEncoding : BitEncoding Input)
    (dimension : ℕ)
    (entry : Fin dimension → Fin dimension →
      Program Input ℚ
        inputEncoding ratBitEncoding)
    (input : Input) :
    (fixedRationalDeterminantProgram
      inputEncoding dimension entry).run input =
      (show Matrix (Fin dimension)
          (Fin dimension) ℚ from
        fun row column =>
          (entry row column).run input).det := by
  classical
  simp only [fixedRationalDeterminantProgram,
    sumFixedFinsetPrograms_run,
    permutationDeterminantTermProgram_run]
  exact (Matrix.det_apply'
    (fun row column =>
      (entry row column).run input)).symm

end Undec.Core.Holant.Complexity.Structured
