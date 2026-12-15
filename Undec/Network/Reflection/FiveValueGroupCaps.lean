module

public import Undec.Group.HNN.FiveValueReflection
public import Undec.Network.FiveValuePalette
public import Undec.Network.PresentedCaps

/-! Realizing the reflection-compatible capping strings as numbered pictures. -/

@[expose] public section

namespace Undec.FiveValues.Reflection

open SmallPresentationStatements (FP Word)
open Network.Caps

variable {n m : ℕ} (P : FP n m) [Group.IsPerfect P.Group]
  (hn : ∀ i, TwoLetters.displayed P i ≠ 1) (hi : Function.Injective (TwoLetters.displayed P))

/-- The reflection-compatible degrees of the three active Fourier letters. -/
noncomputable def alphabet : FiveValues.Alphabet (DegreeGroup P hn hi) :=
  ⟨degreeAlphabet P hn hi 0, degreeAlphabet P hn hi 1,
    degreeAlphabet_zero_square P hn hi, degreeAlphabet_one_cube P hn hi⟩

omit [Group.IsPerfect P.Group] in
theorem alphabet_read (word : List (Fin 3)) :
    (alphabet P hn hi).read word = read P hn hi word := by
  symm
  exact TwoLetters.eval_unsigned (degreeAlphabet P hn hi) word

private theorem interpret_alphabet (w : Word 2) :
    interpretWord Fin.castSucc FiveValues.dualIndex w = w.map FiveValues.alphabetIndex := by
  apply List.map_congr_left
  rintro ⟨i, b⟩ _
  fin_cases i <;> cases b <;> decide

/-- A trivial source word is trivial using the supplied Fourier capping tiles. -/
theorem testString_wordValue (w : Word n) (hw : P.wordProblem w) :
    wordValue FiveValues.dualIndex (Set.range (cappingString P hn hi)) (testString P hn hi w) = 1 := by
  have holds (i : Fin (m + 2)) :
      wordValue FiveValues.dualIndex (Set.range (cappingString P hn hi))
        (interpretWord Fin.castSucc FiveValues.dualIndex ((presentation P hn hi).relator i)) = 1 := by
    rw [interpret_alphabet]
    exact wordValue_eq_one_of_rel _ _ ⟨i, rfl⟩
  have hc := wordValue_of_presentation (presentation P hn hi) Fin.castSucc FiveValues.dualIndex
    (Set.range (cappingString P hn hi)) holds (testCode P hn hi w) (eval_testCode_capping P hn hi w hw)
  simpa only [interpret_alphabet, testString] using hc

/-- The original switch has a capping picture for a trivial source. -/
theorem testString_picture (w : Word n) (hw : P.wordProblem w) :
    Nonempty (NumberedPicture FiveValues.dualIndex
      (orientedRelators FiveValues.dualIndex (Set.range (cappingString P hn hi))) (testString P hn hi w)) := by
  have hdual : Function.Involutive FiveValues.dualIndex := by
    intro i
    fin_cases i <;> decide
  exact numbered_picture_of_trivial _ hdual _ _ (testString_wordValue P hn hi w hw)

end Undec.FiveValues.Reflection
