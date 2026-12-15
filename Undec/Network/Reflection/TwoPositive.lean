module

public import Undec.Group.HNN.TwoLetterTestCode

/-! Positive bit words in the two-generator presentation used for reflection. -/

@[expose] public section

namespace Undec.Reflection.TwoValues

open SmallPresentationStatements (FP Word)
open SmallPresentationStatements.Conversion (presentationHom presentationHom_of presentationHom_eval)
open SmallPresentationStatements.Word (eval map_eval)
open Undec.TwoLetters (fourBits positiveCode positiveCode_value unsigned eval_unsigned)

variable {m : ℕ}

/-- Positive relators on `a` and `a⁻¹u₀`. The final `0101` also handles empty signed relators. -/
def positiveRows (D : FP 2 m) : Fin (m + 1) → List (Fin 2) :=
  Fin.cases fourBits fun i => positiveCode (D.relator i) ++ fourBits

theorem positiveRows_ne_nil (D : FP 2 m) (i : Fin (m + 1)) : positiveRows D i ≠ [] := by
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [positiveRows, fourBits]

def positivePresentation (D : FP 2 m) : FP 2 (m + 1) :=
  ⟨fun i => unsigned (positiveRows D i)⟩

local notation:max "sGen" D:arg => PresentedGroup.of (rels := FP.relSet D)
local notation:max "pGen" D:arg => PresentedGroup.of (rels := FP.relSet (positivePresentation D))

private theorem twoGenerators {G : Type*} (g : Fin 2 → G) : ![g 0, g 1] = g := by
  funext i
  fin_cases i <;> rfl

private theorem fourBits_neutral {G : Type*} [Group G] (a b : G)
    (sq : (a * b) * (a * b) = 1) : (fourBits.map ![a, b]).prod = 1 := by
  simpa [fourBits, mul_assoc] using sq

private theorem positiveSquare (D : FP 2 m) :
    (pGen D 0 * pGen D 1) * (pGen D 0 * pGen D 1) = 1 := by
  have h := (positivePresentation D).eval_relator 0
  change eval (pGen D) (unsigned fourBits) = 1 at h
  simpa [eval_unsigned, fourBits, mul_assoc] using h

private def toPositive (D : FP 2 m) : D.Group →* (positivePresentation D).Group :=
  presentationHom D ![pGen D 0, pGen D 0 * pGen D 1] (by
    intro i
    have h := (positivePresentation D).eval_relator i.succ
    change eval (pGen D) (unsigned (positiveCode (D.relator i) ++ fourBits)) = 1 at h
    rw [← twoGenerators (pGen D), eval_unsigned, List.map_append, List.prod_append,
      fourBits_neutral _ _ (positiveSquare D), mul_one, positiveCode_value _ _ (positiveSquare D)] at h
    exact h)

private def toSigned (D : FP 2 m) (sq : sGen D 1 * sGen D 1 = 1) :
    (positivePresentation D).Group →* D.Group :=
  presentationHom (positivePresentation D) ![sGen D 0, (sGen D 0)⁻¹ * sGen D 1] (by
    have prod : sGen D 0 * ((sGen D 0)⁻¹ * sGen D 1) = sGen D 1 := by simp
    have square : (sGen D 0 * ((sGen D 0)⁻¹ * sGen D 1)) *
        (sGen D 0 * ((sGen D 0)⁻¹ * sGen D 1)) = 1 := by rw [prod, sq]
    refine Fin.cases ?_ (fun j => ?_)
    · exact (eval_unsigned _ _).trans (fourBits_neutral _ _ square)
    · change eval ![sGen D 0, (sGen D 0)⁻¹ * sGen D 1]
        (unsigned (positiveCode (D.relator j) ++ fourBits)) = 1
      rw [eval_unsigned, List.map_append, List.prod_append, fourBits_neutral _ _ square,
        mul_one, positiveCode_value _ _ square, prod, twoGenerators]
      exact D.eval_relator j)

/-- Passing to the positive relators changes the generators to `a` and `a⁻¹u₀`. -/
@[no_expose]
def positiveEquiv (D : FP 2 m) (sq : sGen D 1 * sGen D 1 = 1) :
    (positivePresentation D).Group ≃* D.Group where
  toFun := toSigned D sq
  invFun := toPositive D
  map_mul' := map_mul (toSigned D sq)
  left_inv := by
    have h : (toPositive D).comp (toSigned D sq) = MonoidHom.id _ := by
      apply PresentedGroup.ext
      intro i
      fin_cases i <;> simp [toPositive, toSigned, presentationHom_of]
    exact DFunLike.congr_fun h
  right_inv := by
    have h : (toSigned D sq).comp (toPositive D) = MonoidHom.id _ := by
      apply PresentedGroup.ext
      intro i
      fin_cases i <;> simp [toPositive, toSigned, presentationHom_of]
    exact DFunLike.congr_fun h

@[simp] theorem positiveEquiv_zero (D : FP 2 m) (sq : sGen D 1 * sGen D 1 = 1) :
    positiveEquiv D sq (pGen D 0) = sGen D 0 := by
  simp [positiveEquiv, toSigned, presentationHom_of]

@[simp] theorem positiveEquiv_one (D : FP 2 m) (sq : sGen D 1 * sGen D 1 = 1) :
    positiveEquiv D sq (pGen D 1) = (sGen D 0)⁻¹ * sGen D 1 := by
  simp [positiveEquiv, toSigned, presentationHom_of]

theorem positiveCode_wordProblem_iff (D : FP 2 m) (sq : sGen D 1 * sGen D 1 = 1) (w : Word 2) :
    (positivePresentation D).wordProblem (unsigned (positiveCode w)) ↔ D.wordProblem w := by
  unfold FP.wordProblem
  rw [← (positivePresentation D).eval_of, ← D.eval_of]
  let f := (positiveEquiv D sq).toMonoidHom
  have prod : sGen D 0 * ((sGen D 0)⁻¹ * sGen D 1) = sGen D 1 := by simp
  have square : (sGen D 0 * ((sGen D 0)⁻¹ * sGen D 1)) *
      (sGen D 0 * ((sGen D 0)⁻¹ * sGen D 1)) = 1 := by rw [prod, sq]
  have names : (fun i => f (pGen D i)) = ![sGen D 0, (sGen D 0)⁻¹ * sGen D 1] := by
    funext i
    fin_cases i <;> simp [f]
  have ev : f (eval (pGen D) (unsigned (positiveCode w))) = eval (sGen D) w := by
    rw [map_eval, names, eval_unsigned, positiveCode_value _ _ square, prod, twoGenerators]
  rw [← ev, ← map_one f]
  exact (positiveEquiv D sq).injective.eq_iff.symm

end Undec.Reflection.TwoValues
