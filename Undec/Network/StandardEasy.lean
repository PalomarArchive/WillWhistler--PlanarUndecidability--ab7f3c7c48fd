module

public import Undec.Network.StandardReadings
public import Undec.Network.FiniteStructuralProgram
public import Undec.Network.FiniteType
public import Undec.Network.PresentationAlgorithms

/-! The complete easy-side implications for the two standard letterings. -/

@[expose] public section

namespace Undec

open SmallPresentationStatements (FP Word)
open BooleanTensors StandardSwitch TileAlgorithm

private theorem finite_easy {q : ℕ} {Γ : Type} (P : Presentation q) (degree : Fin q → Γ)
    (switch : Signature Qbar q) (words : List (List (Fin q)))
    (left : P.denotation.left = switch :: words.map (fun w => (Lettering.standard q degree).tile w.get))
    (finite : P.palette.equalities = false) (inert : P.denotation.Inert firstLabel) :
    P.denotation.Vanishes 0 ∧ P.denotation.PolynomialTime ∧ P.denotation.FiniteType := by
  let L := Lettering.standard q degree
  let data := unitBackground (P := P) (L := L) switch words left (FiniteStructural.weights P)
    (FiniteStructural.zero_mem P) (FiniteStructural.one_mem P) (FiniteStructural.program P)
    (FiniteStructural.correct P degree finite)
  exact ⟨inert.vanishes 0 rfl, P.polynomialTime_iff.mpr (data.hasPolynomialTimeAlgorithm inert),
    P.denotation.finiteType_of_inert L inert (tiledOutside_firstLabel switch words left)
      (L.tame_of_finite P.denotation finite)⟩

namespace TwoValues

open Medial.RestrictedCables (junction)
open Network.BipartiteCaps (bitTile)

variable {n m : ℕ} (P : FP n m)

/-- The rational working field for the two-value palette. -/
noncomputable def workingPresentation (w : Word n) : Presentation 2 :=
  Presentation.rational (palette P ℚ w)

@[simp] theorem workingPresentation_denotation (w : Word n) :
    (workingPresentation P w).denotation = palette P Qbar w := by
  let f : ℚ →+* Qbar := algebraMap ℚ Qbar
  have tiles (word : List (Fin 2)) : (bitTile ℚ word).map f = bitTile Qbar word := by
    rw [← tensor_wordGate, map_tensor, tensor_wordGate]
  have hs : (signature ℚ w).map f = signature Qbar w := by
    rw [← tensor_switchGate, map_tensor, tensor_switchGate]
  have hj : (junction ℚ).map f = junction Qbar := by
    rw [← tensor_junctionGate, map_tensor, tensor_junctionGate]
  change (palette P ℚ w).map f = _
  simp only [palette, Palette.map, List.map_cons, hs, hj, List.map_map, Function.comp_def, tiles]

theorem easy (hn : ∀ i, TwoLetters.displayed P i ≠ 1) (hi : Function.Injective (TwoLetters.displayed P))
    (w : Word n) (nontrivial : ¬P.wordProblem w) : let S := bipartiteSetting.family (background P) (switch w)
    S.Vanishes 0 ∧ S.PolynomialTime ∧ S.FiniteType := by
  rw [family_eq]
  let presentation := workingPresentation P w
  have denotation : presentation.denotation = palette P Qbar w := workingPresentation_denotation P w
  rw [← denotation]
  have left : presentation.denotation.left = signature Qbar w ::
      (backgroundWords P).map (fun word => (lettering P hn hi).tile word.get) := by
    rw [denotation]
    change signature Qbar w :: (backgroundWords P).map (bitTile Qbar) = _
    congr 1
    exact List.map_congr_left fun word _ => (tensor_wordGate Qbar word).symm.trans
      (Lettering.standard_wordTile (degree P hn hi) word)
  exact finite_easy presentation (degree P hn hi) (signature Qbar w) (backgroundWords P) left rfl
    (denotation.symm ▸ inert P hn hi w nontrivial)

end TwoValues

namespace ThreeValues

variable {n m : ℕ} (P : FP n m)

/-- The rational working field for the three-value palette. -/
noncomputable def workingPresentation (w : Word n) : Presentation 3 :=
  Presentation.rational (palette P ℚ w)

@[simp] theorem workingPresentation_denotation (w : Word n) :
    (workingPresentation P w).denotation = palette P Qbar w := by
  change (palette P ℚ w).map (algebraMap ℚ Qbar) = _
  simp [palette, signature, binaryEqualityPalette, Palette.map, List.map_map, Function.comp_def]

theorem easy (hn : ∀ i, TwoLetters.displayed P i ≠ 1) (hi : Function.Injective (TwoLetters.displayed P))
    (w : Word n) (nontrivial : ¬P.wordProblem w) : let S := holantSetting.family (background P) (switch w)
    S.Vanishes 0 ∧ S.PolynomialTime ∧ S.FiniteType := by
  rw [family_eq]
  let presentation := workingPresentation P w
  have denotation : presentation.denotation = palette P Qbar w := workingPresentation_denotation P w
  rw [← denotation]
  have left : presentation.denotation.left = signature Qbar w ::
      (backgroundWords P).map (fun word => (lettering P hn hi).tile word.get) := by
    rw [denotation]
    change signature Qbar w :: (backgroundWords P).map (fun word => tensor Qbar (wordGate word)) = _
    congr 1
    exact List.map_congr_left fun word _ => Lettering.standard_wordTile _ word
  exact finite_easy presentation (ThreeInvolutions.letters (ThreeInvolutions.PresentationData P hn hi))
    (signature Qbar w) (backgroundWords P) left rfl (denotation.symm ▸ inert P hn hi w nontrivial)

end ThreeValues

end Undec
