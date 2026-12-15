module

public import Undec.Network.Reflection.TwoReadings
public import Undec.Network.FiniteStructuralProgram
public import Undec.Network.FiniteType
public import Undec.Network.PresentationAlgorithms

/-! Vanishing, polynomial time, and finite type for a nontrivial binary input word. -/

@[expose] public section

namespace Undec.Reflection.TwoValues

open SmallPresentationStatements (FP Word)
open TileAlgorithm

variable {n m : ℕ} (P : FP n m)
  (hn : ∀ i, TwoLetters.displayed P i ≠ 1) (hi : Function.Injective (TwoLetters.displayed P))

include hn hi in
theorem family_easy (w : Word n) (hw : ¬ P.wordProblem w) :
    (family P w).Vanishes 0 ∧ (family P w).Vanishes 1 ∧
    (family P w).PolynomialTime ∧ (family P w).FiniteType := by
  rw [family_eq]
  let Q := workingPresentation P w
  let L := lettering P hn hi
  let switches := [signature Qbar w, (signature Qbar w).reflect]
  let words := backgroundWords P
  have denotation : Q.denotation = palette P Qbar w := workingPresentation_denotation P w
  have left : Q.denotation.left = switches ++ words.map (fun w => L.tile w.get) := by
    rw [denotation]
    change switches ++ words.map (Network.BipartiteCaps.bitTile Qbar) = _
    refine congrArg (switches ++ ·) (List.map_congr_left fun word _ => ?_)
    exact (Undec.TwoValues.tensor_wordGate Qbar word).symm.trans (Lettering.standard_wordTile _ word)
  let data := TileAlgorithm.unitBackground_prefix switches words left (FiniteStructural.weights Q)
    (FiniteStructural.zero_mem Q) (FiniteStructural.one_mem Q) (FiniteStructural.program Q)
    (FiniteStructural.correct Q (degree P hn hi) rfl)
  have inert := inert P hn hi w hw
  refine ⟨inert.vanishes 0 (by decide), inert.vanishes 1 (by decide), ?_, ?_⟩
  · rw [← denotation]
    exact Q.polynomialTime_iff.mpr (data.hasPolynomialTimeAlgorithm (denotation.symm ▸ inert))
  · have tiled : L.TiledOutside (palette P Qbar w) (prefixLabels 2) :=
      denotation ▸ TileAlgorithm.tiledOutside_prefix switches words left
    exact (palette P Qbar w).finiteType_of_inert L inert tiled (L.tame_of_finite _ rfl)

end Undec.Reflection.TwoValues
