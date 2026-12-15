module

public import Undec.Network.BipartiteCaps
public import Undec.Network.SelectorSubstitution
public import Undec.Medial.CableQuery
public import Undec.Medial.CableSelectorClosure
public import Undec.Core.Holant.Bridge.PaletteLabelTableHardness

/-! Exact hard-side transfer for the bipartite two-value switch. -/

@[expose] public section

namespace Undec.Network.BipartiteCaps

open Undec.Core.Holant
open Undec.Medial.RestrictedCables (selector payload junction selectorClosure)
open Undec.Medial.RestrictedCables (selectorClosure_wellFormed selectorClosure_isPlane selectorClosure_width
  selectorClosure_side selectorClosure_value)
open SmallPresentationStatements (FP Word)

noncomputable section

variable (P : Undec.Presentation 2)

private abbrev selected := P.appendLeft (selector P.K)
private abbrev closedPayload := (selected P).appendLeft (payload P.K)

private def cableLabels (j : Fin P.palette.right.length) (hj : P.palette.right.get j = junction P.K) :
    Statement.PaletteLabelTable (Undec.Medial.RestrictedCables.fixedPresentation P.toHolant).palette
      (closedPayload P).toHolant.palette := by
  let source := Undec.Medial.RestrictedCables.fixedPresentation P.toHolant
  let target := closedPayload P
  let i : Fin target.palette.left.length := ⟨(selected P).palette.left.length, by
    change (selected P).palette.left.length < ((selected P).palette.left ++ [payload P.K]).length
    simp⟩
  let i' : Fin target.toHolant.palette.left.length := i.cast (List.length_map _).symm
  let j' : Fin target.toHolant.palette.right.length := j.cast (List.length_map _).symm
  have hleft : target.palette.left.get i = payload P.K := appendedLeft_get _ _ _
  have hleft' : target.toHolant.palette.left.get i' = (payload P.K).toHolant := by
    exact (List.getElem_map Undec.Signature.toHolant).trans (congrArg Undec.Signature.toHolant hleft)
  have hright' : target.toHolant.palette.right.get j' = (junction P.K).toHolant := by
    exact (List.getElem_map Undec.Signature.toHolant).trans (congrArg Undec.Signature.toHolant hj)
  exact singletonPaletteLabels source.palette target.toHolant.palette (payload P.K).toHolant
    (junction P.K).toHolant (Undec.Medial.RestrictedCables.fixedPresentation_left P.toHolant)
    (Undec.Medial.RestrictedCables.fixedPresentation_right P.toHolant) i' j' hleft' hright'

private def selectorCloseFamily (finite : P.palette.equalities = false)
    (j : Fin P.palette.right.length) (hj : P.palette.right.get j = junction P.K) :
    Bridge.FixedPaletteSubstitution (selected P).toHolant [(payload P.K).toHolant] [] := by
  let Q := selected P
  let i : Fin Q.palette.left.length := ⟨P.palette.left.length, by
    change P.palette.left.length < (P.palette.left ++ [selector P.K]).length
    simp⟩
  let j' : Fin Q.palette.right.length := j
  have hi : Q.palette.left.get i = selector Q.K := appendedLeft_get _ _ _
  have hr : Q.palette.right.get j' = junction Q.K := hj
  let c := selectorClosure i.val j'.val
  have h := selectorClosure_wellFormed Q.palette i j' hi hr
  exact c.leftSingletonSubstitution Q (payload Q.K) finite h (selectorClosure_isPlane h)
    (selectorClosure_width _ _) (selectorClosure_side _ _) 1 one_ne_zero (by
      intro input
      change gadgetValue Q.palette c input = (1 : Q.K) * (payload Q.K).table input
      rw [one_mul]
      exact selectorClosure_value Q.palette i j' hi hr input)

/-- Starting with the cabled medial queries, append the physical payload, close it with one
junction and the selector, and replace that selector by the actual cap. -/
theorem hard_of_selector_cap (finite : P.palette.equalities = false)
    (j : Fin P.palette.right.length) (hj : P.palette.right.get j = junction P.K)
    (cap : Bridge.FixedPaletteSubstitution P.toHolant [(selector P.K).toHolant] []) :
    Statement.IsSharpPHard P.toHolant := by
  let Q := Undec.Medial.RestrictedCables.fixedPresentation P.toHolant
  have hard : Statement.IsSharpPHard (closedPayload P).toHolant :=
    Bridge.isSharpPHard_mapPaletteLabelTable Q (closedPayload P).toHolant.palette
      (cableLabels P j hj) (Undec.Medial.RestrictedCables.fixed_isSharpPHard P.toHolant)
  have mid : Statement.IsSharpPHard (selected P).toHolant :=
    (selected P).hard_of_appendLeft _ (selectorCloseFamily P finite j hj) hard
  exact P.hard_of_appendLeft _ cap mid

/-- A trivial base word gives the hard side with the physical two-value switch and its actual junction. -/
theorem hard_of_trivial_testString {n m : ℕ} (base : FP n m)
    (hn : ∀ i, Undec.TwoLetters.displayed base i ≠ 1)
    (hi : Function.Injective (Undec.TwoLetters.displayed base))
    (w : Word n) (hw : base.wordProblem w) (finite : P.palette.equalities = false)
    (j : Fin P.palette.right.length) (hj : P.palette.right.get j = junction P.K)
    (hl : ∀ i, bitTile P.K (Undec.TwoLetters.cappingString base i) ∈ P.palette.left)
    (hr : ∀ i, bitTile P.K (Undec.TwoLetters.cappingString base i).reverse ∈ P.palette.right)
    (hub : Fin P.palette.left.length)
    (hSwitch : P.palette.left.get hub = bitSwitch (Undec.TwoLetters.testString w) (selector P.K).table) :
    Statement.IsSharpPHard P.toHolant := by
  obtain ⟨c, width, h, hp, hs, value⟩ := testString_realizes base hn hi w hw P.palette finite hl hr
    (selector P.K).table hub hSwitch
  refine hard_of_selector_cap P finite j hj
    (c.leftSingletonSubstitution P (selector P.K) finite h hp width hs 1 one_ne_zero ?_)
  intro input
  rw [one_mul]
  exact value input

end

end Undec.Network.BipartiteCaps
