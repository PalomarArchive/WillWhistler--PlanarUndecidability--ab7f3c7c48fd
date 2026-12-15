module

public import Undec.Core.Holant.Diagram.OrderedGadgetMiddleFoldRightPlanarity
public import Undec.Core.Holant.Diagram.OrderedGadgetBinary

/-!
# Planarity of arbitrary middle folds

The last closure can leave no outer boundary ports. In that case its two
ports form the special binary adjacent pair. This completes the planarity
law for the unequal-outer-width middle fold, including both zero widths.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.OrderedGadget

universe u

variable {R : Type u} {d : ℕ}

/-- A middle-pair closure is planar for every choice of outer widths.
When there is no preceding port or following port, it is the binary
two-port closure. -/
theorem middleStep_isComponentwiseOuterPlane_all
    (left right remaining : ℕ)
    (gadget : OrderedGadget R d
      (left + (remaining + 1) + (remaining + 1) + right))
    (hplanar : gadget.IsComponentwiseOuterPlane) :
    (middleStep left right remaining gadget).IsComponentwiseOuterPlane := by
  by_cases hbefore : 0 < left + remaining
  · exact middleStep_isComponentwiseOuterPlane
      left right remaining hbefore gadget hplanar
  have hleft : left = 0 := by omega
  have hremaining : remaining = 0 := by omega
  subst left
  subst remaining
  by_cases hright : 0 < right
  · exact middleStep_zeroLeft_zero_isComponentwiseOuterPlane
      right hright gadget hplanar
  have hrightZero : right = 0 := by omega
  subst right
  unfold middleStep
  apply castPortCount_isComponentwiseOuterPlane
  change (gadget.closePair (0 : Fin 2) (1 : Fin 2) (by decide)).IsComponentwiseOuterPlane
  exact gadget.closePair_binary_isComponentwiseOuterPlane hplanar

/-- Nested closure of a middle interface preserves planarity for all
left and right outer widths, including a closed scalar result. -/
theorem middleFold_isComponentwiseOuterPlane_all
    (left right remaining : ℕ)
    (gadget : OrderedGadget R d
      (left + remaining + remaining + right))
    (hplanar : gadget.IsComponentwiseOuterPlane) :
    (middleFold left right remaining gadget).IsComponentwiseOuterPlane := by
  induction remaining with
  | zero =>
      exact castPortCount_isComponentwiseOuterPlane _ gadget hplanar
  | succ remaining induction =>
      exact induction
        (middleStep left right remaining gadget)
        (middleStep_isComponentwiseOuterPlane_all
          left right remaining gadget hplanar)

end Undec.Core.Holant.Diagram.OrderedGadget
