module

public import Undec.Core.Holant.Diagram.OrderedGadgetPairGlue
public import Undec.Core.Holant.Source.PairGlueAdjacentGenus

/-!
# Planarity of adjacent ordered-port gluing

The canonical boundary rotation is the cyclic predecessor of the ordered
external ports. Gluing two consecutive ports preserves componentwise
planarity when their immediate predecessor is a third distinct port.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.OrderedGadget

universe u

variable {R : Type u} {domainCardinality : ℕ}

/-- Numeric boundary positions respect cyclic predecessor under the
typed-to-code boundary equivalence. -/
theorem codePort_finRotate_symm {n : ℕ}
    (gadget : OrderedGadget R domainCardinality n)
    (port : Fin n) :
    gadget.codePort ((finRotate n).symm port) =
      (finRotate gadget.shape.boundaryCount).symm
        (gadget.codePort port) := by
  rcases gadget with ⟨shape, hcount, hwell, signature⟩
  cases hcount
  rfl

/-- Closing consecutive ordered ports of a componentwise outer-plane
gadget preserves componentwise planarity. -/
theorem closePair_adjacent_isComponentwiseOuterPlane {n : ℕ}
    (gadget : OrderedGadget R domainCardinality n)
    (first second third : Fin n)
    (hdistinct : first ≠ second)
    (hthirdFirst : third ≠ first)
    (hthirdSecond : third ≠ second)
    (hfirst : (finRotate n).symm first = third)
    (hsecond : (finRotate n).symm second = first)
    (hplanar : gadget.IsComponentwiseOuterPlane) :
    (gadget.closePair first second hdistinct).IsComponentwiseOuterPlane := by
  have hcodeFirst :
      (finRotate gadget.shape.boundaryCount).symm
          (gadget.codePort first) = gadget.codePort third := by
    rw [← gadget.codePort_finRotate_symm, hfirst]
  have hcodeSecond :
      (finRotate gadget.shape.boundaryCount).symm
          (gadget.codePort second) = gadget.codePort first := by
    rw [← gadget.codePort_finRotate_symm, hsecond]
  exact Source.ShapeCode.gluePair_isPlanar_of_adjacentBoundary
    gadget.shape gadget.wellFormed
    (gadget.codePort first) (gadget.codePort second)
    (gadget.codePort third)
    (gadget.codePort_ne hdistinct)
    (gadget.codePort_ne hthirdFirst)
    (gadget.codePort_ne hthirdSecond)
    hcodeFirst hcodeSecond hplanar

end Undec.Core.Holant.Diagram.OrderedGadget
