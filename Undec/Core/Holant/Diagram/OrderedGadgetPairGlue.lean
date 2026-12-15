module

public import Undec.Core.Holant.Diagram.OrderedGadget
public import Undec.Core.Holant.Diagram.CodeGlueDenotation

/-!
# Gluing two ordered external ports

The operation closes two distinct external ports of a typed open gadget. Its
boundary consists of the surviving ports in their original order. The value
law identifies the new tensor with contraction of the old tensor at the two
selected ports.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.OrderedGadget

open Undec.Core.Holant.Encoding.FinRemoval
open Undec.Core.Holant.Diagram.HalfEdge

universe u

variable {R : Type u} {domainCardinality : ℕ}

/-- The numeric boundary position corresponding to a typed external port. -/
def codePort {n : ℕ}
    (gadget : OrderedGadget R domainCardinality n)
    (port : Fin n) : Fin gadget.shape.boundaryCount :=
  gadget.boundaryEquiv.symm port

/-- Distinct typed external ports correspond to distinct code positions. -/
theorem codePort_ne {n : ℕ}
    (gadget : OrderedGadget R domainCardinality n)
    {first second : Fin n}
    (hdistinct : first ≠ second) :
    gadget.codePort first ≠ gadget.codePort second := by
  exact gadget.boundaryEquiv.symm.injective.ne hdistinct

/-- Close two distinct external ports and retain the remaining ports in
their original order. -/
def closePair {n : ℕ}
    (gadget : OrderedGadget R domainCardinality n)
    (first second : Fin n)
    (hdistinct : first ≠ second) :
    OrderedGadget R domainCardinality (n - 2) where
  shape := gadget.shape.gluePair gadget.wellFormed
    (gadget.codePort first) (gadget.codePort second)
    (gadget.codePort_ne hdistinct)
  boundaryCount_eq := by
    simp only [gadget.boundaryCount_eq]
  wellFormed := gadget.shape.gluePair_wellFormed gadget.wellFormed
    (gadget.codePort first) (gadget.codePort second)
    (gadget.codePort_ne hdistinct)
  signature := ShapeCode.gluePairSignature
    gadget.shape gadget.wellFormed gadget.signature
    (gadget.codePort first) (gadget.codePort second)
    (gadget.codePort_ne hdistinct)

/-- Typed pair gluing evaluates to contraction over the common value at
the selected ports. -/
theorem evaluate_closePair [CommSemiring R] {n : ℕ}
    (gadget : OrderedGadget R domainCardinality n)
    (first second : Fin n)
    (hdistinct : first ≠ second)
    (assignment : Fin (n - 2) → Domain domainCardinality) :
    (gadget.closePair first second hdistinct).evaluate assignment =
      contractBoundaryPair gadget.evaluate first second
        (assignment ∘
          removeTwoEquivOfDistinct first second hdistinct) := by
  rcases gadget with ⟨shape, hcount, hwell, signature⟩
  cases hcount
  exact ShapeCode.evaluate_denote_gluePair
    shape hwell signature first second hdistinct assignment

/-- A pair glue removes two flags and creates at most one circle, so its
structural table has at least three fewer entries. Signature payloads and
binary index widths are excluded from this count. -/
theorem itemCount_closePair_add_three_le {n : ℕ}
    (gadget : OrderedGadget R domainCardinality n)
    (first second : Fin n)
    (hdistinct : first ≠ second) :
    (gadget.closePair first second hdistinct).itemCount + 3 ≤
      gadget.itemCount := by
  have hdistinctVal : first.val ≠ second.val := by
    intro heq
    exact hdistinct (Fin.ext heq)
  have hn : 2 ≤ n := by
    have hfirst := first.isLt
    have hsecond := second.isLt
    omega
  have hports := gadget.portCount_add_boundaryCount_eq_flagCount
  have hflags : 2 ≤ gadget.shape.flagCount := by omega
  have hgluedFlags :
      (gadget.closePair first second hdistinct).shape.flagCount =
        gadget.shape.flagCount - 2 := by
    exact ShapeCode.gluePair_flagCount gadget.shape gadget.wellFormed
      (gadget.codePort first) (gadget.codePort second)
      (gadget.codePort_ne hdistinct)
  have hgluedVertices :
      (gadget.closePair first second hdistinct).shape.vertexCount =
        gadget.shape.vertexCount := by
    exact ShapeCode.gluePair_vertexCount gadget.shape gadget.wellFormed
      (gadget.codePort first) (gadget.codePort second)
      (gadget.codePort_ne hdistinct)
  have hgluedCircles :
      (gadget.closePair first second hdistinct).shape.circles ≤
        gadget.shape.circles + 1 := by
    change
      (gadget.shape.gluePair gadget.wellFormed
        (gadget.codePort first) (gadget.codePort second)
        (gadget.codePort_ne hdistinct)).circles ≤
        gadget.shape.circles + 1
    rw [ShapeCode.gluePair_circles]
    split_ifs <;> omega
  rw [(gadget.closePair first second hdistinct).itemCount_eq,
    gadget.itemCount_eq]
  omega

end Undec.Core.Holant.Diagram.OrderedGadget
