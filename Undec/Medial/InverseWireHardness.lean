module

public import Undec.Medial.SymmetricQuery
public import Undec.Network.CloseBoundary
public import Undec.Network.LiteralPairHardness

/-! The compiled cap reduction for a symmetric invertible wire. -/

@[expose] public section

namespace Undec.Medial

open scoped Matrix

/-- The hard side of Corollary 4.6 in a supplied exact coefficient
presentation. The only added site used by the source query is replaced
by the given planar gadget. -/
theorem inverseWire_hard_of_cap {q : ℕ} (P : Presentation q) (finite : P.palette.equalities = false)
    (B : Matrix (Fin q) (Fin q) P.K) (symmetric : B.transpose = B) (invertible : IsUnit B.det)
    (domain : 2 ≤ q) (j : Fin P.palette.right.length) (wire : P.palette.right.get j = matrixWire B)
    {c : Code} {factor : P.K} (nonzero : factor ≠ 0)
    (cap : c.Realizes P.palette (fun a => factor * (inverseLoopTensor B).table a)) :
    TruthTableHard P := by
  let S := inverseLoopTensor B
  let G := c.leftSingletonSubstitution P S finite cap.wellFormed cap.plane cap.width
    (fun i => cap.structural _ (List.get_mem _ i)) factor nonzero cap.value
  exact P.truthTableHard_of_literalPair finite S (matrixWire B) j wire
    (inverseWire_isSharpPHard P.toHolant B symmetric invertible domain) G

end Undec.Medial
