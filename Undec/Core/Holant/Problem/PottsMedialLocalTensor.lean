module

public import Undec.Core.Holant.Core.TwoUnitCupCapMatrix
public import Undec.Core.Holant.Problem.PottsMedialIndexNetwork
public import Mathlib.Tactic

/-!
# The local matrix orientation at a medial site

The physical `I + δe` site has two ordered bundle positions at each
endpoint. The row reads a source dart and its vertex successor; the
column reads the successor of the paired dart followed by that paired
dart. In this orientation, the identity term crosses the source edge
and the cup-cap term returns at each endpoint. This is the local
four-bundle equality dictionary, independent of any palette witness.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.TwoUnitPlane

/-- Explicit local identity/cup-cap decomposition in the orientation
used by the source rotation and edge pairing. -/
theorem pottsMedialLocalPencil_apply
    {K X : Type} [Field K] [DecidableEq X]
    (δ : K) (a b c d : X) :
    matrixValue (F := K) (X := X) (1, δ) (a, b) (c, d) =
      (if a = c ∧ b = d then 1 else 0) +
        δ * (if a = b then 1 else 0) *
          (if c = d then 1 else 0) := by
  simp [matrixValue, cupCapMatrix, equalityCupVector,
    Matrix.one_apply, Prod.mk.injEq, smul_eq_mul]

/-- The two bundle indices at the first endpoint of an undirected
source edge, read in the source vertex rotation. -/
def pottsMedialEdgeRow
    {d u : ℕ} (input : PlanarPottsInput)
    (label : Fin input.val.dartCount → (Fin u → Fin d))
    (representative : Fin input.val.dartCount) :
    (Fin u → Fin d) × (Fin u → Fin d) :=
  (label representative,
    label (input.val.rotation representative))

/-- The second endpoint uses the reversed local bundle order. This
reversal makes the identity smoothing follow the selected primal edge. -/
def pottsMedialEdgeColumn
    {d u : ℕ} (input : PlanarPottsInput)
    (label : Fin input.val.dartCount → (Fin u → Fin d))
    (representative : Fin input.val.dartCount) :
    (Fin u → Fin d) × (Fin u → Fin d) :=
  (label (input.val.rotation (input.val.pairing representative)),
    label (input.val.pairing representative))

/-- One edge-site tensor is exactly the sum of a selected-edge
crossing and an unselected-edge return. -/
theorem pottsMedialEdgePencil_apply
    {K : Type} [Field K] (d u : ℕ)
    (input : PlanarPottsInput)
    (label : Fin input.val.dartCount → (Fin u → Fin d))
    (representative : Fin input.val.dartCount) :
    matrixValue (F := K) (X := Fin u → Fin d)
        (1, (d : K) ^ u)
        (pottsMedialEdgeRow input label representative)
        (pottsMedialEdgeColumn input label representative) =
      (if label representative =
              label (input.val.rotation
                (input.val.pairing representative)) ∧
            label (input.val.rotation representative) =
              label (input.val.pairing representative)
        then 1 else 0) +
      (d : K) ^ u *
        (if label representative =
              label (input.val.rotation representative)
          then 1 else 0) *
        (if label (input.val.rotation
              (input.val.pairing representative)) =
              label (input.val.pairing representative)
          then 1 else 0) := by
  exact pottsMedialLocalPencil_apply
    ((d : K) ^ u)
    (label representative)
    (label (input.val.rotation representative))
    (label (input.val.rotation (input.val.pairing representative)))
    (label (input.val.pairing representative))

end Undec.Core.Holant.Problem
