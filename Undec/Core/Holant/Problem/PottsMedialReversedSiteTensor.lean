module

public import Undec.Core.Holant.Problem.PottsMedialLocalTensor
public import Mathlib.Data.Fin.Rev

/-!
# Cable order at a medial edge site

The planar width-`u` rotation reverses strand order in the two
successor blocks. Around a source edge represented by `r`, the site
ports are `(r own, r next, αr own, αr next)`. The matrix row is the
first two cable labels, while its column reads the last two blocks in
the opposite block order. This file records that exact decoding.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.TwoUnitPlane

/-- Reverse the order of one cable's strand indices. -/
def pottsReverseCable {d u : ℕ}
    (cable : Fin u → Fin d) : Fin u → Fin d :=
  fun i => cable i.rev

@[simp] theorem pottsReverseCable_involutive {d u : ℕ}
    (cable : Fin u → Fin d) :
    pottsReverseCable (pottsReverseCable cable) = cable := by
  funext i
  simp [pottsReverseCable]

/-- Print four cable labels in planar site order. The successor
blocks are reversed internally; the second endpoint's own block
prints after the first endpoint's successor block. -/
def pottsSiteCableBlock {d u : ℕ}
    (a b c e : Fin u → Fin d)
    (side : Fin 4) (strand : Fin u) : Fin d :=
  if side = 0 then a strand
  else if side = 1 then b strand.rev
  else if side = 2 then e strand
  else c strand.rev

/-- Print the site assignment in four consecutive width-`u` blocks. -/
def pottsPackReversedSite {d u : ℕ}
    (a b c e : Fin u → Fin d) :
    Fin (4 * u) → Fin d :=
  fun port =>
    let sideStrand := (finProdFinEquiv :
      Fin 4 × Fin u ≃ Fin (4 * u)).symm port
    pottsSiteCableBlock a b c e sideStrand.1 sideStrand.2

/-- Read the matrix row and column from one site assignment in the
planar cyclic order. -/
def pottsDecodeReversedSite {d u : ℕ}
    (assignment : Fin (4 * u) → Fin d) :
    ((Fin u → Fin d) × (Fin u → Fin d)) ×
      ((Fin u → Fin d) × (Fin u → Fin d)) :=
  ((fun i => assignment (finProdFinEquiv ((0 : Fin 4), i)),
      fun i => assignment (finProdFinEquiv ((1 : Fin 4), i.rev))),
    (fun i => assignment (finProdFinEquiv ((3 : Fin 4), i.rev)),
      fun i => assignment (finProdFinEquiv ((2 : Fin 4), i))))

@[simp] theorem pottsDecodeReversedSite_pack {d u : ℕ}
    (a b c e : Fin u → Fin d) :
    pottsDecodeReversedSite
      (pottsPackReversedSite a b c e) =
      ((a, b), (c, e)) := by
  simp [pottsDecodeReversedSite, pottsPackReversedSite,
    pottsSiteCableBlock]

/-- The local four-bundle tensor, with its argument in the planar
site rotation order. -/
noncomputable def pottsReversedSiteTensor
    {K : Type} [Field K] (d u : ℕ)
    (assignment : Fin (4 * u) → Fin d) : K :=
  let decoded := pottsDecodeReversedSite assignment
  matrixValue (F := K) (X := Fin u → Fin d)
    (1, (d : K) ^ u) decoded.1 decoded.2

/-- Reversed successor strand order still reads the exact
`I + δe` matrix entry. -/
theorem pottsReversedSiteTensor_pack
    {K : Type} [Field K] (d u : ℕ)
    (a b c e : Fin u → Fin d) :
    pottsReversedSiteTensor (K := K) d u
      (pottsPackReversedSite a b c e) =
      matrixValue (F := K) (X := Fin u → Fin d)
        (1, (d : K) ^ u) (a, b) (c, e) := by
  simp [pottsReversedSiteTensor]

/-- At a source edge, the site tensor in the planar cable order
equals the matrix entry used by the medial index contraction. -/
theorem pottsReversedSiteTensor_sourceEdge
    {K : Type} [Field K] (d u : ℕ)
    (input : PlanarPottsInput)
    (label : Fin input.val.dartCount → (Fin u → Fin d))
    (representative : Fin input.val.dartCount) :
    pottsReversedSiteTensor (K := K) d u
      (pottsPackReversedSite
        (label representative)
        (label (input.val.rotation representative))
        (label (input.val.rotation
          (input.val.pairing representative)))
        (label (input.val.pairing representative))) =
      matrixValue (F := K) (X := Fin u → Fin d)
        (1, (d : K) ^ u)
        (pottsMedialEdgeRow input label representative)
        (pottsMedialEdgeColumn input label representative) := by
  simpa [pottsMedialEdgeRow, pottsMedialEdgeColumn] using
    pottsReversedSiteTensor_pack (K := K) d u
      (label representative)
      (label (input.val.rotation representative))
      (label (input.val.rotation
        (input.val.pairing representative)))
      (label (input.val.pairing representative))

end Undec.Core.Holant.Problem
