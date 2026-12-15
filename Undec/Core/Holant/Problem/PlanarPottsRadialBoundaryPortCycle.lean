module

public import Undec.Core.Holant.Problem.PlanarPottsRadialBoundaryPorts
public import Undec.Core.Holant.Source.OrbitCountRotation

/-!
# Cyclic reference order for radial tile ports

The four port blocks are read as side one increasing, side zero
decreasing, side three increasing, and side two decreasing. Flattening
these blocks identifies their successor permutation with rotation of
`Fin (4*k)`.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem
open Undec.Core.Holant.Source.Permutation

/-- Reorder the four side blocks and reverse the index on sides zero
and two. -/
def radialBoundaryBlockPortEquiv (k : ℕ) :
    (Fin 4 × Fin k) ≃ RadialBoundaryPort k where
  toFun p :=
    if p.1.val = 0 then (1, p.2)
    else if p.1.val = 1 then (0, p.2.rev)
    else if p.1.val = 2 then (3, p.2)
    else (2, p.2.rev)
  invFun p :=
    if p.1.val = 0 then (1, p.2.rev)
    else if p.1.val = 1 then (0, p.2)
    else if p.1.val = 2 then (3, p.2.rev)
    else (2, p.2)
  left_inv := by
    rintro ⟨side, index⟩
    fin_cases side <;>
      simp [Fin.rev_rev]
  right_inv := by
    rintro ⟨side, index⟩
    fin_cases side <;>
      simp [Fin.rev_rev]
/-- Linear index of a boundary port in the stated cyclic order. -/
def radialBoundaryOrderEquiv (k : ℕ) :
    Fin (4 * k) ≃ RadialBoundaryPort k :=
  (finProdFinEquiv (m := 4) (n := k)).symm.trans
    (radialBoundaryBlockPortEquiv k)

/-- Successor in the cyclic reference order of boundary ports. -/
def radialBoundaryNext (k : ℕ) :
    Equiv.Perm (RadialBoundaryPort k) :=
  ((radialBoundaryOrderEquiv k).symm.trans
    (finRotate (4 * k))).trans (radialBoundaryOrderEquiv k)

/-- The reference successor has one orbit when the tile width is positive. -/
theorem radialBoundaryNext_orbitCount (k : ℕ) (hk : 0 < k) :
    orbitCount (radialBoundaryNext k) = 1 := by
  let e := radialBoundaryOrderEquiv k
  have hinter (point : Fin (4 * k)) :
      e (finRotate (4 * k) point) =
      radialBoundaryNext k (e point) := by
    simp [radialBoundaryNext, e]
  have h := orbitCount_conj_equiv e hinter
  rw [orbitCount_finRotate] at h
  have hne : 4 * k ≠ 0 := by omega
  simpa [hne] using h.symm

end Undec.Core.Holant.Problem
