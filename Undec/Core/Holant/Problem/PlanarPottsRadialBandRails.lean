module

public import Undec.Core.Holant.Problem.PlanarPottsRadialSquareGrid

/-!
# The four rails of an unswitched radial band

In band `j`, the left rail has square coordinate `u=2j`, the middle
has `u=2j+1`, and the right rail has `u=2j+2`. The middle's top and
bottom points are unsplit boundary vertices. At interior middle
points the southwest and northeast halves form the two sides of the
eventual 4k-cycle. The right rail becomes a boundary rail in the
last band.

These constructors are the local coordinates of the explicit cycle
order in the finite prototype. They do not yet prove adjacency,
exhaustiveness, or plane-map realization.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

/-- The top boundary vertex of band `j`. -/
def radialBandTop (k j : ℕ) (hj : j < k) : RadialSquareHalf k where
  vertex := ⟨2 * j + 1, 0, by omega, by omega, by omega⟩
  southwest := false
  boundary_part := by intros; rfl

/-- The bottom boundary vertex of band `j`. -/
def radialBandBottom (k j : ℕ) (hj : j < k) : RadialSquareHalf k where
  vertex := ⟨2 * j + 1, 2 * k, by omega, by omega, by omega⟩
  southwest := false
  boundary_part := by intros; rfl

/-- The `t`th vertex of the left rail, for `0≤t<k`. -/
def radialBandLeft (k j t : ℕ) (hj : j < k) (ht : t < k) :
    RadialSquareHalf k where
  vertex := ⟨2 * j, 2 * t + 1, by omega, by omega, by omega⟩
  southwest := false
  boundary_part := by intros; rfl

/-- The `t`th vertex of the right rail, for `0≤t<k`. The last band
uses the sole boundary half; every earlier band uses the southwest
split half. -/
def radialBandRight (k j t : ℕ) (hj : j < k) (ht : t < k) :
    RadialSquareHalf k where
  vertex := ⟨2 * j + 2, 2 * t + 1, by omega, by omega, by omega⟩
  southwest := if j + 1 = k then false else true
  boundary_part := by
    intro hboundary
    by_cases hlast : j + 1 = k
    · simp [hlast]
    · have hstrict : j + 1 < k := by omega
      change radialSquareBoundary k (2 * j + 2)
        (2 * t + 1) at hboundary
      unfold radialSquareBoundary at hboundary
      omega

/-- The southwest half at the `t`th interior middle vertex,
`0<t<k`. -/
def radialBandMiddleSouthwest (k j t : ℕ)
    (hj : j < k) (ht0 : 0 < t) (ht : t < k) :
    RadialSquareHalf k where
  vertex := ⟨2 * j + 1, 2 * t, by omega, by omega, by omega⟩
  southwest := true
  boundary_part := by
    intro hboundary
    change radialSquareBoundary k (2 * j + 1) (2 * t)
      at hboundary
    unfold radialSquareBoundary at hboundary
    omega

/-- The northeast half at the `t`th interior middle vertex,
`0<t<k`. -/
def radialBandMiddleNortheast (k j t : ℕ)
    (hj : j < k) (_ht0 : 0 < t) (ht : t < k) :
    RadialSquareHalf k where
  vertex := ⟨2 * j + 1, 2 * t, by omega, by omega, by omega⟩
  southwest := false
  boundary_part := by intros; rfl

/-- All displayed rails lie in their named band. -/
theorem radialBandTop_label (k j : ℕ) (hj : j < k) :
    radialSquareHalfBand (radialBandTop k j hj) = j := by
  simp [radialSquareHalfBand, radialBandTop, radialSquareBand]
  omega

theorem radialBandBottom_label (k j : ℕ) (hj : j < k) :
    radialSquareHalfBand (radialBandBottom k j hj) = j := by
  simp [radialSquareHalfBand, radialBandBottom, radialSquareBand]
  omega

theorem radialBandLeft_label (k j t : ℕ) (hj : j < k) (ht : t < k) :
    radialSquareHalfBand (radialBandLeft k j t hj ht) = j := by
  simp [radialSquareHalfBand, radialBandLeft, radialSquareBand]
  omega

theorem radialBandRight_label (k j t : ℕ) (hj : j < k) (ht : t < k) :
    radialSquareHalfBand (radialBandRight k j t hj ht) = j := by
  by_cases hlast : j + 1 = k
  · simp [radialSquareHalfBand, radialBandRight,
      radialSquareBand, hlast]
    omega
  · simp [radialSquareHalfBand, radialBandRight,
      radialSquareBand, hlast]
    omega

theorem radialBandMiddleSouthwest_label (k j t : ℕ)
    (hj : j < k) (ht0 : 0 < t) (ht : t < k) :
    radialSquareHalfBand
      (radialBandMiddleSouthwest k j t hj ht0 ht) = j := by
  simp [radialSquareHalfBand, radialBandMiddleSouthwest,
    radialSquareBand]
  omega

theorem radialBandMiddleNortheast_label (k j t : ℕ)
    (hj : j < k) (ht0 : 0 < t) (ht : t < k) :
    radialSquareHalfBand
      (radialBandMiddleNortheast k j t hj ht0 ht) = j := by
  simp [radialSquareHalfBand, radialBandMiddleNortheast,
    radialSquareBand]
  omega

/-- The two halves at special diagonal vertex `j` are the topmost
right-rail point of band `j` and the topmost left-rail point of band
`j+1`. -/
def radialBandSpecialRight (k j : ℕ) (hj : j + 1 < k) :
    RadialSquareHalf k :=
  radialBandRight k j (k - 1) (by omega) (by omega)

def radialBandSpecialLeft (k j : ℕ) (hj : j + 1 < k) :
    RadialSquareHalf k :=
  radialBandLeft k (j + 1) (k - 1) hj (by omega)

theorem radialBandSpecial_sameVertex (k j : ℕ) (hj : j + 1 < k) :
    (radialBandSpecialRight k j hj).vertex =
      (radialBandSpecialLeft k j hj).vertex := by
  apply RadialSquareVertex.ext <;>
    simp [radialBandSpecialRight, radialBandSpecialLeft,
      radialBandRight, radialBandLeft]; omega

theorem radialBandSpecial_parts (k j : ℕ) (hj : j + 1 < k) :
    (radialBandSpecialRight k j hj).southwest = true ∧
      (radialBandSpecialLeft k j hj).southwest = false := by
  constructor
  · simp [radialBandSpecialRight, radialBandRight,
      show j + 1 ≠ k by omega]
  · rfl

theorem radialBandSpecial_labels (k j : ℕ) (hj : j + 1 < k) :
    radialSquareHalfBand (radialBandSpecialRight k j hj) = j ∧
      radialSquareHalfBand (radialBandSpecialLeft k j hj) = j + 1 := by
  constructor
  · exact radialBandRight_label k j (k - 1) (by omega) (by omega)
  · exact radialBandLeft_label k (j + 1) (k - 1) hj (by omega)

end Undec.Core.Holant.Problem
