module

public import Mathlib.Tactic

/-!
# Square-coordinate band index for the radial diamond grid

Write `u=(X+Y)/2+k`, so every grid vertex has `0≤u≤2k`.
At an ordinary split vertex, the northeast half has label
`⌊u/2⌋` and the southwest half has label `⌊(u−1)/2⌋`.
At a boundary vertex there is just the northeast half. The top
label `k` is clipped to `k−1` at the rightmost boundary.

The lemma is the arithmetic core of invariance under one blue grid
edge directed toward increasing `u`. The concrete grid must supply
the displayed boundary parity condition from its chessboard parity.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

/-- The numerical band label of a square-grid vertex half. -/
def radialSquareBand (k u : ℕ) (southwest : Bool) : ℕ :=
  min (k - 1) ((u - if southwest then 1 else 0) / 2)

/-- A square-grid vertex is on one of the four sides. -/
def radialSquareBoundary (k u v : ℕ) : Prop :=
  u = 0 ∨ u = 2 * k ∨ v = 0 ∨ v = 2 * k

instance (k u v : ℕ) : Decidable (radialSquareBoundary k u v) :=
  inferInstanceAs (Decidable (u = 0 ∨ u = 2 * k ∨ v = 0 ∨ v = 2 * k))

/-- A positive-width grid has exactly `k` possible band indices. -/
theorem radialSquareBand_lt (k u : ℕ) (southwest : Bool)
    (hk : 0 < k) : radialSquareBand k u southwest < k := by
  simp only [radialSquareBand]
  omega

/-- An interior blue edge goes from a northeast half at `u` to a
southwest half at `u+1`, so its band index is unchanged. -/
theorem radialSquareBand_interior_step (k u : ℕ) :
    radialSquareBand k u false =
      radialSquareBand k (u + 1) true := by
  simp [radialSquareBand]

/-- When the target lies on the boundary, its unsplit half also has
the same band index. For a side boundary, parity forces `u` even;
the right tip is handled by clipping the top label. -/
theorem radialSquareBand_boundary_step
    (k u : ℕ) (hk : 0 < k) (hu : u + 1 ≤ 2 * k)
    (hboundary : u % 2 = 0 ∨ u + 1 = 2 * k) :
    radialSquareBand k u false =
      radialSquareBand k (u + 1) false := by
  simp only [radialSquareBand, Bool.false_eq_true, ↓reduceIte,
    Nat.sub_zero]
  rcases hboundary with heven | htip
  · omega
  · omega

/-- The one-edge band invariant in the form used by a future
numbered-grid successor table. -/
theorem radialSquareBand_blue_step
    (k u : ℕ) (targetSouthwest : Bool)
    (hk : 0 < k) (hu : u + 1 ≤ 2 * k)
    (hboundary : targetSouthwest = false →
      u % 2 = 0 ∨ u + 1 = 2 * k) :
    radialSquareBand k u false =
      radialSquareBand k (u + 1) targetSouthwest := by
  cases targetSouthwest
  · exact radialSquareBand_boundary_step k u hk hu (hboundary rfl)
  · exact radialSquareBand_interior_step k u

/-- A blue target on a side has the required parity; the rightmost
tip is the one exception, handled by the clipping in `radialSquareBand`.
The target differs from the source by one in each square coordinate. -/
theorem radialSquare_target_boundary_parity
    (k u v w : ℕ)
    (hv : v ≤ 2 * k) (hodd : (u + v) % 2 = 1)
    (hdiagonal : v + 1 = w ∨ w + 1 = v)
    (hboundary : radialSquareBoundary k (u + 1) w) :
    u % 2 = 0 ∨ u + 1 = 2 * k := by
  rcases hboundary with hleft | hright | hbottom | htop
  · omega
  · exact Or.inr hright
  · left
    rcases hdiagonal with hstep | hstep <;> omega
  · left
    rcases hdiagonal with hstep | hstep <;> omega

/-- The coordinate-level blue-edge invariant, with the target half
chosen by the actual square boundary predicate. -/
theorem radialSquareBand_grid_blue_step
    (k u v w : ℕ) (hk : 0 < k)
    (hu : u + 1 ≤ 2 * k) (hv : v ≤ 2 * k)
    (hodd : (u + v) % 2 = 1)
    (hdiagonal : v + 1 = w ∨ w + 1 = v) :
    radialSquareBand k u false =
      radialSquareBand k (u + 1)
        (if radialSquareBoundary k (u + 1) w then false else true) := by
  classical
  by_cases hboundary : radialSquareBoundary k (u + 1) w
  · simp only [ite_eq_left hboundary]
    exact radialSquareBand_boundary_step k u hk hu
      (radialSquare_target_boundary_parity k u v w
        hv hodd hdiagonal hboundary)
  · simp only [ite_eq_right hboundary]
    exact radialSquareBand_interior_step k u

/-- At the `j`th special split, the two old halves lie in the
adjacent bands `j` and `j+1`. The geometric diagonal has even
square coordinate `u=2(j+1)`. -/
theorem radialSquareBand_special
    (k j : ℕ) (hj : j + 1 < k) :
    radialSquareBand k (2 * (j + 1)) true = j ∧
      radialSquareBand k (2 * (j + 1)) false = j + 1 := by
  constructor <;> simp only [radialSquareBand,
    Bool.false_eq_true, ↓reduceIte, Nat.sub_zero] <;> omega

/-- A half with label `j` lies on one of the three vertical rails
`u=2j,2j+1,2j+2`. The only side condition excludes the nonexistent
southwest half at the leftmost boundary `u=0`. -/
theorem radialSquareBand_three_rails
    (k u j : ℕ) (southwest : Bool)
    (hj : j < k) (hu : u ≤ 2 * k)
    (hleft : u = 0 → southwest = false)
    (hband : radialSquareBand k u southwest = j) :
    u = 2 * j ∨ u = 2 * j + 1 ∨ u = 2 * j + 2 := by
  cases southwest
  · simp only [radialSquareBand, Bool.false_eq_true,
      ↓reduceIte, Nat.sub_zero] at hband
    omega
  · have hpositive : 0 < u := by
      by_contra h
      have hz : u = 0 := by omega
      have := hleft hz
      contradiction
    simp only [radialSquareBand, ↓reduceIte] at hband
    omega

/-- On the left rail, the labelled half is the northeast one. The
`j=0` side case uses the fact that the left boundary is unsplit. -/
theorem radialSquareBand_left_part
    (k j : ℕ) (southwest : Bool) (hj : j < k)
    (hboundary : j = 0 → southwest = false)
    (hband : radialSquareBand k (2 * j) southwest = j) :
    southwest = false := by
  cases southwest with
  | false => rfl
  | true =>
      have hjpositive : 0 < j := by
        by_contra hzero
        have : j = 0 := by omega
        have := hboundary this
        contradiction
      simp [radialSquareBand] at hband
      omega

/-- On an interior right rail, the labelled half is the southwest
one. The final right rail is a boundary and is handled separately. -/
theorem radialSquareBand_right_part
    (k j : ℕ) (southwest : Bool) (hj : j + 1 < k)
    (hband : radialSquareBand k (2 * j + 2) southwest = j) :
    southwest = true := by
  cases southwest with
  | true => rfl
  | false =>
      simp [radialSquareBand] at hband
      omega

end Undec.Core.Holant.Problem
