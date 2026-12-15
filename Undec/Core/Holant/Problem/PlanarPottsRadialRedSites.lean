module

public import Undec.Core.Holant.Problem.PlanarPottsRadialBlueMapCode

/-!
# Coordinate index of interior radial red split sites

Every interior checkerboard grid vertex has exactly one even and
one odd square coordinate. Even `u` sites are indexed by
`Fin (k−1) × Fin k`; odd `u` sites by `Fin k × Fin (k−1)`.
The corresponding red edge joins the northeast and southwest halves
of that one vertex. This file gives the finite typed index and its
coordinate bounds, independent of a full-tile plane-map writer.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

/-- Interior grid sites carrying a red split edge. -/
abbrev RadialRedSite (k : ℕ) :=
  (Fin (k - 1) × Fin k) ⊕ (Fin k × Fin (k - 1))

/-- The original checkerboard vertex of a red split site. -/
def radialRedSiteVertex {k : ℕ} :
    RadialRedSite k → RadialSquareVertex k
  | Sum.inl (a, b) =>
      ⟨2 * a.val + 2, 2 * b.val + 1,
        by have := a.isLt; omega,
        by have := b.isLt; omega,
        by omega⟩
  | Sum.inr (a, b) =>
      ⟨2 * a.val + 1, 2 * b.val + 2,
        by have := a.isLt; omega,
        by have := b.isLt; omega,
        by omega⟩

/-- Each indexed red site lies strictly inside the square. -/
theorem radialRedSiteVertex_interior {k : ℕ}
    (site : RadialRedSite k) :
    0 < (radialRedSiteVertex site).u ∧
      (radialRedSiteVertex site).u < 2 * k ∧
    0 < (radialRedSiteVertex site).v ∧
      (radialRedSiteVertex site).v < 2 * k := by
  rcases site with ⟨a, b⟩ | ⟨a, b⟩
  · change 0 < 2 * a.val + 2 ∧
      2 * a.val + 2 < 2 * k ∧
      0 < 2 * b.val + 1 ∧
      2 * b.val + 1 < 2 * k
    have := a.isLt
    have := b.isLt
    omega
  · change 0 < 2 * a.val + 1 ∧
      2 * a.val + 1 < 2 * k ∧
      0 < 2 * b.val + 2 ∧
      2 * b.val + 2 < 2 * k
    have := a.isLt
    have := b.isLt
    omega

theorem radialRedSiteVertex_not_boundary {k : ℕ}
    (site : RadialRedSite k) :
    ¬radialSquareBoundary k
      (radialRedSiteVertex site).u
      (radialRedSiteVertex site).v := by
  obtain ⟨hu0, huk, hv0, hvk⟩ :=
    radialRedSiteVertex_interior site
  unfold radialSquareBoundary
  omega

/-- Northeast half of a split grid vertex. -/
def radialRedSiteNortheast {k : ℕ}
    (site : RadialRedSite k) : RadialSquareHalf k where
  vertex := radialRedSiteVertex site
  southwest := false
  boundary_part := by intros; rfl

/-- Southwest half of the same split grid vertex. -/
def radialRedSiteSouthwest {k : ℕ}
    (site : RadialRedSite k) : RadialSquareHalf k where
  vertex := radialRedSiteVertex site
  southwest := true
  boundary_part := by
    intro hboundary
    exact False.elim (radialRedSiteVertex_not_boundary site hboundary)

theorem radialRedSite_halves_sameVertex {k : ℕ}
    (site : RadialRedSite k) :
    (radialRedSiteNortheast site).vertex =
      (radialRedSiteSouthwest site).vertex := rfl

theorem radialRedSite_halves_ne {k : ℕ}
    (site : RadialRedSite k) :
    radialRedSiteNortheast site ≠ radialRedSiteSouthwest site := by
  intro heq
  have h := congrArg RadialSquareHalf.southwest heq
  cases h

/-- There are exactly `2k(k−1)` internal red edge occurrences. -/
theorem radialRedSite_card (k : ℕ) :
    Fintype.card (RadialRedSite k) = 2 * k * (k - 1) := by
  simp [RadialRedSite]
  ring

/-- All interior vertices, independently of how the red edges are
later ordered in a numbered map. -/
abbrev RadialSquareInteriorVertex (k : ℕ) :=
  {vertex : RadialSquareVertex k //
    ¬radialSquareBoundary k vertex.u vertex.v}

def radialRedSiteInterior {k : ℕ} (site : RadialRedSite k) :
    RadialSquareInteriorVertex k :=
  ⟨radialRedSiteVertex site, radialRedSiteVertex_not_boundary site⟩

theorem radialRedSiteVertex_injective (k : ℕ) :
    Function.Injective
      (radialRedSiteVertex : RadialRedSite k → RadialSquareVertex k) := by
  intro first second heq
  have hu := congrArg (fun v : RadialSquareVertex k => v.u) heq
  have hv := congrArg (fun v : RadialSquareVertex k => v.v) heq
  rcases first with ⟨a, b⟩ | ⟨a, b⟩ <;>
    rcases second with ⟨c, d⟩ | ⟨c, d⟩
  · have ha : a.val = c.val := by
      change 2 * a.val + 2 = 2 * c.val + 2 at hu
      omega
    have hb : b.val = d.val := by
      change 2 * b.val + 1 = 2 * d.val + 1 at hv
      omega
    exact congrArg Sum.inl (Prod.ext (Fin.ext ha) (Fin.ext hb))
  · change 2 * a.val + 2 = 2 * c.val + 1 at hu
    omega
  · change 2 * a.val + 1 = 2 * c.val + 2 at hu
    omega
  · have ha : a.val = c.val := by
      change 2 * a.val + 1 = 2 * c.val + 1 at hu
      omega
    have hb : b.val = d.val := by
      change 2 * b.val + 2 = 2 * d.val + 2 at hv
      omega
    exact congrArg Sum.inr (Prod.ext (Fin.ext ha) (Fin.ext hb))

/-- Every interior checkerboard vertex has exactly one of the two
coordinate forms in `RadialRedSite`. -/
theorem radialRedSiteVertex_surjective (k : ℕ) :
    ∀ vertex : RadialSquareInteriorVertex k,
      ∃ site : RadialRedSite k,
        radialRedSiteVertex site = vertex.val := by
  intro ⟨vertex, hinterior⟩
  have hu0 : 0 < vertex.u := by
    have : vertex.u ≠ 0 := by
      intro heq
      exact hinterior (Or.inl heq)
    omega
  have huk : vertex.u < 2 * k := by
    have : vertex.u ≠ 2 * k := by
      intro heq
      exact hinterior (Or.inr (Or.inl heq))
    have := vertex.u_bound
    omega
  have hv0 : 0 < vertex.v := by
    have : vertex.v ≠ 0 := by
      intro heq
      exact hinterior (Or.inr (Or.inr (Or.inl heq)))
    omega
  have hvk : vertex.v < 2 * k := by
    have : vertex.v ≠ 2 * k := by
      intro heq
      exact hinterior (Or.inr (Or.inr (Or.inr heq)))
    have := vertex.v_bound
    omega
  by_cases heven : vertex.u % 2 = 0
  · have hodd : vertex.v % 2 = 1 := by
      have := vertex.parity
      omega
    let a : Fin (k - 1) :=
      ⟨vertex.u / 2 - 1, by omega⟩
    let b : Fin k := ⟨vertex.v / 2, by omega⟩
    refine ⟨Sum.inl (a, b), ?_⟩
    apply RadialSquareVertex.ext
    · change 2 * (vertex.u / 2 - 1) + 2 = vertex.u
      omega
    · change 2 * (vertex.v / 2) + 1 = vertex.v
      omega
  · have hodd : vertex.u % 2 = 1 := by omega
    have hevenv : vertex.v % 2 = 0 := by
      have := vertex.parity
      omega
    let a : Fin k := ⟨vertex.u / 2, by omega⟩
    let b : Fin (k - 1) :=
      ⟨vertex.v / 2 - 1, by omega⟩
    refine ⟨Sum.inr (a, b), ?_⟩
    apply RadialSquareVertex.ext
    · change 2 * (vertex.u / 2) + 1 = vertex.u
      omega
    · change 2 * (vertex.v / 2 - 1) + 2 = vertex.v
      omega

/-- The red-site index is an exact enumeration of interior grid
vertices, including the empty index when `k≤1`. -/
noncomputable def radialRedSiteInteriorEquiv (k : ℕ) :
    RadialRedSite k ≃ RadialSquareInteriorVertex k := by
  apply Equiv.ofBijective radialRedSiteInterior
  constructor
  · intro first second heq
    exact radialRedSiteVertex_injective k
      (congrArg Subtype.val heq)
  · intro vertex
    obtain ⟨site, hsite⟩ :=
      radialRedSiteVertex_surjective k vertex
    exact ⟨site, Subtype.ext hsite⟩

end Undec.Core.Holant.Problem
