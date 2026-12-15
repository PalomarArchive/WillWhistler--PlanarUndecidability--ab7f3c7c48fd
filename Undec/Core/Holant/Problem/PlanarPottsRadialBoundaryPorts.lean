module

public import Undec.Core.Holant.Problem.PlanarPottsRadialRedSites

/-!
# Indexed radial tile boundary ports

The four `Fin 4` sides correspond, in order, to Vertigan's
`hr`, `rt`, `tl`, `lh` port families. The `Fin k` coordinate is
the port type minus one. This file identifies those `4k` labels
with all boundary checkerboard vertices in square coordinates.
It does not choose their cyclic outer-face order in a full tile.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

abbrev RadialBoundaryPort (k : ℕ) := Fin 4 × Fin k

/-- Square-coordinate boundary vertex of a typed port.
Sides zero through three are `hr`, `rt`, `tl`, `lh`. -/
def radialBoundaryPortVertex {k : ℕ}
    (port : RadialBoundaryPort k) : RadialSquareVertex k :=
  if hhr : port.1.val = 0 then
    ⟨2 * k, 2 * k - (2 * port.2.val + 1),
      by omega, by omega, by
        have := port.2.isLt
        omega⟩
  else if hrt : port.1.val = 1 then
    ⟨2 * port.2.val + 1, 0,
      by have := port.2.isLt; omega,
      by omega, by omega⟩
  else if htl : port.1.val = 2 then
    ⟨0, 2 * port.2.val + 1,
      by omega,
      by have := port.2.isLt; omega,
      by omega⟩
  else
    ⟨2 * k - (2 * port.2.val + 1), 2 * k,
      by omega, by omega, by
        have := port.2.isLt
        omega⟩

theorem radialBoundaryPortVertex_boundary {k : ℕ}
    (port : RadialBoundaryPort k) :
    radialSquareBoundary k
      (radialBoundaryPortVertex port).u
      (radialBoundaryPortVertex port).v := by
  rcases port with ⟨side, index⟩
  fin_cases side <;>
    simp [radialBoundaryPortVertex, radialSquareBoundary]

theorem radialBoundaryPort_card (k : ℕ) :
    Fintype.card (RadialBoundaryPort k) = 4 * k := by
  simp [RadialBoundaryPort]

/-- Distinct side/type labels name distinct checkerboard points;
the square's four corners are excluded by odd parity. -/
theorem radialBoundaryPortVertex_injective (k : ℕ) :
    Function.Injective
      (radialBoundaryPortVertex :
        RadialBoundaryPort k → RadialSquareVertex k) := by
  intro first second heq
  rcases first with ⟨firstSide, firstIndex⟩
  rcases second with ⟨secondSide, secondIndex⟩
  have hu := congrArg (fun v : RadialSquareVertex k => v.u) heq
  have hv := congrArg (fun v : RadialSquareVertex k => v.v) heq
  have hcodes : firstSide.val = secondSide.val ∧
      firstIndex.val = secondIndex.val := by
    fin_cases firstSide <;> fin_cases secondSide <;>
      simp [radialBoundaryPortVertex] at hu hv ⊢
    all_goals
      have := firstIndex.isLt
      have := secondIndex.isLt
      omega
  exact Prod.ext (Fin.ext hcodes.1) (Fin.ext hcodes.2)

/-- All checkerboard points on the four sides of the square. -/
abbrev RadialSquareBoundaryVertex (k : ℕ) :=
  {vertex : RadialSquareVertex k //
    radialSquareBoundary k vertex.u vertex.v}

def radialBoundaryPortBoundary {k : ℕ}
    (port : RadialBoundaryPort k) :
    RadialSquareBoundaryVertex k :=
  ⟨radialBoundaryPortVertex port,
    radialBoundaryPortVertex_boundary port⟩

/-- The four indexed port families exhaust the boundary. Odd
checkerboard parity excludes the corners, so no side overlaps. -/
theorem radialBoundaryPortVertex_surjective (k : ℕ) :
    ∀ vertex : RadialSquareBoundaryVertex k,
      ∃ port : RadialBoundaryPort k,
        radialBoundaryPortVertex port = vertex.val := by
  intro ⟨vertex, hboundary⟩
  rcases hboundary with hu0 | huk | hv0 | hvk
  · have hodd : vertex.v % 2 = 1 := by
      have := vertex.parity
      omega
    let index : Fin k := ⟨vertex.v / 2, by
      have := vertex.v_bound
      omega⟩
    refine ⟨(⟨2, by omega⟩, index), ?_⟩
    apply RadialSquareVertex.ext
    · simpa [radialBoundaryPortVertex] using hu0.symm
    · change 2 * (vertex.v / 2) + 1 = vertex.v
      omega
  · have hodd : vertex.v % 2 = 1 := by
      have := vertex.parity
      omega
    have hvlt : vertex.v < 2 * k := by
      have := vertex.v_bound
      omega
    let index : Fin k := ⟨(2 * k - vertex.v - 1) / 2, by omega⟩
    refine ⟨(⟨0, by omega⟩, index), ?_⟩
    apply RadialSquareVertex.ext
    · simpa [radialBoundaryPortVertex] using huk.symm
    · change 2 * k - (2 * ((2 * k - vertex.v - 1) / 2) + 1) =
        vertex.v
      omega
  · have hodd : vertex.u % 2 = 1 := by
      have := vertex.parity
      omega
    let index : Fin k := ⟨vertex.u / 2, by
      have := vertex.u_bound
      omega⟩
    refine ⟨(⟨1, by omega⟩, index), ?_⟩
    apply RadialSquareVertex.ext
    · change 2 * (vertex.u / 2) + 1 = vertex.u
      omega
    · simpa [radialBoundaryPortVertex] using hv0.symm
  · have hodd : vertex.u % 2 = 1 := by
      have := vertex.parity
      omega
    have hult : vertex.u < 2 * k := by
      have := vertex.u_bound
      omega
    let index : Fin k := ⟨(2 * k - vertex.u - 1) / 2, by omega⟩
    refine ⟨(⟨3, by omega⟩, index), ?_⟩
    apply RadialSquareVertex.ext
    · change 2 * k - (2 * ((2 * k - vertex.u - 1) / 2) + 1) =
        vertex.u
      omega
    · simpa [radialBoundaryPortVertex] using hvk.symm

/-- The port index is an exact enumeration of square-boundary
vertices, including the empty case at width zero. -/
noncomputable def radialBoundaryPortBoundaryEquiv (k : ℕ) :
    RadialBoundaryPort k ≃ RadialSquareBoundaryVertex k := by
  apply Equiv.ofBijective radialBoundaryPortBoundary
  constructor
  · intro first second heq
    exact radialBoundaryPortVertex_injective k
      (congrArg Subtype.val heq)
  · intro vertex
    obtain ⟨port, hport⟩ :=
      radialBoundaryPortVertex_surjective k vertex
    exact ⟨port, Subtype.ext hport⟩

end Undec.Core.Holant.Problem
