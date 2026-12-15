module

public import Undec.Core.Holant.Problem.PlanarPottsRadialBandRails

/-!
# Exhaustion of the three rails in an unswitched radial band

Every blue grid half with band label `j` is one of the six displayed
coordinate families: top, bottom, left rail, right rail, southwest
interior middle, or northeast interior middle. The proof uses the
three-rail arithmetic classification, odd checkerboard parity, and
the rule excluding southwest halves at boundary vertices.

This is the surjectivity half of the explicit 4k-cycle certificate.
It does not itself prove adjacency or connectivity.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

private theorem radialHalf_eq_of_data {k : ℕ}
    {first second : RadialSquareHalf k}
    (hu : first.vertex.u = second.vertex.u)
    (hv : first.vertex.v = second.vertex.v)
    (hp : first.southwest = second.southwest) :
    first = second :=
  RadialSquareHalf.ext (RadialSquareVertex.ext hu hv) hp

/-- The six coordinate families exhaust the fibre of band `j`. -/
theorem radialBand_fibre_covered
    {k j : ℕ} (hj : j < k) (half : RadialSquareHalf k)
    (hband : radialSquareHalfBand half = j) :
    half = radialBandTop k j hj ∨
    half = radialBandBottom k j hj ∨
    (∃ t, ∃ ht : t < k, half = radialBandLeft k j t hj ht) ∨
    (∃ t, ∃ ht : t < k, half = radialBandRight k j t hj ht) ∨
    (∃ t, ∃ ht0 : 0 < t, ∃ ht : t < k,
      half = radialBandMiddleSouthwest k j t hj ht0 ht) ∨
    (∃ t, ∃ ht0 : 0 < t, ∃ ht : t < k,
      half = radialBandMiddleNortheast k j t hj ht0 ht) := by
  have hleftBoundary : half.vertex.u = 0 →
      half.southwest = false := by
    intro hzero
    apply half.boundary_part
    unfold radialSquareBoundary
    exact Or.inl hzero
  have hband' : radialSquareBand k half.vertex.u
      half.southwest = j := hband
  have hrails := radialSquareBand_three_rails k
    half.vertex.u j half.southwest hj half.vertex.u_bound
    hleftBoundary hband'
  rcases hrails with hu | hu | hu
  · obtain ⟨t, ht, hv⟩ :=
      RadialSquareVertex.odd_v_of_even_u half.vertex (by
        rw [hu]
        omega)
    have hp : half.southwest = false :=
      radialSquareBand_left_part k j half.southwest hj
        (by
          intro hjzero
          apply half.boundary_part
          unfold radialSquareBoundary
          left
          omega)
        (by simpa [hu] using hband')
    refine Or.inr (Or.inr (Or.inl ⟨t, ht, ?_⟩))
    exact radialHalf_eq_of_data hu hv hp
  · obtain ⟨t, ht, hv⟩ :=
      RadialSquareVertex.even_v_of_odd_u half.vertex (by
        rw [hu]
        omega)
    by_cases htop : t = 0
    · have hvzero : half.vertex.v = 0 := by omega
      have hp : half.southwest = false := by
        apply half.boundary_part
        unfold radialSquareBoundary
        exact Or.inr (Or.inr (Or.inl hvzero))
      exact Or.inl (radialHalf_eq_of_data hu hvzero hp)
    by_cases hbottom : t = k
    · have hvbottom : half.vertex.v = 2 * k := by omega
      have hp : half.southwest = false := by
        apply half.boundary_part
        unfold radialSquareBoundary
        exact Or.inr (Or.inr (Or.inr hvbottom))
      exact Or.inr (Or.inl
        (radialHalf_eq_of_data hu hvbottom hp))
    have ht0 : 0 < t := by omega
    have htk : t < k := by omega
    cases hpart : half.southwest with
    | true =>
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨t, ht0, htk, ?_⟩))))
        exact radialHalf_eq_of_data hu hv hpart
    | false =>
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨t, ht0, htk, ?_⟩))))
        exact radialHalf_eq_of_data hu hv hpart
  · obtain ⟨t, ht, hv⟩ :=
      RadialSquareVertex.odd_v_of_even_u half.vertex (by
        rw [hu]
        omega)
    have hp : half.southwest =
        (if j + 1 = k then false else true) := by
      by_cases hlast : j + 1 = k
      · have hboundary : radialSquareBoundary k
            half.vertex.u half.vertex.v := by
          unfold radialSquareBoundary
          right; left
          omega
        simpa [hlast] using half.boundary_part hboundary
      · have hstrict : j + 1 < k := by omega
        have hpart := radialSquareBand_right_part k j
          half.southwest hstrict (by simpa [hu] using hband')
        simpa [hlast] using hpart
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨t, ht, ?_⟩)))
    exact radialHalf_eq_of_data hu hv hp

end Undec.Core.Holant.Problem
