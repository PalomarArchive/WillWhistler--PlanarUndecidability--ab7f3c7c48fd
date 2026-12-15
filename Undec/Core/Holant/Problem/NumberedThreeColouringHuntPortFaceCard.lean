module

public import Undec.Core.Holant.Problem.NumberedThreeColouringHuntFinitePortFaces
public import Mathlib.Tactic

/-!
# Number of expected square, triangle, and exterior faces

For width `m+2`, the strict lower-triangular grid has `m` diagonal
turn triangles and one square for each strictly ordered pair in
`Fin m`. The face-index cardinal is therefore
`1 + m + m * (m-1) / 2`.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.NumberedThreeColouringHuntPortPacket

private abbrev StrictPair (m : ℕ) :=
  {pair : Fin m × Fin m // pair.1 < pair.2}

private def squareIndexEquiv (m : ℕ) :
    SquareIndex (m + 2) ≃ StrictPair m where
  toFun square :=
    ⟨(⟨square.val.2, by have := square.property; omega⟩,
      ⟨square.val.1 - 1, by have := square.property; omega⟩),
      by
        change square.val.2 < square.val.1 - 1
        have := square.property
        omega⟩
  invFun pair :=
    ⟨(pair.val.2.val + 1, pair.val.1.val), by
      have hlt := pair.property
      have hbound := pair.val.2.isLt
      have hfirst := pair.val.1.isLt
      change pair.val.1.val + 1 < pair.val.2.val + 1 ∧
        pair.val.2.val + 1 + 1 < m + 2
      omega⟩
  left_inv square := by
    apply Subtype.ext
    apply Prod.ext
    · simp only
      have := square.property
      omega
    · rfl
  right_inv pair := by
    apply Subtype.ext
    apply Prod.ext <;> apply Fin.ext
    · rfl
    · simp

private def triangleIndexEquiv (m : ℕ) :
    TriangleIndex (m + 2) ≃ Fin m where
  toFun triangle :=
    ⟨triangle.val - 1, by have := triangle.property; omega⟩
  invFun row :=
    ⟨row.val + 1, by have := row.isLt; omega⟩
  left_inv triangle := by
    apply Subtype.ext
    simp only
    have := triangle.property
    omega
  right_inv row := by
    apply Fin.ext
    simp

private def strictPairSigmaEquiv (m : ℕ) :
    StrictPair m ≃
      Σ last : Fin m, {first : Fin m // first < last} where
  toFun pair := ⟨pair.val.2, ⟨pair.val.1, pair.property⟩⟩
  invFun pair := ⟨(pair.2.val, pair.1), pair.2.property⟩
  left_inv pair := by
    apply Subtype.ext
    rfl
  right_inv pair := by
    cases pair with
    | mk last first =>
        rfl

private theorem strictPair_card (m : ℕ) :
    Fintype.card (StrictPair m) = m * (m - 1) / 2 := by
  calc
    Fintype.card (StrictPair m) =
        ∑ last : Fin m,
          Fintype.card {first : Fin m // first < last} := by
      rw [Fintype.card_congr (strictPairSigmaEquiv m),
        Fintype.card_sigma]
    _ = ∑ last : Fin m, last.val := by
      apply Finset.sum_congr rfl
      intro last _
      rw [Fintype.card_subtype]
      rw [Finset.filter_gt_eq_Iio]
      exact Fin.card_Iio last
    _ = m * (m - 1) / 2 := by
      simpa using
        (Fin.sum_univ_eq_sum_range (fun i : ℕ => i) m).trans
          (Finset.sum_range_id m)

/-- Exact count of the finite face representatives, for every
nontrivial grid width. -/
theorem expectedFaceCount_formula (m : ℕ) :
    Fintype.card (FaceIndex (m + 2)) =
      1 + m + m * (m - 1) / 2 := by
  change Fintype.card (Unit ⊕ SquareIndex (m + 2) ⊕
    TriangleIndex (m + 2)) = _
  rw [Fintype.card_sum, Fintype.card_sum]
  have hsquare := Fintype.card_congr (squareIndexEquiv m)
  have htriangle := Fintype.card_congr (triangleIndexEquiv m)
  rw [hsquare, htriangle, strictPair_card]
  simp only [Fintype.card_unit, Fintype.card_fin]
  omega

end Undec.Core.Holant.Problem.NumberedThreeColouringHuntPortPacket
