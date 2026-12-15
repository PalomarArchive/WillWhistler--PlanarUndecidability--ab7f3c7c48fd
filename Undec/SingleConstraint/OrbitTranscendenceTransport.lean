module

public import Undec.SingleConstraint.BinaryRootNormalization
public import Undec.SingleConstraint.MatrixEntrySubstitution

/-! Special-linear transport of relations among binary orbit coefficients. -/

@[expose] public section

namespace Undec.SingleConstraint

open MvPolynomial

variable {K : Type} [Field K]

private theorem trdeg_adjoin_range_eq_of_relations {σ S : Type} [CommRing S] [Algebra K S]
    (x y : σ → S) (relations : ∀ p : MvPolynomial σ K, aeval x p = 0 ↔ aeval y p = 0) :
    Algebra.trdeg K (Algebra.adjoin K (Set.range x)) =
      Algebra.trdeg K (Algebra.adjoin K (Set.range y)) := by
  let f := aeval (R := K) x
  let g := aeval (R := K) y
  have same : RingHom.ker f = RingHom.ker g := by
    ext p
    exact relations p
  rw [← aeval_range (R := K) x, ← aeval_range (R := K) y]
  exact ((Ideal.quotientKerEquivRange f).symm.trans
    ((Ideal.quotientEquivAlgOfEq K same).trans (Ideal.quotientKerEquivRange g))).trdeg_eq

private theorem aeval_genericOrbitCoefficient_substitute {n : ℕ}
    (g : Matrix (Fin 2) (Fin 2) K) (p : BinaryForm K n) (q : MvPolynomial (Fin (n + 1)) K) :
    aeval (genericOrbitCoefficient (binarySubstitute n g p)) q =
      matrixEntrySubstitution g (aeval (genericOrbitCoefficient p) q) := by
  rw [comp_aeval_apply]
  exact congrArg (fun x : Fin (n + 1) → MvPolynomial (Fin 4) K => aeval x q)
    (funext fun i => (matrixEntrySubstitution_genericOrbitCoefficient g p i).symm)

private theorem matrixEntrySubstitution_leftInverse (g : Matrix.SpecialLinearGroup (Fin 2) K) :
    Function.LeftInverse (matrixEntrySubstitution g⁻¹.val) (matrixEntrySubstitution g.val) := by
  intro p
  change ((matrixEntrySubstitution g⁻¹.val).comp (matrixEntrySubstitution g.val)) p = p
  rw [matrixEntrySubstitution_comp]
  change matrixEntrySubstitution (g * g⁻¹).val p = p
  rw [mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one, matrixEntrySubstitution_one, AlgHom.id_apply]

/-- Special-linear substitution preserves all relations on the full matrix orbit. -/
theorem genericOrbitRelations_binaryRepresentation {n : ℕ}
    (g : Matrix.SpecialLinearGroup (Fin 2) K) (p : BinaryForm K n) (q : MvPolynomial (Fin (n + 1)) K) :
    aeval (genericOrbitCoefficient (binaryRepresentation n g p)) q = 0 ↔
      aeval (genericOrbitCoefficient p) q = 0 := by
  change aeval (genericOrbitCoefficient (binarySubstitute n g⁻¹.val p)) q = 0 ↔ _
  rw [aeval_genericOrbitCoefficient_substitute]
  exact (injective_iff_map_eq_zero' _).1 (matrixEntrySubstitution_leftInverse g⁻¹).injective _

private theorem aeval_genericDetOne_eq_zero_iff_specialLinear [Infinite K] (p : MvPolynomial (Fin 4) K) :
    aeval (genericDetOneEntries K) p = 0 ↔
      ∀ g : Matrix.SpecialLinearGroup (Fin 2) K, aeval (matrixEntries g.val) p = 0 := by
  rw [aeval_genericDetOne_eq_zero_iff]
  constructor
  · intro vanishes g
    have det : g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 = 1 :=
      (Matrix.det_fin_two g.val).symm.trans g.property
    exact vanishes _ _ _ _ (by linear_combination det)
  · intro vanishes a b c d det
    let g : Matrix.SpecialLinearGroup (Fin 2) K := ⟨matrixOfEntries ![a, b, c, d], by
      rw [Matrix.det_fin_two]
      change a * d - b * c = 1
      linear_combination det⟩
    simpa only [g, matrixEntries_matrixOfEntries] using vanishes g

/-- The ideal of relations on determinant-one matrices is preserved by special-linear pullback. -/
theorem aeval_genericDetOne_matrixEntrySubstitution_eq_zero_iff [Infinite K]
    (g : Matrix.SpecialLinearGroup (Fin 2) K) (p : MvPolynomial (Fin 4) K) :
    aeval (genericDetOneEntries K) (matrixEntrySubstitution g.val p) = 0 ↔
      aeval (genericDetOneEntries K) p = 0 := by
  simp only [aeval_genericDetOne_eq_zero_iff_specialLinear, aeval_matrixEntrySubstitution]
  change (∀ h : Matrix.SpecialLinearGroup (Fin 2) K, aeval (matrixEntries (g * h).val) p = 0) ↔ _
  constructor
  · intro all h
    simpa only [← mul_assoc, mul_inv_cancel, one_mul] using all (g⁻¹ * h)
  · exact fun all h => all (g * h)

/-- Special-linear substitution preserves all relations on the determinant-one orbit. -/
theorem detOneOrbitRelations_binaryRepresentation [Infinite K] {n : ℕ}
    (g : Matrix.SpecialLinearGroup (Fin 2) K) (p : BinaryForm K n) (q : MvPolynomial (Fin (n + 1)) K) :
    aeval (detOneOrbitCoefficient (binaryRepresentation n g p)) q = 0 ↔
      aeval (detOneOrbitCoefficient p) q = 0 := by
  have reads (r : BinaryForm K n) : aeval (detOneOrbitCoefficient r) q =
      aeval (genericDetOneEntries K) (aeval (genericOrbitCoefficient r) q) :=
    (comp_aeval_apply (genericOrbitCoefficient r) (aeval (genericDetOneEntries K)) q).symm
  rw [reads, reads]
  change aeval (genericDetOneEntries K)
    (aeval (genericOrbitCoefficient (binarySubstitute n g⁻¹.val p)) q) = 0 ↔ _
  rw [aeval_genericOrbitCoefficient_substitute, aeval_genericDetOne_matrixEntrySubstitution_eq_zero_iff]

private theorem binaryRepresentation_nonzero {n : ℕ} (g : Matrix.SpecialLinearGroup (Fin 2) K)
    (p : BinaryForm K n) (nonzero : p.val ≠ 0) : (binaryRepresentation n g p).val ≠ 0 := by
  intro zero
  have same : binaryRepresentation n g p = binaryRepresentation n g 0 :=
    (Subtype.ext zero).trans (map_zero _).symm
  exact nonzero (congrArg Subtype.val (binaryRepresentation_injective g same))

/-- With three distinct factor roots, the full orbit coefficient algebra has transcendence degree four. -/
theorem trdeg_genericOrbitCoefficients_of_three_roots [IsAlgClosed K] {n : ℕ} (positive : 0 < n)
    (p : BinaryForm K n) (nonzero : p.val ≠ 0) (roots : HasThreeDistinctLinearFactors p.val) :
    Algebra.trdeg K (Algebra.adjoin K (Set.range (genericOrbitCoefficient p))) = 4 := by
  obtain ⟨g, normalized⟩ := exists_normalized_binaryRoots p roots
  have same := trdeg_adjoin_range_eq_of_relations _ _ (genericOrbitRelations_binaryRepresentation g p)
  rw [← same]
  exact trdeg_genericOrbitCoefficients positive _ (binaryRepresentation_nonzero g p nonzero) normalized

/-- With three distinct factor roots, the determinant-one orbit coefficient algebra has transcendence degree three. -/
theorem trdeg_detOneOrbitCoefficients_of_three_roots [IsAlgClosed K] {n : ℕ}
    (p : BinaryForm K n) (nonzero : p.val ≠ 0) (roots : HasThreeDistinctLinearFactors p.val) :
    Algebra.trdeg K (Algebra.adjoin K (Set.range (detOneOrbitCoefficient p))) = 3 := by
  obtain ⟨g, normalized⟩ := exists_normalized_binaryRoots p roots
  have same := trdeg_adjoin_range_eq_of_relations _ _ (detOneOrbitRelations_binaryRepresentation g p)
  rw [← same]
  exact trdeg_detOneOrbitCoefficients _ (binaryRepresentation_nonzero g p nonzero) normalized

end Undec.SingleConstraint
