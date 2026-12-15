module

public import Undec.Core.Holant.Diagram.CodeOrientedSubstitutionSignature
public import Undec.Core.Holant.Diagram.VertexExcisionEvaluation

/-!
# Evaluation of numeric vertex excision

The dependent cut code retains the original flags and pairing, and its
flattened boundary consists of the old boundary followed by the excised
vertex's ordered ports. The results here compare its assignments and weights
with those of the original code.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.ShapeCode

open scoped BigOperators

universe u

/-- Excision leaves every flag's mate at its original numeric index. -/
@[simp]
theorem exciseVertex_pairing
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (removed : Fin code.vertexCount)
    (flag : Fin code.flagCount) :
    (code.exciseVertex hwellFormed removed).pairing flag =
      code.pairing flag := by
  rfl

/-- Numeric-cut compatibility is old compatibility together with the
ordered values specified on the deleted vertex's ports. -/
theorem exciseVertex_denote_compatible_iff
    {R : Type u} {domainCardinality : ℕ}
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (signature :
      (vertex : Fin code.vertexCount) →
        Signature R domainCardinality (code.arity vertex))
    (removed : Fin code.vertexCount)
    (flags : Fin code.flagCount → Domain domainCardinality)
    (outer : Fin code.boundaryCount → Domain domainCardinality)
    (ports : Assignment domainCardinality (code.arity removed)) :
    ((code.exciseVertex hwellFormed removed).denote
      (code.exciseVertex_wellFormed hwellFormed removed)
      (exciseVertexSignature code hwellFormed signature removed)).Compatible
        flags (Fin.append outer ports) ↔
      (code.denote hwellFormed signature).Compatible flags outer ∧
        (code.denote hwellFormed signature).vertexAssignment flags removed =
          ports := by
  constructor
  · rintro ⟨hpair, hboundary⟩
    constructor
    · constructor
      · intro flag
        exact hpair flag
      · intro boundary
        have h := hboundary (Fin.castAdd (code.arity removed) boundary)
        change
          flags ((code.exciseVertex hwellFormed removed).boundaryFlag
            (Fin.castAdd (code.arity removed) boundary)) =
            Fin.append outer ports
              (Fin.castAdd (code.arity removed) boundary) at h
        rw [code.exciseVertex_boundaryFlag_old,
          Fin.append_left] at h
        exact h
    · funext port
      have h := hboundary (Fin.natAdd code.boundaryCount port)
      change
        flags ((code.exciseVertex hwellFormed removed).boundaryFlag
          (Fin.natAdd code.boundaryCount port)) =
          Fin.append outer ports (Fin.natAdd code.boundaryCount port) at h
      rw [code.exciseVertex_boundaryFlag_port,
        Fin.append_right] at h
      exact h
  · rintro ⟨⟨hpair, houter⟩, hports⟩
    constructor
    · intro flag
      exact hpair flag
    · intro boundary
      cases hsplit : finSumFinEquiv.symm boundary with
      | inl old =>
          have hboundary := finSumFinEquiv.apply_symm_apply boundary
          rw [hsplit, finSumFinEquiv_apply_left] at hboundary
          subst boundary
          change
            flags ((code.exciseVertex hwellFormed removed).boundaryFlag
              (Fin.castAdd (code.arity removed) old)) =
              Fin.append outer ports
                (Fin.castAdd (code.arity removed) old)
          rw [code.exciseVertex_boundaryFlag_old,
            Fin.append_left]
          exact houter old
      | inr port =>
          have hboundary := finSumFinEquiv.apply_symm_apply boundary
          rw [hsplit, finSumFinEquiv_apply_right] at hboundary
          subst boundary
          change
            flags ((code.exciseVertex hwellFormed removed).boundaryFlag
              (Fin.natAdd code.boundaryCount port)) =
              Fin.append outer ports
                (Fin.natAdd code.boundaryCount port)
          rw [code.exciseVertex_boundaryFlag_port,
            Fin.append_right]
          exact congrFun hports port

/-- The numeric cut and the semantic cut have the same product of surviving
vertex weights on every flag assignment. -/
theorem exciseVertex_denote_assignmentWeight_eq
    {R : Type u} {domainCardinality : ℕ} [CommMonoid R]
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (signature :
      (vertex : Fin code.vertexCount) →
        Signature R domainCardinality (code.arity vertex))
    (removed : Fin code.vertexCount)
    (flags : Fin code.flagCount → Domain domainCardinality) :
    ((code.exciseVertex hwellFormed removed).denote
      (code.exciseVertex_wellFormed hwellFormed removed)
      (exciseVertexSignature code hwellFormed signature removed)).assignmentWeight
        flags =
      ((code.denote hwellFormed signature).exciseVertex removed).assignmentWeight
        flags := by
  classical
  letI :=
    ((code.denote hwellFormed signature).exciseVertex removed).vertexFintype
  unfold HalfEdge.assignmentWeight
  apply @Fintype.prod_equiv _ _ R
    (Fin.fintype (code.vertexCount - 1))
    ((code.denote hwellFormed signature).exciseVertex removed).vertexFintype
    inferInstance
    (code.survivingVertexEquiv removed).symm
  intro vertex
  rfl

/-- A numeric vertex cut and the semantic cut have the same value when the
old and exposed-port boundary assignments are concatenated. -/
theorem evaluate_denote_exciseVertex_append
    {R : Type u} {domainCardinality : ℕ} [CommSemiring R]
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (signature :
      (vertex : Fin code.vertexCount) →
        Signature R domainCardinality (code.arity vertex))
    (removed : Fin code.vertexCount)
    (outer : Fin code.boundaryCount → Domain domainCardinality)
    (ports : Assignment domainCardinality (code.arity removed)) :
    ((code.exciseVertex hwellFormed removed).denote
      (code.exciseVertex_wellFormed hwellFormed removed)
      (exciseVertexSignature code hwellFormed signature removed)).evaluate
        (Fin.append outer ports) =
      ((code.denote hwellFormed signature).exciseVertex removed).evaluate
        (Sum.elim outer ports) := by
  classical
  let numeric :=
    (code.exciseVertex hwellFormed removed).denote
      (code.exciseVertex_wellFormed hwellFormed removed)
      (exciseVertexSignature code hwellFormed signature removed)
  let original := code.denote hwellFormed signature
  let semantic := original.exciseVertex removed
  have hcompatible (flags : Fin code.flagCount → Domain domainCardinality) :
      numeric.Compatible flags (Fin.append outer ports) ↔
        semantic.Compatible flags (Sum.elim outer ports) :=
    (exciseVertex_denote_compatible_iff
      code hwellFormed signature removed flags outer ports).trans
      (HalfEdge.exciseVertex_compatible_iff
        original removed flags outer ports).symm
  change numeric.evaluate (Fin.append outer ports) =
    semantic.evaluate (Sum.elim outer ports)
  unfold HalfEdge.evaluate
  apply Fintype.sum_congr
  intro flags
  by_cases hnumeric : numeric.Compatible flags (Fin.append outer ports)
  · have hsemantic := (hcompatible flags).mp hnumeric
    simp only [hnumeric, hsemantic, ↓reduceIte]
    have hweight :=
      exciseVertex_denote_assignmentWeight_eq
        code hwellFormed signature removed flags
    rw [hweight]
    rfl
  · have hsemantic :
        ¬semantic.Compatible flags (Sum.elim outer ports) :=
      fun h => hnumeric ((hcompatible flags).mpr h)
    simp [hnumeric, hsemantic]

/-- The numeric cut code presents the semantic vertex cut under the
canonical equivalence between a sum boundary and a flat Fin boundary. -/
theorem evaluate_denote_exciseVertex
    {R : Type u} {domainCardinality : ℕ} [CommSemiring R]
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (signature :
      (vertex : Fin code.vertexCount) →
        Signature R domainCardinality (code.arity vertex))
    (removed : Fin code.vertexCount)
    (boundaryAssignment :
      Fin (code.boundaryCount + code.arity removed) →
        Domain domainCardinality) :
    ((code.exciseVertex hwellFormed removed).denote
      (code.exciseVertex_wellFormed hwellFormed removed)
      (exciseVertexSignature code hwellFormed signature removed)).evaluate
        boundaryAssignment =
      ((code.denote hwellFormed signature).exciseVertex removed).evaluate
        (boundaryAssignment ∘ finSumFinEquiv) := by
  let outer : Fin code.boundaryCount → Domain domainCardinality :=
    boundaryAssignment ∘ Fin.castAdd (code.arity removed)
  let ports : Fin (code.arity removed) → Domain domainCardinality :=
    boundaryAssignment ∘ Fin.natAdd code.boundaryCount
  have hflat : Fin.append outer ports = boundaryAssignment := by
    exact Fin.append_castAdd_natAdd
  have hsum :
      Sum.elim outer ports = boundaryAssignment ∘ finSumFinEquiv := by
    funext boundary
    cases boundary with
    | inl old =>
        simp [outer, finSumFinEquiv_apply_left]
    | inr port =>
        simp [ports, finSumFinEquiv_apply_right]
  simpa only [hflat, hsum] using
    (evaluate_denote_exciseVertex_append
      code hwellFormed signature removed outer ports)

/-- The original coded tensor is recovered by contracting the numeric cut
tensor against the removed vertex's original signature. -/
theorem evaluate_eq_sum_denote_exciseVertex
    {R : Type u} {domainCardinality : ℕ} [CommSemiring R]
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (signature :
      (vertex : Fin code.vertexCount) →
        Signature R domainCardinality (code.arity vertex))
    (removed : Fin code.vertexCount)
    (outer : Fin code.boundaryCount → Domain domainCardinality) :
    (code.denote hwellFormed signature).evaluate outer =
      ∑ ports : Assignment domainCardinality (code.arity removed),
        signature removed ports *
          ((code.exciseVertex hwellFormed removed).denote
            (code.exciseVertex_wellFormed hwellFormed removed)
            (exciseVertexSignature code hwellFormed signature removed)).evaluate
              (Fin.append outer ports) := by
  calc
    (code.denote hwellFormed signature).evaluate outer =
        ∑ ports : Assignment domainCardinality (code.arity removed),
          signature removed ports *
            ((code.denote hwellFormed signature).exciseVertex removed).evaluate
              (Sum.elim outer ports) :=
      HalfEdge.evaluate_eq_sum_exciseVertex
        (code.denote hwellFormed signature) removed outer
    _ = _ := by
      apply Fintype.sum_congr
      intro ports
      exact congrArg (signature removed ports * ·)
        (evaluate_denote_exciseVertex_append
          code hwellFormed signature removed outer ports).symm

end Undec.Core.Holant.Diagram.ShapeCode
