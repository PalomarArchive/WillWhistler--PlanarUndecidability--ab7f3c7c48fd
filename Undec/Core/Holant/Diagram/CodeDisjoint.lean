module

public import Undec.Core.Holant.Diagram.CodeOperations
public import Undec.Core.Holant.Diagram.Disjoint
public import Undec.Core.Holant.Diagram.Isomorphism
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Denotation of canonical code-level disjoint union

The dependent code operation uses initial and following `Fin` segments,
whereas semantic disjoint union uses sum types.  This module supplies the
explicit segment/sum isomorphism and derives the evaluation theorem.

The raw-table parser bridge is kept in `Undec.Core.Holant.Diagram.RawOperations`; this
module concerns only dependent codes and semantic denotation.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.ShapeCode

open Undec.Core.Holant.Diagram.HalfEdge

universe u

/-- Combine signature assignments along the two vertex segments of a
dependent disjoint-union code. -/
def disjointUnionSignature
    {R : Type u} {domainCardinality : ℕ}
    (first second : ShapeCode)
    (firstSignature :
      (vertex : Fin first.vertexCount) →
        Signature R domainCardinality (first.arity vertex))
    (secondSignature :
      (vertex : Fin second.vertexCount) →
        Signature R domainCardinality (second.arity vertex)) :
    (vertex : Fin (first.disjointUnion second).vertexCount) →
      Signature R domainCardinality
        ((first.disjointUnion second).arity vertex) :=
  Fin.addCases
    (fun vertex =>
      Tensor.castArity
        (disjointUnion_arity_castAdd first second vertex)
        (firstSignature vertex))
    (fun vertex =>
      Tensor.castArity
        (disjointUnion_arity_natAdd first second vertex)
        (secondSignature vertex))

/-- The semantic sum-type disjoint union and the denotation of canonical
segment-indexed code disjoint union are isomorphic as ordered diagrams. -/
def denoteDisjointUnionIsomorphism
    {R : Type u} {domainCardinality : ℕ}
    (first second : ShapeCode)
    (hfirst : first.WellFormed)
    (hsecond : second.WellFormed)
    (firstSignature :
      (vertex : Fin first.vertexCount) →
        Signature R domainCardinality (first.arity vertex))
    (secondSignature :
      (vertex : Fin second.vertexCount) →
        Signature R domainCardinality (second.arity vertex)) :
    HalfEdge.Isomorphism
      ((first.denote hfirst firstSignature).disjointUnion
        (second.denote hsecond secondSignature))
      ((first.disjointUnion second).denote
        (disjointUnion_wellFormed hfirst hsecond)
        (disjointUnionSignature first second
          firstSignature secondSignature)) where
  flagEquiv := finSumFinEquiv
  vertexEquiv := finSumFinEquiv
  boundaryEquiv := finSumFinEquiv
  attach_commutes := by
    intro flag
    cases flag with
    | inl flag =>
      change Fin first.flagCount at flag
      simp only [ShapeCode.denote, HalfEdge.disjointUnion,
        Sum.elim_inl]
      rw [show
        (@finSumFinEquiv first.flagCount second.flagCount)
            (Sum.inl flag) =
          Fin.castAdd second.flagCount flag from rfl]
      simp only [Fin.addCases_left]
      cases first.attach flag <;> rfl
    | inr flag =>
      change Fin second.flagCount at flag
      simp only [ShapeCode.denote, HalfEdge.disjointUnion,
        Sum.elim_inr]
      rw [show
        (@finSumFinEquiv first.flagCount second.flagCount)
            (Sum.inr flag) =
          Fin.natAdd first.flagCount flag from rfl]
      simp only [Fin.addCases_right]
      cases second.attach flag <;> rfl
  pairing_commutes := by
    intro flag
    cases flag with
    | inl flag =>
      change Fin first.flagCount at flag
      change
        (first.disjointUnion second).pairing
            (Fin.castAdd second.flagCount flag) =
          Fin.castAdd second.flagCount
            (first.pairing flag)
      exact disjointUnion_pairing_castAdd first second flag
    | inr flag =>
      change Fin second.flagCount at flag
      change
        (first.disjointUnion second).pairing
            (Fin.natAdd first.flagCount flag) =
          Fin.natAdd first.flagCount
            (second.pairing flag)
      exact disjointUnion_pairing_natAdd first second flag
  arity_eq := by
    intro vertex
    cases vertex with
    | inl vertex =>
      exact disjointUnion_arity_castAdd first second vertex
    | inr vertex =>
      exact disjointUnion_arity_natAdd first second vertex
  signature_eq := by
    intro vertex assignment
    cases vertex with
    | inl vertex =>
      change Fin first.vertexCount at vertex
      simp [ShapeCode.denote, HalfEdge.disjointUnion,
        disjointUnionSignature]
    | inr vertex =>
      change Fin second.vertexCount at vertex
      simp [ShapeCode.denote, HalfEdge.disjointUnion,
        disjointUnionSignature]
  portFlag_commutes := by
    intro vertex port
    cases vertex with
    | inl vertex =>
      change Fin first.vertexCount at vertex
      exact
        disjointUnion_portFlag_castAdd
          first second vertex port
    | inr vertex =>
      change Fin second.vertexCount at vertex
      exact
        disjointUnion_portFlag_natAdd
          first second vertex port
  boundaryFlag_commutes := by
    intro boundary
    cases boundary with
    | inl boundary =>
      exact
        disjointUnion_boundaryFlag_castAdd
          first second boundary
    | inr boundary =>
      exact
        disjointUnion_boundaryFlag_natAdd
          first second boundary
  circles_eq := rfl

/-- Evaluation of dependent code disjoint union factors into the two
component evaluations, with boundary assignments restricted to their
canonical initial and following segments. -/
theorem evaluate_denote_disjointUnion
    {R : Type u} {domainCardinality : ℕ}
    [CommSemiring R]
    (first second : ShapeCode)
    (hfirst : first.WellFormed)
    (hsecond : second.WellFormed)
    (firstSignature :
      (vertex : Fin first.vertexCount) →
        Signature R domainCardinality (first.arity vertex))
    (secondSignature :
      (vertex : Fin second.vertexCount) →
        Signature R domainCardinality (second.arity vertex))
    (boundaryAssignment :
      Fin (first.boundaryCount + second.boundaryCount) →
        Domain domainCardinality) :
    ((first.disjointUnion second).denote
        (disjointUnion_wellFormed hfirst hsecond)
        (disjointUnionSignature first second
          firstSignature secondSignature)).evaluate
      boundaryAssignment =
      (first.denote hfirst firstSignature).evaluate
          (boundaryAssignment ∘
            Fin.castAdd second.boundaryCount) *
        (second.denote hsecond secondSignature).evaluate
          (boundaryAssignment ∘
            Fin.natAdd first.boundaryCount) := by
  let firstDiagram := first.denote hfirst firstSignature
  let secondDiagram := second.denote hsecond secondSignature
  let isomorphism :=
    denoteDisjointUnionIsomorphism first second hfirst hsecond
      firstSignature secondSignature
  calc
    ((first.disjointUnion second).denote
          (disjointUnion_wellFormed hfirst hsecond)
          (disjointUnionSignature first second
            firstSignature secondSignature)).evaluate
        boundaryAssignment =
        (firstDiagram.disjointUnion secondDiagram).evaluate
          (boundaryAssignment ∘
            isomorphism.boundaryEquiv) :=
      isomorphism.evaluate_eq boundaryAssignment
    _ =
        firstDiagram.evaluate
            ((boundaryAssignment ∘
              isomorphism.boundaryEquiv) ∘ Sum.inl) *
          secondDiagram.evaluate
            ((boundaryAssignment ∘
              isomorphism.boundaryEquiv) ∘ Sum.inr) :=
      HalfEdge.evaluate_disjointUnion _ _ _
    _ = _ := by
      simp [firstDiagram, secondDiagram,
        isomorphism,
        denoteDisjointUnionIsomorphism,
        Function.comp_def]

end Undec.Core.Holant.Diagram.ShapeCode
