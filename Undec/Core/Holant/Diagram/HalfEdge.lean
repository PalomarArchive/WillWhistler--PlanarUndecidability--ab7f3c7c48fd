module

public import Undec.Core.Holant.Core.FiniteTensor
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Fintype.BigOperators

/-!
# Semantic half-edge diagrams

Finite open tensor diagrams in flag form. Flags are paired into edges and
attached either to an internal vertex or to one uniquely labelled boundary
port. Each internal flag is also assigned a unique ordered signature slot.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram

open scoped BigOperators

universe u

/-- A finite open half-edge diagram over a homogeneous finite domain.

Boundary labels form an arbitrary finite type at the semantic layer.
Effective codes specialise them to canonical `Fin n` labels. -/
structure HalfEdge (R : Type u) (domainCardinality : ℕ)
    (Boundary : Type) [Fintype Boundary] [DecidableEq Boundary] where
  /-- Flags, or half-edges. -/
  Flag : Type
  /-- Internal tensor vertices. -/
  Vertex : Type
  /-- Flags form a finite type. -/
  [flagFintype : Fintype Flag]
  /-- Flag equality is decidable. -/
  [flagDecidableEq : DecidableEq Flag]
  /-- Vertices form a finite type. -/
  [vertexFintype : Fintype Vertex]
  /-- Each flag is attached to an internal vertex or boundary label. -/
  attach : Flag → Vertex ⊕ Boundary
  /-- The fixed-point-free edge pairing. -/
  pairing : Flag → Flag
  /-- Pairing twice returns the original flag. -/
  pairing_involutive : Function.Involutive pairing
  /-- No flag is paired with itself. -/
  pairing_fixedPointFree : ∀ flag, pairing flag ≠ flag
  /-- Arity of each internal tensor vertex. -/
  arity : Vertex → ℕ
  /-- Tensor placed at each internal vertex. -/
  signature :
    (vertex : Vertex) → Signature R domainCardinality (arity vertex)
  /-- Flag occupying each ordered signature port. -/
  portFlag : (vertex : Vertex) → Fin (arity vertex) → Flag
  /-- A port flag is attached to its declared vertex. -/
  attach_portFlag :
    ∀ vertex port, attach (portFlag vertex port) = Sum.inl vertex
  /-- Distinct ports at one vertex have distinct flags. -/
  portFlag_injective :
    ∀ vertex, Function.Injective (portFlag vertex)
  /-- Every flag attached to a vertex occupies a declared port. -/
  portFlag_complete :
    ∀ vertex flag, attach flag = Sum.inl vertex →
      ∃ port, portFlag vertex port = flag
  /-- Distinguished flag attached to each boundary label. -/
  boundaryFlag : Boundary → Flag
  /-- A boundary flag is attached to its declared boundary label. -/
  attach_boundaryFlag :
    ∀ boundary, attach (boundaryFlag boundary) = Sum.inr boundary
  /-- Every flag attached to a boundary label is its distinguished flag. -/
  boundaryFlag_complete :
    ∀ boundary flag, attach flag = Sum.inr boundary →
      flag = boundaryFlag boundary
  /-- Closed wire components containing no internal vertex or boundary. -/
  circles : ℕ

attribute [instance] HalfEdge.flagFintype HalfEdge.flagDecidableEq
  HalfEdge.vertexFintype

namespace HalfEdge

variable {R : Type u} {domainCardinality : ℕ}
variable {Boundary : Type} [Fintype Boundary] [DecidableEq Boundary]

/-- Boundary flags of distinct labels are distinct. -/
theorem boundaryFlag_injective
    (diagram : HalfEdge R domainCardinality Boundary) :
    Function.Injective diagram.boundaryFlag := by
  intro first second h
  have hfirst := diagram.attach_boundaryFlag first
  have hsecond := diagram.attach_boundaryFlag second
  rw [h, hsecond] at hfirst
  exact (Sum.inr.inj hfirst).symm

/-- A port flag can never be a boundary flag. -/
theorem portFlag_ne_boundaryFlag
    (diagram : HalfEdge R domainCardinality Boundary)
    (vertex : diagram.Vertex) (port : Fin (diagram.arity vertex))
    (boundary : Boundary) :
    diagram.portFlag vertex port ≠ diagram.boundaryFlag boundary := by
  intro h
  have himpossible :
      (Sum.inl vertex : diagram.Vertex ⊕ Boundary) = Sum.inr boundary := by
    rw [← diagram.attach_portFlag vertex port,
      ← diagram.attach_boundaryFlag boundary, h]
  exact Sum.inl_ne_inr himpossible

/-- An assignment of domain values to all flags. -/
abbrev FlagAssignment
    (diagram : HalfEdge R domainCardinality Boundary) :=
  diagram.Flag → Domain domainCardinality

/-- An assignment of domain values to the ordered boundary. -/
abbrev BoundaryAssignment :=
  Boundary → Domain domainCardinality

/-- A flag assignment respects edge pairing and the supplied boundary
values. -/
def Compatible (diagram : HalfEdge R domainCardinality Boundary)
    (flagAssignment : diagram.FlagAssignment)
    (boundaryAssignment : BoundaryAssignment
      (domainCardinality := domainCardinality) (Boundary := Boundary)) :
    Prop :=
  (∀ flag, flagAssignment (diagram.pairing flag) = flagAssignment flag) ∧
    ∀ boundary,
      flagAssignment (diagram.boundaryFlag boundary) =
        boundaryAssignment boundary

/-- Compatibility is decidable from the finite diagram data. -/
instance instDecidableCompatible
    (diagram : HalfEdge R domainCardinality Boundary)
    (flagAssignment : diagram.FlagAssignment)
    (boundaryAssignment : BoundaryAssignment
      (domainCardinality := domainCardinality) (Boundary := Boundary)) :
    Decidable (diagram.Compatible flagAssignment boundaryAssignment) := by
  unfold Compatible
  infer_instance

/-- The ordered assignment seen by an internal vertex. -/
def vertexAssignment
    (diagram : HalfEdge R domainCardinality Boundary)
    (flagAssignment : diagram.FlagAssignment)
    (vertex : diagram.Vertex) :
    Assignment domainCardinality (diagram.arity vertex) :=
  fun port => flagAssignment (diagram.portFlag vertex port)

/-- Product of all vertex tensors for one flag assignment. -/
def assignmentWeight [CommMonoid R]
    (diagram : HalfEdge R domainCardinality Boundary)
    (flagAssignment : diagram.FlagAssignment) : R :=
  ∏ vertex : diagram.Vertex,
    diagram.signature vertex
      (diagram.vertexAssignment flagAssignment vertex)

/-- Open tensor denoted by a half-edge diagram.

The sum ranges over flag assignments. Compatibility indicators identify the
two flags of every edge and fix boundary flags. Each free circle contributes
one factor equal to the domain cardinality. -/
def evaluate [CommSemiring R]
    (diagram : HalfEdge R domainCardinality Boundary)
    (boundaryAssignment : BoundaryAssignment
      (domainCardinality := domainCardinality) (Boundary := Boundary)) : R :=
  ∑ flagAssignment : diagram.FlagAssignment,
    if diagram.Compatible flagAssignment boundaryAssignment then
      (domainCardinality : R) ^ diagram.circles *
        diagram.assignmentWeight flagAssignment
    else 0

/-- The unique assignment to an empty boundary. -/
def emptyBoundaryAssignment :
    BoundaryAssignment
      (domainCardinality := domainCardinality) (Boundary := Empty) :=
  Empty.elim

/-- Partition function of a closed half-edge diagram. -/
def partitionFunction [CommSemiring R]
    (diagram : HalfEdge R domainCardinality Empty) : R :=
  diagram.evaluate emptyBoundaryAssignment

/-! ## Elementary diagrams -/

/-- The empty closed diagram. -/
def empty : HalfEdge R domainCardinality Empty where
  Flag := Empty
  Vertex := Empty
  attach := Empty.elim
  pairing := Empty.elim
  pairing_involutive := fun flag => flag.elim
  pairing_fixedPointFree := fun flag => flag.elim
  arity := Empty.elim
  signature := fun vertex => Empty.elim vertex
  portFlag := fun vertex => vertex.elim
  attach_portFlag := fun vertex => vertex.elim
  portFlag_injective := fun vertex => vertex.elim
  portFlag_complete := fun vertex => vertex.elim
  boundaryFlag := Empty.elim
  attach_boundaryFlag := fun boundary => boundary.elim
  boundaryFlag_complete := fun boundary => boundary.elim
  circles := 0

/-- A closed diagram consisting only of free circles. -/
def circlesOnly (count : ℕ) : HalfEdge R domainCardinality Empty :=
  { empty with circles := count }

/-- The identity strand with two boundary flags and no internal vertex. -/
def strand : HalfEdge R domainCardinality (Fin 2) where
  Flag := Fin 2
  Vertex := Empty
  attach := Sum.inr
  pairing := Fin.rev
  pairing_involutive := Fin.rev_involutive
  pairing_fixedPointFree := by decide
  arity := Empty.elim
  signature := fun vertex => Empty.elim vertex
  portFlag := fun vertex => vertex.elim
  attach_portFlag := fun vertex => vertex.elim
  portFlag_injective := fun vertex => vertex.elim
  portFlag_complete := fun vertex => vertex.elim
  boundaryFlag := id
  attach_boundaryFlag := fun _ => rfl
  boundaryFlag_complete := fun _ _ h => Sum.inr.inj h
  circles := 0

/-- Present one tensor as a corolla whose ordered vertex ports are connected
to equally ordered boundary flags. -/
def corolla {arity : ℕ} (value : Tensor R domainCardinality arity) :
    HalfEdge R domainCardinality (Fin arity) where
  Flag := Fin arity ⊕ Fin arity
  Vertex := Unit
  attach
    | Sum.inl _ => Sum.inl ()
    | Sum.inr boundary => Sum.inr boundary
  pairing
    | Sum.inl port => Sum.inr port
    | Sum.inr boundary => Sum.inl boundary
  pairing_involutive := fun flag => by
    cases flag <;> rfl
  pairing_fixedPointFree := fun flag => by
    cases flag with
    | inl port =>
        intro h
        exact Sum.inr_ne_inl h
    | inr boundary =>
        intro h
        exact Sum.inl_ne_inr h
  arity := fun _ => arity
  signature := fun _ => value
  portFlag := fun _ port => Sum.inl port
  attach_portFlag := fun _ _ => rfl
  portFlag_injective := fun _ _ _ h => Sum.inl.inj h
  portFlag_complete := fun vertex flag h => by
    cases vertex
    cases flag with
    | inl port => exact ⟨port, rfl⟩
    | inr boundary => exact (Sum.inr_ne_inl h).elim
  boundaryFlag := Sum.inr
  attach_boundaryFlag := fun _ => rfl
  boundaryFlag_complete := fun boundary flag h => by
    cases flag with
    | inl port => exact (Sum.inl_ne_inr h).elim
    | inr oldBoundary =>
        exact congrArg Sum.inr (Sum.inr.inj h)
  circles := 0

/-! ## Boundary relabelling -/

/-- Transport the boundary labels of a semantic diagram along an
equivalence. -/
def relabel {NewBoundary : Type} [Fintype NewBoundary]
    [DecidableEq NewBoundary]
    (diagram : HalfEdge R domainCardinality Boundary)
    (equivalence : Boundary ≃ NewBoundary) :
    HalfEdge R domainCardinality NewBoundary where
  Flag := diagram.Flag
  Vertex := diagram.Vertex
  attach := fun flag => (diagram.attach flag).map id equivalence
  pairing := diagram.pairing
  pairing_involutive := diagram.pairing_involutive
  pairing_fixedPointFree := diagram.pairing_fixedPointFree
  arity := diagram.arity
  signature := diagram.signature
  portFlag := diagram.portFlag
  attach_portFlag := fun vertex port => by
    simp [diagram.attach_portFlag vertex port]
  portFlag_injective := diagram.portFlag_injective
  portFlag_complete := fun vertex flag h => by
    rcases hattach : diagram.attach flag with oldVertex | oldBoundary
    · simp only [hattach, Sum.map_inl] at h
      have hvertex : oldVertex = vertex := by
        exact Sum.inl.inj h
      subst vertex
      exact diagram.portFlag_complete oldVertex flag hattach
    · simp [hattach] at h
  boundaryFlag := fun boundary =>
    diagram.boundaryFlag (equivalence.symm boundary)
  attach_boundaryFlag := fun boundary => by
    simp [diagram.attach_boundaryFlag (equivalence.symm boundary)]
  boundaryFlag_complete := fun boundary flag h => by
    rcases hattach : diagram.attach flag with vertex | oldBoundary
    · simp [hattach] at h
    · simp only [hattach, Sum.map_inr] at h
      have heq : equivalence oldBoundary = boundary := Sum.inr.inj h
      subst boundary
      simpa using diagram.boundaryFlag_complete oldBoundary flag hattach
  circles := diagram.circles

/-- Compatibility commutes with boundary relabelling. -/
theorem compatible_relabel_iff
    {NewBoundary : Type} [Fintype NewBoundary]
    [DecidableEq NewBoundary]
    (diagram : HalfEdge R domainCardinality Boundary)
    (equivalence : Boundary ≃ NewBoundary)
    (flagAssignment : diagram.FlagAssignment)
    (boundaryAssignment :
      NewBoundary → Domain domainCardinality) :
    (diagram.relabel equivalence).Compatible flagAssignment
        boundaryAssignment ↔
      diagram.Compatible flagAssignment
        (boundaryAssignment ∘ equivalence) := by
  constructor
  · rintro ⟨hedges, hboundary⟩
    refine ⟨hedges, fun boundary => ?_⟩
    simpa [relabel] using hboundary (equivalence boundary)
  · rintro ⟨hedges, hboundary⟩
    refine ⟨hedges, fun boundary => ?_⟩
    simpa [relabel] using hboundary (equivalence.symm boundary)

/-- Diagram evaluation is invariant under boundary relabelling, with the
boundary assignment transported contravariantly. -/
theorem evaluate_relabel [CommSemiring R]
    {NewBoundary : Type} [Fintype NewBoundary]
    [DecidableEq NewBoundary]
    (diagram : HalfEdge R domainCardinality Boundary)
    (equivalence : Boundary ≃ NewBoundary)
    (boundaryAssignment :
      NewBoundary → Domain domainCardinality) :
    (diagram.relabel equivalence).evaluate boundaryAssignment =
      diagram.evaluate (boundaryAssignment ∘ equivalence) := by
  classical
  unfold evaluate
  apply Finset.sum_congr rfl
  intro flagAssignment _
  by_cases hcompatible :
      diagram.Compatible flagAssignment
        (boundaryAssignment ∘ equivalence)
  · rw [ite_eq_left hcompatible,
      ite_eq_left ((diagram.compatible_relabel_iff equivalence
        flagAssignment boundaryAssignment).mpr hcompatible)]
    rfl
  · rw [ite_eq_right hcompatible,
      ite_eq_right (fun h => hcompatible
        ((diagram.compatible_relabel_iff equivalence
          flagAssignment boundaryAssignment).mp h))]

/-! ## Disjoint union -/

/-- Disjoint union of two half-edge diagrams. Vertex, flag, and boundary
types are combined by disjoint sum, preserving the ordered slots at every
vertex. -/
@[reducible]
def disjointUnion {SecondBoundary : Type} [Fintype SecondBoundary]
    [DecidableEq SecondBoundary]
    (first : HalfEdge R domainCardinality Boundary)
    (second : HalfEdge R domainCardinality SecondBoundary) :
    HalfEdge R domainCardinality (Boundary ⊕ SecondBoundary) where
  Flag := first.Flag ⊕ second.Flag
  Vertex := first.Vertex ⊕ second.Vertex
  attach := Sum.elim
    (fun flag => (first.attach flag).map Sum.inl Sum.inl)
    (fun flag => (second.attach flag).map Sum.inr Sum.inr)
  pairing := Sum.map first.pairing second.pairing
  pairing_involutive := fun flag => by
    cases flag with
    | inl oldFlag =>
        exact congrArg Sum.inl (first.pairing_involutive oldFlag)
    | inr oldFlag =>
        exact congrArg Sum.inr (second.pairing_involutive oldFlag)
  pairing_fixedPointFree := fun flag => by
    cases flag with
    | inl oldFlag =>
        simpa using fun h => first.pairing_fixedPointFree oldFlag h
    | inr oldFlag =>
        simpa using fun h => second.pairing_fixedPointFree oldFlag h
  arity
    | Sum.inl vertex => first.arity vertex
    | Sum.inr vertex => second.arity vertex
  signature
    | Sum.inl vertex => first.signature vertex
    | Sum.inr vertex => second.signature vertex
  portFlag
    | Sum.inl vertex => fun port => Sum.inl (first.portFlag vertex port)
    | Sum.inr vertex => fun port => Sum.inr (second.portFlag vertex port)
  attach_portFlag := fun vertex port => by
    cases vertex <;>
      simp [first.attach_portFlag, second.attach_portFlag]
  portFlag_injective := fun vertex => by
    cases vertex with
    | inl oldVertex =>
        intro firstPort secondPort h
        exact first.portFlag_injective oldVertex (Sum.inl.inj h)
    | inr oldVertex =>
        intro firstPort secondPort h
        exact second.portFlag_injective oldVertex (Sum.inr.inj h)
  portFlag_complete := fun vertex flag h => by
    cases vertex with
    | inl vertex =>
        cases flag with
        | inl flag =>
            rcases hattach : first.attach flag with oldVertex | boundary
            · simp [hattach] at h
              have hvertex : oldVertex = vertex := by
                exact h
              subst vertex
              obtain ⟨port, hport⟩ :=
                first.portFlag_complete oldVertex flag hattach
              exact ⟨port, congrArg Sum.inl hport⟩
            · simp [hattach] at h
        | inr flag =>
            rcases hattach : second.attach flag with oldVertex | boundary <;>
              simp [hattach] at h
    | inr vertex =>
        cases flag with
        | inl flag =>
            rcases hattach : first.attach flag with oldVertex | boundary <;>
              simp [hattach] at h
        | inr flag =>
            rcases hattach : second.attach flag with oldVertex | boundary
            · simp [hattach] at h
              have hvertex : oldVertex = vertex := by
                exact h
              subst vertex
              obtain ⟨port, hport⟩ :=
                second.portFlag_complete oldVertex flag hattach
              exact ⟨port, congrArg Sum.inr hport⟩
            · simp [hattach] at h
  boundaryFlag := Sum.elim
    (fun boundary => Sum.inl (first.boundaryFlag boundary))
    (fun boundary => Sum.inr (second.boundaryFlag boundary))
  attach_boundaryFlag := fun boundary => by
    cases boundary <;>
      simp [first.attach_boundaryFlag, second.attach_boundaryFlag]
  boundaryFlag_complete := fun boundary flag h => by
    cases boundary with
    | inl boundary =>
        cases flag with
        | inl flag =>
            rcases hattach : first.attach flag with vertex | oldBoundary
            · simp [hattach] at h
            · simp [hattach] at h
              have hboundary : oldBoundary = boundary := by
                exact h
              subst boundary
              simpa using
                first.boundaryFlag_complete oldBoundary flag hattach
        | inr flag =>
            rcases hattach : second.attach flag with vertex | oldBoundary <;>
              simp [hattach] at h
    | inr boundary =>
        cases flag with
        | inl flag =>
            rcases hattach : first.attach flag with vertex | oldBoundary <;>
              simp [hattach] at h
        | inr flag =>
            rcases hattach : second.attach flag with vertex | oldBoundary
            · simp [hattach] at h
            · simp [hattach] at h
              have hboundary : oldBoundary = boundary := by
                exact h
              subst boundary
              simpa using
                second.boundaryFlag_complete oldBoundary flag hattach
  circles := first.circles + second.circles

end HalfEdge

end Undec.Core.Holant.Diagram
