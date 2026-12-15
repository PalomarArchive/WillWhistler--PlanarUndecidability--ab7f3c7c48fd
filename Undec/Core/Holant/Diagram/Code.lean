module

public import Undec.Core.Holant.Diagram.HalfEdge

/-!
# Canonical finite half-edge codes

Numeric table presentations of half-edge diagrams. Counts are natural
numbers and every table is indexed by a corresponding `Fin` type. A
well-formed code denotes the semantic `HalfEdge` object without quotienting
or classical choice.

The table representation is the effective object manipulated by later
gluing, substitution, embedding, encoding, and reduction algorithms.
Bitstream serialisation is built as a separate encoding layer over these
finite tables.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram

open scoped BigOperators

universe u

/-- Numeric finite tables underlying an open half-edge diagram. -/
structure ShapeCode where
  /-- Number of flags. -/
  flagCount : ℕ
  /-- Number of internal vertices. -/
  vertexCount : ℕ
  /-- Number of ordered boundary labels. -/
  boundaryCount : ℕ
  /-- Attachment table for flags. -/
  attach : Fin flagCount → Fin vertexCount ⊕ Fin boundaryCount
  /-- Edge-pairing table. -/
  pairing : Fin flagCount → Fin flagCount
  /-- Arity table for vertices. -/
  arity : Fin vertexCount → ℕ
  /-- Ordered flag occupying each tensor port. -/
  portFlag :
    (vertex : Fin vertexCount) → Fin (arity vertex) → Fin flagCount
  /-- Flag carrying each ordered boundary label. -/
  boundaryFlag : Fin boundaryCount → Fin flagCount
  /-- Number of free closed wires. -/
  circles : ℕ

namespace ShapeCode

/-- Structural well-formedness of numeric half-edge tables. -/
structure WellFormed (code : ShapeCode) : Prop where
  /-- Pairing is an involution. -/
  pairing_involutive : Function.Involutive code.pairing
  /-- Pairing has no fixed flag. -/
  pairing_fixedPointFree :
    ∀ flag, code.pairing flag ≠ flag
  /-- Port flags have the declared vertex attachment. -/
  attach_portFlag :
    ∀ vertex port,
      code.attach (code.portFlag vertex port) = Sum.inl vertex
  /-- Port flags at one vertex are distinct. -/
  portFlag_injective :
    ∀ vertex, Function.Injective (code.portFlag vertex)
  /-- Every vertex-attached flag occurs in its port table. -/
  portFlag_complete :
    ∀ vertex flag, code.attach flag = Sum.inl vertex →
      ∃ port, code.portFlag vertex port = flag
  /-- Boundary flags have the declared boundary attachment. -/
  attach_boundaryFlag :
    ∀ boundary,
      code.attach (code.boundaryFlag boundary) = Sum.inr boundary
  /-- Every boundary-attached flag occurs in the boundary table. -/
  boundaryFlag_complete :
    ∀ boundary flag, code.attach flag = Sum.inr boundary →
      flag = code.boundaryFlag boundary

/-- Well-formedness of a finite numeric code is decidable. -/
instance instDecidableWellFormed (code : ShapeCode) :
    Decidable code.WellFormed := by
  apply decidable_of_iff (
    (∀ flag, code.pairing (code.pairing flag) = flag) ∧
    (∀ flag, code.pairing flag ≠ flag) ∧
    (∀ vertex port,
      code.attach (code.portFlag vertex port) = Sum.inl vertex) ∧
    (∀ vertex firstPort secondPort,
      code.portFlag vertex firstPort =
        code.portFlag vertex secondPort → firstPort = secondPort) ∧
    (∀ vertex flag, code.attach flag = Sum.inl vertex →
      ∃ port, code.portFlag vertex port = flag) ∧
    (∀ boundary,
      code.attach (code.boundaryFlag boundary) = Sum.inr boundary) ∧
    (∀ boundary flag, code.attach flag = Sum.inr boundary →
      flag = code.boundaryFlag boundary))
  constructor
  · rintro ⟨hpair, hfixed, hattachPort, hinjective, hcompletePort,
      hattachBoundary, hcompleteBoundary⟩
    exact
      { pairing_involutive := hpair
        pairing_fixedPointFree := hfixed
        attach_portFlag := hattachPort
        portFlag_injective := hinjective
        portFlag_complete := hcompletePort
        attach_boundaryFlag := hattachBoundary
        boundaryFlag_complete := hcompleteBoundary }
  · intro h
    exact
      ⟨h.pairing_involutive, h.pairing_fixedPointFree,
        h.attach_portFlag, h.portFlag_injective,
        h.portFlag_complete, h.attach_boundaryFlag,
        h.boundaryFlag_complete⟩

/-- Total number of ordered tensor ports. -/
def portCount (code : ShapeCode) : ℕ :=
  ∑ vertex, code.arity vertex

/-- Coarse exact table-item count, before binary index widths and signature
payloads are included. -/
def itemCount (code : ShapeCode) : ℕ :=
  code.flagCount + code.vertexCount + code.boundaryCount +
    code.portCount + code.circles

/-- Denote a well-formed numeric shape after supplying its vertex tensors. -/
@[reducible]
def denote {R : Type u} {domainCardinality : ℕ}
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (signature :
      (vertex : Fin code.vertexCount) →
        Signature R domainCardinality (code.arity vertex)) :
    HalfEdge R domainCardinality (Fin code.boundaryCount) where
  Flag := Fin code.flagCount
  Vertex := Fin code.vertexCount
  attach := code.attach
  pairing := code.pairing
  pairing_involutive := hwellFormed.pairing_involutive
  pairing_fixedPointFree := hwellFormed.pairing_fixedPointFree
  arity := code.arity
  signature := signature
  portFlag := code.portFlag
  attach_portFlag := hwellFormed.attach_portFlag
  portFlag_injective := hwellFormed.portFlag_injective
  portFlag_complete := hwellFormed.portFlag_complete
  boundaryFlag := code.boundaryFlag
  attach_boundaryFlag := hwellFormed.attach_boundaryFlag
  boundaryFlag_complete := hwellFormed.boundaryFlag_complete
  circles := code.circles

@[simp]
theorem denote_circles {R : Type u} {domainCardinality : ℕ}
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (signature :
      (vertex : Fin code.vertexCount) →
        Signature R domainCardinality (code.arity vertex)) :
    (code.denote hwellFormed signature).circles = code.circles :=
  rfl

/-- The denotation has exactly the coded number of flags. -/
theorem card_flag_denote {R : Type u} {domainCardinality : ℕ}
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (signature :
      (vertex : Fin code.vertexCount) →
        Signature R domainCardinality (code.arity vertex)) :
    Fintype.card (code.denote hwellFormed signature).Flag =
      code.flagCount := by
  exact Fintype.card_fin code.flagCount

/-- The denotation has exactly the coded number of vertices. -/
theorem card_vertex_denote {R : Type u} {domainCardinality : ℕ}
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (signature :
      (vertex : Fin code.vertexCount) →
        Signature R domainCardinality (code.arity vertex)) :
    Fintype.card (code.denote hwellFormed signature).Vertex =
      code.vertexCount := by
  exact Fintype.card_fin code.vertexCount

end ShapeCode

/-- A shape code carrying an arity-indexed finite signature label at every
vertex. -/
structure LabelledCode (SignatureCode : ℕ → Type) where
  /-- Underlying half-edge tables. -/
  shape : ShapeCode
  /-- Encoded signature label at each vertex. -/
  signatureCode :
    (vertex : Fin shape.vertexCount) →
      SignatureCode (shape.arity vertex)

namespace LabelledCode

/-- Denote a well-formed labelled code through an exact signature decoder. -/
def denote {R : Type u} {domainCardinality : ℕ}
    {SignatureCode : ℕ → Type}
    (code : LabelledCode SignatureCode)
    (hwellFormed : code.shape.WellFormed)
    (decodeSignature :
      (arity : ℕ) → SignatureCode arity →
        Signature R domainCardinality arity) :
    HalfEdge R domainCardinality (Fin code.shape.boundaryCount) :=
  code.shape.denote hwellFormed
    (fun vertex =>
      decodeSignature (code.shape.arity vertex)
        (code.signatureCode vertex))

end LabelledCode

end Undec.Core.Holant.Diagram
