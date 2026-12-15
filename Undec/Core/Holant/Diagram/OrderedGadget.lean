module

public import Undec.Core.Holant.Diagram.CodeDisjoint
public import Undec.Core.Holant.Diagram.CodeBoundaryRelabelDenotation
public import Undec.Core.Holant.Source.CanonicalRotation

/-!
# Ordered open gadgets

An open gadget has a fixed, type-level number of external ports. Its finite
tables and internal signatures are the same data used by the integrated
half-edge evaluator. This interface keeps the boundary order explicit when
gadgets are juxtaposed or their external ports are renamed.

The separate `IsComponentwiseOuterPlane` predicate uses the canonical
rotation of these very tables. Later operations must prove their own
source-preservation laws.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram

universe u

/-- A numeric open diagram with exactly `boundaryCount` ordered external
ports and a tensor on each internal vertex. -/
structure OrderedGadget (R : Type u) (domainCardinality boundaryCount : ℕ)
    where
  shape : ShapeCode
  boundaryCount_eq : shape.boundaryCount = boundaryCount
  wellFormed : shape.WellFormed
  signature :
    (vertex : Fin shape.vertexCount) →
      Signature R domainCardinality (shape.arity vertex)

namespace OrderedGadget

variable {R : Type u} {domainCardinality : ℕ}

/-- The canonical correspondence between the coded boundary and the
type-level external-port index. -/
def boundaryEquiv {n : ℕ}
    (gadget : OrderedGadget R domainCardinality n) :
    Fin gadget.shape.boundaryCount ≃ Fin n :=
  Equiv.cast (congrArg Fin gadget.boundaryCount_eq)

@[simp]
theorem boundaryEquiv_val {n : ℕ}
    (gadget : OrderedGadget R domainCardinality n)
    (boundary : Fin gadget.shape.boundaryCount) :
    (gadget.boundaryEquiv boundary).val = boundary.val := by
  rcases gadget with ⟨shape, hcount, hwell, signature⟩
  cases hcount
  rfl

/-- Evaluate the open tensor at an assignment to its typed external ports. -/
def evaluate [CommSemiring R] {n : ℕ}
    (gadget : OrderedGadget R domainCardinality n)
    (assignment : Fin n → Domain domainCardinality) : R :=
  (gadget.shape.denote gadget.wellFormed gadget.signature).evaluate
    (assignment ∘ gadget.boundaryEquiv)

/-- The exact number of entries in the shape's structural tables. The
signature payload is deliberately counted separately. -/
def itemCount {n : ℕ}
    (gadget : OrderedGadget R domainCardinality n) : ℕ :=
  gadget.shape.itemCount

/-- Every flag occupies exactly one internal port or one external port. -/
theorem portCount_add_boundaryCount_eq_flagCount {n : ℕ}
    (gadget : OrderedGadget R domainCardinality n) :
    gadget.shape.portCount + n = gadget.shape.flagCount := by
  classical
  have hcard :=
    Fintype.card_congr
      (Source.flagSlotEquiv gadget.shape gadget.wellFormed)
  simpa [Source.FlagSlot, ShapeCode.portCount,
    Fintype.card_sum, Fintype.card_sigma,
    gadget.boundaryCount_eq] using hcard

/-- The structural item count has a simple formula for valid typed gadgets. -/
theorem itemCount_eq {n : ℕ}
    (gadget : OrderedGadget R domainCardinality n) :
    gadget.itemCount =
      2 * gadget.shape.flagCount + gadget.shape.vertexCount +
        gadget.shape.circles := by
  have hports := gadget.portCount_add_boundaryCount_eq_flagCount
  unfold itemCount ShapeCode.itemCount
  rw [gadget.boundaryCount_eq]
  omega

/-- The canonical map uses the same ordered ports and boundary as the
tensor evaluator. Its total genus vanishes precisely for a componentwise
outer-plane gadget. -/
def IsComponentwiseOuterPlane {n : ℕ}
    (gadget : OrderedGadget R domainCardinality n) : Prop :=
  (Source.canonicalMap gadget.shape gadget.wellFormed).HasTotalGenus 0

/-- Juxtapose two open gadgets, concatenating their external-port orders. -/
def juxtapose {m n : ℕ}
    (first : OrderedGadget R domainCardinality m)
    (second : OrderedGadget R domainCardinality n) :
    OrderedGadget R domainCardinality (m + n) where
  shape := first.shape.disjointUnion second.shape
  boundaryCount_eq := by
    simp [first.boundaryCount_eq, second.boundaryCount_eq]
  wellFormed :=
    ShapeCode.disjointUnion_wellFormed
      first.wellFormed second.wellFormed
  signature :=
    ShapeCode.disjointUnionSignature
      first.shape second.shape first.signature second.signature

@[simp]
theorem itemCount_juxtapose {m n : ℕ}
    (first : OrderedGadget R domainCardinality m)
    (second : OrderedGadget R domainCardinality n) :
    (first.juxtapose second).itemCount =
      first.itemCount + second.itemCount := by
  exact ShapeCode.disjointUnion_itemCount first.shape second.shape

/-- The tensor of a juxtaposition is the product of the two tensors on
the initial and following boundary segments. -/
theorem evaluate_juxtapose [CommSemiring R] {m n : ℕ}
    (first : OrderedGadget R domainCardinality m)
    (second : OrderedGadget R domainCardinality n)
    (assignment : Fin (m + n) → Domain domainCardinality) :
    (first.juxtapose second).evaluate assignment =
      first.evaluate (assignment ∘ Fin.castAdd n) *
        second.evaluate (assignment ∘ Fin.natAdd m) := by
  let unionAssignment :
      Fin (first.shape.boundaryCount + second.shape.boundaryCount) →
        Domain domainCardinality :=
    assignment ∘ (first.juxtapose second).boundaryEquiv
  have h :=
    ShapeCode.evaluate_denote_disjointUnion
      first.shape second.shape first.wellFormed second.wellFormed
      first.signature second.signature unionAssignment
  calc
    (first.juxtapose second).evaluate assignment =
        ((first.shape.disjointUnion second.shape).denote
          (ShapeCode.disjointUnion_wellFormed
            first.wellFormed second.wellFormed)
          (ShapeCode.disjointUnionSignature
            first.shape second.shape first.signature second.signature)).evaluate
            unionAssignment := rfl
    _ =
        (first.shape.denote first.wellFormed first.signature).evaluate
            (unionAssignment ∘ Fin.castAdd second.shape.boundaryCount) *
          (second.shape.denote second.wellFormed second.signature).evaluate
            (unionAssignment ∘ Fin.natAdd first.shape.boundaryCount) := h
    _ = _ := by
      congr 1
      · congr 1
        funext boundary
        apply congrArg assignment
        apply Fin.ext
        rcases first with ⟨firstShape, hfirstCount, hfirstWell, firstSignature⟩
        rcases second with ⟨secondShape, hsecondCount, hsecondWell, secondSignature⟩
        cases hfirstCount
        cases hsecondCount
        rfl
      · congr 1
        funext boundary
        apply congrArg assignment
        apply Fin.ext
        rcases first with ⟨firstShape, hfirstCount, hfirstWell, firstSignature⟩
        rcases second with ⟨secondShape, hsecondCount, hsecondWell, secondSignature⟩
        cases hfirstCount
        cases hsecondCount
        rfl

/-- Transport an external-port permutation to the boundary labels of the
underlying numeric code. -/
def codePermutation {n : ℕ}
    (gadget : OrderedGadget R domainCardinality n)
    (permutation : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin gadget.shape.boundaryCount) :=
  (gadget.boundaryEquiv.trans permutation).trans
    gadget.boundaryEquiv.symm

/-- Rename the ordered external ports without changing any internal
signature or edge. -/
def relabel {n : ℕ}
    (gadget : OrderedGadget R domainCardinality n)
    (permutation : Equiv.Perm (Fin n)) :
    OrderedGadget R domainCardinality n where
  shape := gadget.shape.relabelBoundary
    (gadget.codePermutation permutation)
  boundaryCount_eq := gadget.boundaryCount_eq
  wellFormed :=
    gadget.shape.relabelBoundary_wellFormed
      gadget.wellFormed (gadget.codePermutation permutation)
  signature := gadget.signature

@[simp]
theorem relabel_boundaryEquiv {n : ℕ}
    (gadget : OrderedGadget R domainCardinality n)
    (permutation : Equiv.Perm (Fin n)) :
    (gadget.relabel permutation).boundaryEquiv =
      gadget.boundaryEquiv := by
  rfl

@[simp]
theorem itemCount_relabel {n : ℕ}
    (gadget : OrderedGadget R domainCardinality n)
    (permutation : Equiv.Perm (Fin n)) :
    (gadget.relabel permutation).itemCount =
      gadget.itemCount := by
  exact ShapeCode.relabelBoundary_itemCount
    gadget.shape (gadget.codePermutation permutation)

/-- External-port renaming acts contravariantly on the tensor's inputs. -/
theorem evaluate_relabel [CommSemiring R] {n : ℕ}
    (gadget : OrderedGadget R domainCardinality n)
    (permutation : Equiv.Perm (Fin n))
    (assignment : Fin n → Domain domainCardinality) :
    (gadget.relabel permutation).evaluate assignment =
      gadget.evaluate (assignment ∘ permutation) := by
  have h :=
    ShapeCode.evaluate_denote_relabelBoundary
      gadget.shape gadget.wellFormed gadget.signature
      (gadget.codePermutation permutation)
      (assignment ∘ (gadget.relabel permutation).boundaryEquiv)
  calc
    (gadget.relabel permutation).evaluate assignment =
        ((gadget.shape.relabelBoundary
          (gadget.codePermutation permutation)).denote
          (gadget.shape.relabelBoundary_wellFormed
            gadget.wellFormed (gadget.codePermutation permutation))
          gadget.signature).evaluate
          (assignment ∘ (gadget.relabel permutation).boundaryEquiv) := rfl
    _ = (gadget.shape.denote gadget.wellFormed gadget.signature).evaluate
          ((assignment ∘ (gadget.relabel permutation).boundaryEquiv) ∘
            gadget.codePermutation permutation) := h
    _ = gadget.evaluate (assignment ∘ permutation) := by
      congr 1
      funext boundary
      simp only [Function.comp_apply, relabel_boundaryEquiv]
      rcases gadget with ⟨shape, hcount, hwell, signature⟩
      cases hcount
      rfl

end OrderedGadget

end Undec.Core.Holant.Diagram
