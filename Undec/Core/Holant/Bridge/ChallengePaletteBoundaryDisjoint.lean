module

public import Undec.Core.Holant.Bridge.ChallengePalettePairGlue

/-!
# Boundary-end colours under disjoint union

The flat boundary table of a disjoint union is the first table followed
by the second. A boundary wire stays in its original component, so its
far-end vertex colour is inherited directly.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Diagram
open Undec.Core.Holant.Diagram.LabelledCode

/-- Concatenate two certified boundary-colour tables in the same order as
dependent labelled disjoint union. -/
def disjointBoundaryColour
    (first second : LabelledCode (fun _ => Bool × ℕ))
    (firstColour : Fin first.shape.boundaryCount → Bool)
    (secondColour : Fin second.shape.boundaryCount → Bool) :
    Fin (disjointUnionDependent first second).shape.boundaryCount → Bool :=
  Fin.addCases firstColour secondColour

/-- Reindex a boundary-colour table through the reversal used by oriented
insertion. -/
def reversedBoundaryColour
    (code : LabelledCode (fun _ => Bool × ℕ))
    (boundaryColour : Fin code.shape.boundaryCount → Bool) :
    Fin (reverseBoundaryDependent code).shape.boundaryCount → Bool :=
  fun boundary => boundaryColour (Fin.rev boundary)

theorem BoundaryColoured.reverseBoundaryDependent
    (code : LabelledCode (fun _ => Bool × ℕ))
    (boundaryColour : Fin code.shape.boundaryCount → Bool)
    (hboundary : BoundaryColoured code boundaryColour) :
    BoundaryColoured (reverseBoundaryDependent code)
      (reversedBoundaryColour code boundaryColour) := by
  intro boundary
  rcases hboundary (Fin.rev boundary) with
    ⟨vertex, port, hpair, hside⟩
  refine ⟨vertex, port, ?_, hside⟩
  change code.shape.pairing
    (code.shape.boundaryFlag (Fin.rev boundary)) =
      code.shape.portFlag vertex port
  exact hpair

/-- Every boundary of a disjoint union reaches a vertex of the colour
specified by its component's original table. -/
theorem BoundaryColoured.disjointUnionDependent
    (first second : LabelledCode (fun _ => Bool × ℕ))
    (firstColour : Fin first.shape.boundaryCount → Bool)
    (secondColour : Fin second.shape.boundaryCount → Bool)
    (hfirst : BoundaryColoured first firstColour)
    (hsecond : BoundaryColoured second secondColour) :
    BoundaryColoured (disjointUnionDependent first second)
      (disjointBoundaryColour first second
        firstColour secondColour) := by
  intro boundary
  change Fin (first.shape.boundaryCount + second.shape.boundaryCount) at boundary
  let join : Fin first.shape.boundaryCount ⊕
      Fin second.shape.boundaryCount ≃
        Fin (first.shape.boundaryCount + second.shape.boundaryCount) :=
    finSumFinEquiv
  have hreconstruct : join (join.symm boundary) = boundary :=
    join.apply_symm_apply boundary
  cases hcase : join.symm boundary with
  | inl old =>
      have hboundary : boundary =
          Fin.castAdd second.shape.boundaryCount old := by
        calc
          boundary = join (join.symm boundary) := hreconstruct.symm
          _ = join (Sum.inl old) := by rw [hcase]
          _ = _ := rfl
      subst boundary
      rcases hfirst old with ⟨vertex, port, hpair, hside⟩
      let newPort : Fin
          ((first.shape.disjointUnion second.shape).arity
            (Fin.castAdd second.shape.vertexCount vertex)) :=
        Fin.cast
          (ShapeCode.disjointUnion_arity_castAdd
            first.shape second.shape vertex).symm port
      refine ⟨Fin.castAdd second.shape.vertexCount vertex,
        newPort, ?_, ?_⟩
      · change (first.shape.disjointUnion second.shape).pairing
          ((first.shape.disjointUnion second.shape).boundaryFlag
            (Fin.castAdd second.shape.boundaryCount old)) =
          (first.shape.disjointUnion second.shape).portFlag
            (Fin.castAdd second.shape.vertexCount vertex) newPort
        rw [ShapeCode.disjointUnion_boundaryFlag_castAdd,
          ShapeCode.disjointUnion_pairing_castAdd,
          ShapeCode.disjointUnion_portFlag_castAdd]
        simpa [newPort] using
          congrArg (Fin.castAdd second.shape.flagCount) hpair
      · simpa [LabelledCode.disjointUnionDependent, disjointBoundaryColour]
          using hside
  | inr old =>
      have hboundary : boundary =
          Fin.natAdd first.shape.boundaryCount old := by
        calc
          boundary = join (join.symm boundary) := hreconstruct.symm
          _ = join (Sum.inr old) := by rw [hcase]
          _ = _ := rfl
      subst boundary
      rcases hsecond old with ⟨vertex, port, hpair, hside⟩
      let newPort : Fin
          ((first.shape.disjointUnion second.shape).arity
            (Fin.natAdd first.shape.vertexCount vertex)) :=
        Fin.cast
          (ShapeCode.disjointUnion_arity_natAdd
            first.shape second.shape vertex).symm port
      refine ⟨Fin.natAdd first.shape.vertexCount vertex,
        newPort, ?_, ?_⟩
      · change (first.shape.disjointUnion second.shape).pairing
          ((first.shape.disjointUnion second.shape).boundaryFlag
            (Fin.natAdd first.shape.boundaryCount old)) =
          (first.shape.disjointUnion second.shape).portFlag
            (Fin.natAdd first.shape.vertexCount vertex) newPort
        rw [ShapeCode.disjointUnion_boundaryFlag_natAdd,
          ShapeCode.disjointUnion_pairing_natAdd,
          ShapeCode.disjointUnion_portFlag_natAdd]
        simpa [newPort] using
          congrArg (Fin.natAdd first.shape.flagCount) hpair
      · simpa [LabelledCode.disjointUnionDependent, disjointBoundaryColour]
          using hside

end Undec.Core.Holant.Bridge
