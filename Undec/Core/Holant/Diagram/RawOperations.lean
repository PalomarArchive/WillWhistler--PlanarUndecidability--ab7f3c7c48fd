module

public import Undec.Core.Holant.Diagram.CodeOperations
public import Undec.Core.Holant.Diagram.Parse
public import Undec.Core.Holant.Diagram.RawDisjoint

/-!
# Raw disjoint-union correctness

`Undec.Core.Holant.Diagram.RawDisjoint` defines canonical natural-number-table disjoint
union and fixes its concatenation order. This module proves that the raw
operation is exactly the serialisation of dependent `ShapeCode` disjoint
union and preserves both parser validation stages.

The semantic disjoint-union theorem is proved for `HalfEdge` in
`Undec.Core.Holant.Diagram.Disjoint`; proof-level effectivity is proved in
`Undec.Core.Holant.Diagram.Computability`. Tensor denotation and bit-machine complexity
remain separate bridges.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.RawShapeCode

/-- Initial-segment inclusions do not change the numeric attachment code. -/
@[simp]
theorem attachmentCode_map_castAdd
    {firstVertices secondVertices firstBoundary secondBoundary : ℕ}
    (attachment :
      Fin firstVertices ⊕ Fin firstBoundary) :
    attachmentCode
        (attachment.map
          (Fin.castAdd secondVertices)
          (Fin.castAdd secondBoundary)) =
      attachmentCode attachment := by
  cases attachment <;> rfl

/-- Following-segment inclusions apply exactly the raw vertex/boundary
offset operation to the numeric attachment code. -/
@[simp]
theorem attachmentCode_map_natAdd
    {firstVertices secondVertices firstBoundary secondBoundary : ℕ}
    (attachment :
      Fin secondVertices ⊕ Fin secondBoundary) :
    attachmentCode
        (attachment.map
          (Fin.natAdd firstVertices)
          (Fin.natAdd firstBoundary)) =
      shiftAttachment firstVertices firstBoundary
        (attachmentCode attachment) := by
  cases attachment <;>
    simp [attachmentCode, shiftAttachment] <;>
    omega

private theorem ofFn_addCases {α : Type*} {left right : ℕ}
    (first : Fin left → α) (second : Fin right → α) :
    List.ofFn (Fin.addCases first second) =
      List.ofFn first ++ List.ofFn second := by
  simpa [Fin.append] using
    (List.ofFn_fin_append first second)

/-- Serialisation commutes exactly with canonical typed disjoint union.

This is an equality of external raw tables, not merely an equality after
parsing or denotation.  It is therefore suitable for auditing the concrete
syntax emitted by later reduction constructors. -/
theorem ofShapeCode_disjointUnion
    (first second : ShapeCode) :
    ofShapeCode (first.disjointUnion second) =
      (ofShapeCode first).disjointUnion (ofShapeCode second) := by
  unfold ofShapeCode disjointUnion
  simp only [ShapeCode.disjointUnion_flagCount,
    ShapeCode.disjointUnion_vertexCount,
    ShapeCode.disjointUnion_boundaryCount]
  congr 1
  · rw [ofFn_addCases, List.map_append]
    simp [List.map_ofFn,
      Function.comp_def]
  · rw [ofFn_addCases, List.map_append]
    simp [List.map_ofFn,
      Function.comp_def, Nat.add_comm]
  · exact ofFn_addCases first.arity second.arity
  · rw [Encoding.Table.ofFn_addSegments]
    apply congrArg₂ (· ++ ·)
    · congr 1
      funext vertex
      exact
        ShapeCode.disjointUnion_portFlag_left_row
          first second vertex
    · rw [List.map_ofFn]
      congr 1
      funext vertex
      exact
        ShapeCode.disjointUnion_portFlag_right_row
          first second vertex
  · rw [ofFn_addCases, List.map_append]
    simp [List.map_ofFn,
      Function.comp_def, Nat.add_comm]

/-- First-stage-valid raw tables remain first-stage valid under disjoint
union.  The proof factors through the exact typed/raw equivalence, so no
second implementation of the table side conditions is hidden here. -/
theorem disjointUnion_tablesWellSized
    (first second : RawShapeCode)
    (hfirst : first.TablesWellSized)
    (hsecond : second.TablesWellSized) :
    (first.disjointUnion second).TablesWellSized := by
  rw [← first.ofShapeCode_toShapeCode hfirst,
    ← second.ofShapeCode_toShapeCode hsecond,
    ← ofShapeCode_disjointUnion]
  exact
    ofShapeCode_tablesWellSized
      ((first.toShapeCode hfirst).disjointUnion
        (second.toShapeCode hsecond))

/-- First-stage conversion commutes with disjoint union.  The result is
independent of the particular proof of the union's table bounds. -/
theorem toShapeCode_disjointUnion
    (first second : RawShapeCode)
    (hfirst : first.TablesWellSized)
    (hsecond : second.TablesWellSized)
    (hunion :
      (first.disjointUnion second).TablesWellSized) :
    (first.disjointUnion second).toShapeCode hunion =
      (first.toShapeCode hfirst).disjointUnion
        (second.toShapeCode hsecond) := by
  have hserialise :
      ofShapeCode
          ((first.toShapeCode hfirst).disjointUnion
            (second.toShapeCode hsecond)) =
        first.disjointUnion second := by
    rw [ofShapeCode_disjointUnion,
      first.ofShapeCode_toShapeCode hfirst,
      second.ofShapeCode_toShapeCode hsecond]
  let hcanonical :=
    ofShapeCode_tablesWellSized
      ((first.toShapeCode hfirst).disjointUnion
        (second.toShapeCode hsecond))
  calc
    (first.disjointUnion second).toShapeCode hunion =
        (ofShapeCode
            ((first.toShapeCode hfirst).disjointUnion
              (second.toShapeCode hsecond))).toShapeCode
          hcanonical :=
      toShapeCode_congr hserialise.symm hunion hcanonical
    _ =
        (first.toShapeCode hfirst).disjointUnion
          (second.toShapeCode hsecond) :=
      toShapeCode_ofShapeCode _ _

/-- Full dependent well-formedness is preserved by the raw disjoint-union
constructor. -/
theorem toShapeCode_disjointUnion_wellFormed
    (first second : RawShapeCode)
    (hfirst : first.TablesWellSized)
    (hsecond : second.TablesWellSized)
    (hfirstWellFormed :
      (first.toShapeCode hfirst).WellFormed)
    (hsecondWellFormed :
      (second.toShapeCode hsecond).WellFormed)
    (hunion :
      (first.disjointUnion second).TablesWellSized) :
    ((first.disjointUnion second).toShapeCode hunion).WellFormed := by
  rw [toShapeCode_disjointUnion first second hfirst hsecond hunion]
  exact
    ShapeCode.disjointUnion_wellFormed
      hfirstWellFormed hsecondWellFormed

/-- Successfully parsed raw shapes compose to another successfully parsed
raw shape. -/
theorem parse_disjointUnion_isSome
    (first second : RawShapeCode)
    (hfirst : first.parse.isSome)
    (hsecond : second.parse.isSome) :
    (first.disjointUnion second).parse.isSome := by
  rw [parse_isSome_iff] at hfirst hsecond ⊢
  rcases hfirst with ⟨hfirstSize, hfirstWellFormed⟩
  rcases hsecond with ⟨hsecondSize, hsecondWellFormed⟩
  let hunion :=
    disjointUnion_tablesWellSized first second
      hfirstSize hsecondSize
  exact
    ⟨hunion,
      toShapeCode_disjointUnion_wellFormed
        first second hfirstSize hsecondSize
          hfirstWellFormed hsecondWellFormed hunion⟩

end Undec.Core.Holant.Diagram.RawShapeCode
