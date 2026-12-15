module

public import Undec.Core.Holant.Diagram.RawEncoding

/-!
# Raw diagram disjoint union

This module defines canonical disjoint union directly on unchecked
natural-number half-edge tables. Concatenation order is fixed uniformly:
all flags, vertices, and boundary positions of the first operand precede
those of the second. It also proves the operation's exact structural-size
equations.

Parser preservation, dependent-code correspondence, semantic denotation,
proof-level effectivity, and bit-machine bounds are deliberately separate
audit obligations.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.RawShapeCode

/-- Stable proof-free input format for raw diagram disjoint union. -/
abbrev DisjointUnionInput :=
  RawShapeCode × RawShapeCode

/-- Shift one attachment entry into a disjoint-union table. Vertex tags are
shifted by the vertex offset and boundary tags by the boundary offset. -/
def shiftAttachment (vertexOffset boundaryOffset entry : ℕ) : ℕ :=
  if entry % 2 = 0 then
    entry + 2 * vertexOffset
  else
    entry + 2 * boundaryOffset

/-- Canonical raw-table disjoint union.

The first operand occupies every initial index segment; second-operand flag,
vertex, and boundary indices are shifted into the following segments. -/
def disjointUnion (first second : RawShapeCode) : RawShapeCode where
  flagCount := first.flagCount + second.flagCount
  vertexCount := first.vertexCount + second.vertexCount
  boundaryCount := first.boundaryCount + second.boundaryCount
  attach :=
    first.attach ++
      second.attach.map
        (shiftAttachment first.vertexCount first.boundaryCount)
  pairing :=
    first.pairing ++ second.pairing.map (· + first.flagCount)
  arity := first.arity ++ second.arity
  portFlag :=
    first.portFlag ++
      second.portFlag.map (List.map (· + first.flagCount))
  boundaryFlag :=
    first.boundaryFlag ++
      second.boundaryFlag.map (· + first.flagCount)
  circles := first.circles + second.circles

/-- Unary form of raw disjoint union on its stable external input type. -/
def disjointUnionFromInput
    (input : DisjointUnionInput) :
    RawShapeCode :=
  input.1.disjointUnion input.2

@[simp]
theorem disjointUnionFromInput_apply
    (first second : RawShapeCode) :
    disjointUnionFromInput (first, second) =
      first.disjointUnion second :=
  rfl

@[simp]
theorem disjointUnion_flagCount (first second : RawShapeCode) :
    (first.disjointUnion second).flagCount =
      first.flagCount + second.flagCount :=
  rfl

@[simp]
theorem disjointUnion_vertexCount (first second : RawShapeCode) :
    (first.disjointUnion second).vertexCount =
      first.vertexCount + second.vertexCount :=
  rfl

@[simp]
theorem disjointUnion_boundaryCount (first second : RawShapeCode) :
    (first.disjointUnion second).boundaryCount =
      first.boundaryCount + second.boundaryCount :=
  rfl

@[simp]
theorem disjointUnion_circles (first second : RawShapeCode) :
    (first.disjointUnion second).circles =
      first.circles + second.circles :=
  rfl

/-- Disjoint union introduces no table entries beyond the four scalar
headers shared by the result. -/
theorem disjointUnion_itemCount (first second : RawShapeCode) :
    (first.disjointUnion second).itemCount + 4 =
      first.itemCount + second.itemCount := by
  simp [disjointUnion, itemCount, List.map_append, List.sum_append,
    Function.comp_def]
  rw [show (fun row : List ℕ => row.length) = List.length from rfl]
  omega

/-- Each raw table length is additive under disjoint union. -/
theorem disjointUnion_tableLengths (first second : RawShapeCode) :
    (first.disjointUnion second).attach.length =
        first.attach.length + second.attach.length ∧
      (first.disjointUnion second).pairing.length =
        first.pairing.length + second.pairing.length ∧
      (first.disjointUnion second).arity.length =
        first.arity.length + second.arity.length ∧
      (first.disjointUnion second).portFlag.length =
        first.portFlag.length + second.portFlag.length ∧
      (first.disjointUnion second).boundaryFlag.length =
        first.boundaryFlag.length + second.boundaryFlag.length := by
  simp [disjointUnion]

end Undec.Core.Holant.Diagram.RawShapeCode
