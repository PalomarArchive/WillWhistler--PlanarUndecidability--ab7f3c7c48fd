module

public import Undec.Core.Holant.Bridge.ChallengePaletteRawRecoverySidePorts
public import Undec.Core.Holant.Complexity.Structured.FramedListEnumerate

/-!
# Ranking false-side physical ports

The recovery edge names are ordered by the false-side ports. This module
numbers the supplied false-side frames with a standard TM2 and proves that
the ranks fill the full semantic edge-count range, with no repetitions. The
identification of each rank with `ShapeCode.leftEdgeNumbering` is a further
order-equivalence theorem.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge
open Undec.Core.Holant
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Diagram

/-- Attach consecutive zero-based ranks to the false-side physical frames. -/
def numberedFalsePortFrames
    (code : LabelledCode (fun _ => Bool × ℕ)) :
    List (ℕ × (ℕ × (ℕ × ℕ))) :=
  (orderedSidePhysicalPortFrames false code).mapIdx
    fun edge frame => (edge, frame)

/-- The rank assignment from exact raw-backed labelled-code bytes. -/
noncomputable def numberedFalsePortFramesProgram :
    Program (LabelledCode (fun _ => Bool × ℕ))
      (List (ℕ × (ℕ × (ℕ × ℕ))))
      closedLabelledRawBackedBitEncoding
      (listBitEncoding (prodBitEncoding natBitEncoding
        (prodBitEncoding natBitEncoding
          (prodBitEncoding natBitEncoding natBitEncoding)))) :=
  ((enumerateFramedList (prodBitEncoding natBitEncoding
      (prodBitEncoding natBitEncoding natBitEncoding))).comp
    (sidePortFramesCodeProgram false)).transport
      numberedFalsePortFrames
      (fun code => by
        exact enumerateFramedList_run _ _)

@[simp] theorem numberedFalsePortFramesProgram_run
    (code : LabelledCode (fun _ => Bool × ℕ)) :
    numberedFalsePortFramesProgram.run code =
      numberedFalsePortFrames code := rfl

/-- Every ranked entry is the frame at precisely that physical list index. -/
theorem numberedFalsePortFrames_mem_iff
    (code : LabelledCode (fun _ => Bool × ℕ))
    (entry : ℕ × (ℕ × (ℕ × ℕ))) :
    entry ∈ numberedFalsePortFrames code ↔
      ∃ index : Fin (orderedSidePhysicalPortFrames false code).length,
        entry = (index.val,
          (orderedSidePhysicalPortFrames false code).get index) := by
  simp only [numberedFalsePortFrames, List.mapIdx_eq_ofFn,
    List.mem_ofFn]
  constructor
  · rintro ⟨index, h⟩
    exact ⟨index, h.symm⟩
  · rintro ⟨index, h⟩
    exact ⟨index, h.symm⟩

/-- Side-frame counts are the arity sums over vertices of that side. -/
theorem orderedSidePhysicalPortFrames_length_sum (side : Bool)
    (code : LabelledCode (fun _ => Bool × ℕ)) :
    (orderedSidePhysicalPortFrames side code).length =
      ∑ vertex : Fin code.shape.vertexCount,
        if labelledVertexSide code vertex = side then
          code.shape.arity vertex else 0 := by
  simp [orderedSidePhysicalPortFrames, sidePhysicalPortFrames_eq_filter,
    orderedPhysicalPortFrames_eq_ofFn, List.filter_flatten,
    List.length_flatten, List.map_ofFn, labelledVertexSide]
  rw [← Fin.sum_ofFn]
  congr 1
  apply List.ofFn_inj.mpr
  funext vertex
  dsimp only [Function.comp_apply]
  let row : List (ℕ × (ℕ × ℕ)) :=
    List.ofFn fun port : Fin (code.shape.arity vertex) =>
      (vertex.val, (port.val, (code.shape.portFlag vertex port).val))
  let tag (frame : ℕ × (ℕ × ℕ)) : Bool :=
    ((if h : frame.1 < code.shape.vertexCount then
        some (code.signatureCode ⟨frame.1, h⟩)
      else none).getD (false, 0)).1
  change (row.filter fun frame => tag frame == side).length =
    if (code.signatureCode vertex).1 = side then
      code.shape.arity vertex else 0
  have hpred : ∀ frame ∈ row,
      (tag frame == side) = ((code.signatureCode vertex).1 == side) := by
    intro frame hframe
    obtain ⟨port, rfl⟩ := List.mem_ofFn.mp hframe
    simp [tag]
  rw [List.filter_congr hpred]
  by_cases hside : (code.signatureCode vertex).1 = side
  · simp [hside, row]
  · simp [hside]

/-- The false-side list has exactly one entry per semantic edge name. -/
theorem orderedFalsePortFrames_length_edgeCount
    (code : LabelledCode (fun _ => Bool × ℕ)) :
    (orderedSidePhysicalPortFrames false code).length =
      code.shape.bipartiteEdgeCount (labelledVertexSide code) := by
  rw [orderedSidePhysicalPortFrames_length_sum]
  simp only [ShapeCode.bipartiteEdgeCount, ShapeCode.SidePort,
    Fintype.card_sigma, Fintype.card_fin]
  rw [← Finset.sum_filter]
  rw [← Finset.sum_subtype_eq_sum_filter
    (s := Finset.univ)
    (p := fun vertex : Fin code.shape.vertexCount =>
      labelledVertexSide code vertex = false)
    (f := code.shape.arity)]
  simp

/-- Every generated rank is below the semantic edge count. -/
theorem numberedFalsePortFrames_rank_lt_edgeCount
    (code : LabelledCode (fun _ => Bool × ℕ))
    (entry : ℕ × (ℕ × (ℕ × ℕ)))
    (hentry : entry ∈ numberedFalsePortFrames code) :
    entry.1 <
      code.shape.bipartiteEdgeCount (labelledVertexSide code) := by
  obtain ⟨index, rfl⟩ :=
    (numberedFalsePortFrames_mem_iff code entry).mp hentry
  rw [← orderedFalsePortFrames_length_edgeCount code]
  exact index.isLt

/-- The ranked list length is the edge count, including the empty case. -/
theorem numberedFalsePortFrames_length
    (code : LabelledCode (fun _ => Bool × ℕ)) :
    (numberedFalsePortFrames code).length =
      code.shape.bipartiteEdgeCount (labelledVertexSide code) := by
  simp [numberedFalsePortFrames,
    orderedFalsePortFrames_length_edgeCount]

/-- Ranks occur in strictly increasing order. -/
theorem numberedFalsePortFrames_sorted
    (code : LabelledCode (fun _ => Bool × ℕ)) :
    (numberedFalsePortFrames code).Pairwise
      (fun first second => first.1 < second.1) := by
  rw [numberedFalsePortFrames, List.mapIdx_eq_ofFn]
  rw [List.pairwise_ofFn]
  intro first second hlt
  exact hlt

/-- No ranked frame appears twice. -/
theorem numberedFalsePortFrames_nodup
    (code : LabelledCode (fun _ => Bool × ℕ)) :
    (numberedFalsePortFrames code).Nodup := by
  rw [numberedFalsePortFrames, List.mapIdx_eq_ofFn]
  apply List.nodup_ofFn_ofInjective
  intro first second heq
  apply Fin.ext
  exact congrArg Prod.fst heq

theorem numberedFalsePortFrames_polytime :
    PolytimeComputable closedLabelledRawBackedBitEncoding
      (listBitEncoding (prodBitEncoding natBitEncoding
        (prodBitEncoding natBitEncoding
          (prodBitEncoding natBitEncoding natBitEncoding))))
      numberedFalsePortFrames :=
  numberedFalsePortFramesProgram.polytime

theorem numberedFalsePortFrames_polynomialOutputSize :
    PolynomialOutputSize closedLabelledRawBackedBitEncoding
      (listBitEncoding (prodBitEncoding natBitEncoding
        (prodBitEncoding natBitEncoding
          (prodBitEncoding natBitEncoding natBitEncoding))))
      numberedFalsePortFrames :=
  numberedFalsePortFramesProgram.outputSize

end Undec.Core.Holant.Bridge
