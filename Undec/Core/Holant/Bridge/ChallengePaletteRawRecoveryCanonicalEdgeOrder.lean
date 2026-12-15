module

public import Undec.Core.Holant.Bridge.ChallengePaletteRawRecoveryPortOrder

/-!
# Exact agreement of frame ranks with canonical edge names

Membership of a physical frame reconstructs a typed side port. The frame
list is in lexicographic vertex/port order, and its false-side length is the
semantic edge count. Thus its rank-to-port map is the unique increasing map
from `Fin edgeCount` to the finite ordered side-port type. This identifies
every generated rank with `ShapeCode.leftEdgeNumbering`.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge
open Undec.Core.Holant.Diagram

/-- Erase type-level bounds from a side-tagged port, retaining its flag. -/
def sidePortFrame (side : Bool)
    (code : LabelledCode (fun _ => Bool × ℕ))
    (position : code.shape.SidePort (labelledVertexSide code) side) :
    ℕ × (ℕ × ℕ) :=
  (position.1.val.val, (position.2.val,
    (code.shape.portFlag position.1.val position.2).val))

/-- Every typed side port appears among the filtered physical frames. -/
theorem sidePortFrame_mem (side : Bool)
    (code : LabelledCode (fun _ => Bool × ℕ))
    (position : code.shape.SidePort (labelledVertexSide code) side) :
    sidePortFrame side code position ∈
      orderedSidePhysicalPortFrames side code := by
  rw [orderedSidePhysicalPortFrames_mem_iff]
  exact ⟨position.1.val, position.2, rfl, position.1.property⟩

/-- Every filtered physical frame comes from a typed side port. -/
theorem frame_exists_sidePort (side : Bool)
    (code : LabelledCode (fun _ => Bool × ℕ))
    (frame : ℕ × (ℕ × ℕ))
    (hframe : frame ∈ orderedSidePhysicalPortFrames side code) :
    ∃ position : code.shape.SidePort (labelledVertexSide code) side,
      sidePortFrame side code position = frame := by
  obtain ⟨vertex, port, rfl, hside⟩ :=
    (orderedSidePhysicalPortFrames_mem_iff side code frame).mp hframe
  exact ⟨⟨⟨vertex, hside⟩, port⟩, rfl⟩

/-- Recover a typed port from a proved frame-membership fact. -/
noncomputable def sidePortOfFrame (side : Bool)
    (code : LabelledCode (fun _ => Bool × ℕ))
    (frame : ℕ × (ℕ × ℕ))
    (hframe : frame ∈ orderedSidePhysicalPortFrames side code) :
    code.shape.SidePort (labelledVertexSide code) side :=
  Classical.choose (frame_exists_sidePort side code frame hframe)

/-- The recovered port has exactly the original frame coordinates. -/
theorem sidePortOfFrame_spec (side : Bool)
    (code : LabelledCode (fun _ => Bool × ℕ))
    (frame : ℕ × (ℕ × ℕ))
    (hframe : frame ∈ orderedSidePhysicalPortFrames side code) :
    sidePortFrame side code (sidePortOfFrame side code frame hframe) =
      frame :=
  Classical.choose_spec (frame_exists_sidePort side code frame hframe)

/-- Typed side port at a physical frame rank. -/
noncomputable def sidePortAtRank (side : Bool)
    (code : LabelledCode (fun _ => Bool × ℕ))
    (index : Fin (orderedSidePhysicalPortFrames side code).length) :
    code.shape.SidePort (labelledVertexSide code) side :=
  sidePortOfFrame side code
    ((orderedSidePhysicalPortFrames side code).get index)
    (List.get_mem _ index)

/-- Its erased frame is the entry at that rank. -/
theorem sidePortAtRank_frame (side : Bool)
    (code : LabelledCode (fun _ => Bool × ℕ))
    (index : Fin (orderedSidePhysicalPortFrames side code).length) :
    sidePortFrame side code (sidePortAtRank side code index) =
      (orderedSidePhysicalPortFrames side code).get index :=
  sidePortOfFrame_spec side code _ _

private theorem sidePortFrame_less_lex (side : Bool)
    (code : LabelledCode (fun _ => Bool × ℕ))
    (first second : code.shape.SidePort (labelledVertexSide code) side)
    (hlt : frameKeyLess (sidePortFrame side code first)
      (sidePortFrame side code second)) :
    toLex first < toLex second := by
  rcases first with ⟨⟨firstVertex, hfirst⟩, firstPort⟩
  rcases second with ⟨⟨secondVertex, hsecond⟩, secondPort⟩
  rcases hlt with hvertex | ⟨hvertex, hport⟩
  · exact Sigma.Lex.lt_def.mpr (Or.inl hvertex)
  · have hv : firstVertex = secondVertex := Fin.ext hvertex
    subst secondVertex
    apply Sigma.Lex.lt_def.mpr
    right
    refine ⟨Subtype.ext rfl, ?_⟩
    exact hport

/-- Vertex and port coordinates uniquely identify a typed side port. -/
theorem sidePortFrame_injective (side : Bool)
    (code : LabelledCode (fun _ => Bool × ℕ)) :
    Function.Injective (sidePortFrame side code) := by
  rintro ⟨⟨firstVertex, hfirst⟩, firstPort⟩
    ⟨⟨secondVertex, hsecond⟩, secondPort⟩ heq
  have hvertex : firstVertex = secondVertex := by
    apply Fin.ext
    exact congrArg Prod.fst heq
  subst secondVertex
  have hport : firstPort = secondPort := by
    apply Fin.ext
    exact congrArg (fun frame : ℕ × (ℕ × ℕ) => frame.2.1) heq
  subst secondPort
  rfl

/-- Every typed side port occurs at some rank. -/
theorem sidePortAtRank_surjective (side : Bool)
    (code : LabelledCode (fun _ => Bool × ℕ)) :
    Function.Surjective (sidePortAtRank side code) := by
  intro position
  have hmem := sidePortFrame_mem side code position
  obtain ⟨index, hindex⟩ := List.mem_iff_get.mp hmem
  refine ⟨index, ?_⟩
  apply sidePortFrame_injective side code
  rw [sidePortAtRank_frame]
  exact hindex

/-- Rank order is the lexicographic order of typed side ports. -/
theorem sidePortAtRank_strictMono (side : Bool)
    (code : LabelledCode (fun _ => Bool × ℕ)) :
    StrictMono (fun index : Fin (orderedSidePhysicalPortFrames side code).length =>
      toLex (sidePortAtRank side code index)) := by
  intro first second hlt
  have hframes :=
    (orderedSidePhysicalPortFrames_sorted side code).rel_get_of_lt hlt
  rw [← sidePortAtRank_frame side code first,
    ← sidePortAtRank_frame side code second] at hframes
  exact sidePortFrame_less_lex side code _ _ hframes

/-- View the false-side rank map at the semantic edge-count type. -/
noncomputable def falseSidePortAtEdge
    (code : LabelledCode (fun _ => Bool × ℕ)) :
    Fin (code.shape.bipartiteEdgeCount (labelledVertexSide code)) →
      Lex (code.shape.SidePort (labelledVertexSide code) false) :=
  fun edge => toLex (sidePortAtRank false code
    (Fin.cast (orderedFalsePortFrames_length_edgeCount code).symm edge))

/-- The edge-count-indexed map is strictly increasing. -/
theorem falseSidePortAtEdge_strictMono
    (code : LabelledCode (fun _ => Bool × ℕ)) :
    StrictMono (falseSidePortAtEdge code) := by
  intro first second hlt
  exact sidePortAtRank_strictMono false code
    (show Fin.cast (orderedFalsePortFrames_length_edgeCount code).symm first <
      Fin.cast (orderedFalsePortFrames_length_edgeCount code).symm second
      from hlt)

/-- Uniqueness of the increasing finite-order enumeration identifies the
rank map with the canonical order embedding. -/
theorem falseSidePortAtEdge_eq_orderEmb
    (code : LabelledCode (fun _ => Bool × ℕ)) :
    falseSidePortAtEdge code =
      (Finset.univ : Finset
        (Lex (code.shape.SidePort (labelledVertexSide code) false))).orderEmbOfFin
        (by simp [ShapeCode.bipartiteEdgeCount]) := by
  exact Finset.orderEmbOfFin_unique
    (by simp [ShapeCode.bipartiteEdgeCount])
    (by simp)
    (falseSidePortAtEdge_strictMono code)

/-- The typed port at edge rank is the inverse of semantic numbering. -/
theorem falseSidePortAtEdge_eq_leftEdgeNumbering
    (code : LabelledCode (fun _ => Bool × ℕ))
    (edge : Fin (code.shape.bipartiteEdgeCount (labelledVertexSide code))) :
    ofLex (falseSidePortAtEdge code edge) =
      (code.shape.leftEdgeNumbering (labelledVertexSide code)).symm edge := by
  rw [falseSidePortAtEdge_eq_orderEmb]
  rfl

/-- Every machine-generated false-side rank is exactly the edge name used
by `recoverClosedRawCode`. -/
theorem leftEdgeNumbering_sidePortAtRank
    (code : LabelledCode (fun _ => Bool × ℕ))
    (index : Fin (orderedSidePhysicalPortFrames false code).length) :
    (code.shape.leftEdgeNumbering (labelledVertexSide code))
        (sidePortAtRank false code index) =
      Fin.cast (orderedFalsePortFrames_length_edgeCount code) index := by
  let edge := Fin.cast (orderedFalsePortFrames_length_edgeCount code) index
  have heq := falseSidePortAtEdge_eq_leftEdgeNumbering code edge
  change sidePortAtRank false code
    (Fin.cast (orderedFalsePortFrames_length_edgeCount code).symm edge) =
      (code.shape.leftEdgeNumbering (labelledVertexSide code)).symm edge at heq
  have hcast : Fin.cast
      (orderedFalsePortFrames_length_edgeCount code).symm edge = index := by
    simp [edge]
  rw [hcast] at heq
  rw [heq]
  simp [edge]

end Undec.Core.Holant.Bridge
