module

public import Undec.Core.Holant.Problem.PlanarPottsOpenShapeVertexColours
public import Undec.Core.Holant.Diagram.CodePairingWireEnumeration

/-!
# Vertex-colour coordinates for a closed ordered shape

Every vertex has an actual port. A proper colouring of the canonical
closed map is therefore uniquely determined by one colour per vertex.
The remaining condition is exactly the inequality at every physical
paired edge. This change of coordinates has factor one and will be
used to split a clause substitution into surviving host and inserted
cell vertex blocks.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open Undec.Core.Holant.Diagram

/-- Read the colour of the attached internal vertex. The impossible
boundary branch is discharged by the closed-shape certificate. -/
def closedShapeAttachedColour
    (code : ShapeCode) (hclosed : code.boundaryCount = 0)
    (vertexColour : Fin code.vertexCount → Fin 3)
    (flag : Fin code.flagCount) : Fin 3 :=
  (code.attach flag).elim vertexColour
    (fun boundary => Fin.elim0 (Fin.cast hclosed boundary))

/-- Every actual pairing edge joins differently coloured vertices. -/
def ClosedShapeVertexEdgesProper
    (code : ShapeCode) (hclosed : code.boundaryCount = 0)
    (vertexColour : Fin code.vertexCount → Fin 3) : Prop :=
  ∀ flag : Fin code.flagCount,
    closedShapeAttachedColour code hclosed vertexColour
      (code.pairing flag) ≠
    closedShapeAttachedColour code hclosed vertexColour flag

/-- Positive vertex arities provide a port at every vertex. -/
theorem closedShape_nonempty
    (code : ShapeCode)
    (hpositive : ∀ vertex : Fin code.vertexCount,
      0 < code.arity vertex) :
    ∀ vertex : Fin code.vertexCount,
      Nonempty (Fin (code.arity vertex)) := by
  intro vertex
  exact ⟨⟨0, hpositive vertex⟩⟩

@[simp] theorem closedShapeAttachedColour_port
    (code : ShapeCode) (hwell : code.WellFormed)
    (hclosed : code.boundaryCount = 0)
    (vertexColour : Fin code.vertexCount → Fin 3)
    (vertex : Fin code.vertexCount)
    (port : Fin (code.arity vertex)) :
    closedShapeAttachedColour code hclosed vertexColour
      (code.portFlag vertex port) = vertexColour vertex := by
  simp [closedShapeAttachedColour, hwell.attach_portFlag]

/-- One actual paired edge gives exactly the inequality between its
two internal vertex colours. -/
theorem ClosedShapeVertexEdgesProper.port_ne
    (code : ShapeCode) (hwell : code.WellFormed)
    (hclosed : code.boundaryCount = 0)
    (vertexColour : Fin code.vertexCount → Fin 3)
    (hproper : ClosedShapeVertexEdgesProper
      code hclosed vertexColour)
    (first second : Fin code.vertexCount)
    (firstPort : Fin (code.arity first))
    (secondPort : Fin (code.arity second))
    (hpair : code.pairing (code.portFlag first firstPort) =
      code.portFlag second secondPort) :
    vertexColour second ≠ vertexColour first := by
  have hedge := hproper (code.portFlag first firstPort)
  rw [hpair, closedShapeAttachedColour_port code hwell,
    closedShapeAttachedColour_port code hwell] at hedge
  exact hedge

/-- In a closed well-formed shape, testing every physical vertex-port
edge is equivalent to testing every flag of the pairing table. -/
theorem ClosedShapeVertexEdgesProper.iff_port_ne
    (code : ShapeCode) (hwell : code.WellFormed)
    (hclosed : code.boundaryCount = 0)
    (vertexColour : Fin code.vertexCount → Fin 3) :
    ClosedShapeVertexEdgesProper code hclosed vertexColour ↔
      ∀ (first second : Fin code.vertexCount)
        (firstPort : Fin (code.arity first))
        (secondPort : Fin (code.arity second)),
        code.pairing (code.portFlag first firstPort) =
          code.portFlag second secondPort →
        vertexColour second ≠ vertexColour first := by
  constructor
  · intro hproper first second firstPort secondPort hpair
    exact hproper.port_ne code hwell hclosed vertexColour
      first second firstPort secondPort hpair
  · intro hports flag
    obtain ⟨first, firstPort, hfirst⟩ :=
      code.closed_flag_is_port hwell hclosed flag
    obtain ⟨second, secondPort, hsecond⟩ :=
      code.closed_flag_is_port hwell hclosed (code.pairing flag)
    have hpair : code.pairing (code.portFlag first firstPort) =
        code.portFlag second secondPort := by
      rw [hfirst, hsecond]
    have hne := hports first second firstPort secondPort hpair
    rw [← hfirst, hpair]
    simpa only [closedShapeAttachedColour_port code hwell] using hne

private theorem closedShapeAttachedColour_proper_iff
    (code : ShapeCode) (hwell : code.WellFormed)
    (hclosed : code.boundaryCount = 0)
    (vertexColour : Fin code.vertexCount → Fin 3) :
    ProperThreeColouring (canonicalMap code hwell)
      (closedShapeAttachedColour code hclosed vertexColour) ↔
    ClosedShapeVertexEdgesProper code hclosed vertexColour := by
  rw [properThreeColouring_canonicalMap_iff_openShape]
  constructor
  · exact fun h => h.1.2
  · intro hedges
    refine ⟨⟨?_, hedges⟩, ?_⟩
    · intro vertex port
      simp [closedShapeAttachedColour_port code hwell]
    · intro boundary
      exact (Fin.elim0 (Fin.cast hclosed boundary))

/-- The actual closed-map proper-colouring set and the vertex-edge
constraint set are exactly equivalent, with no multiplicity. -/
noncomputable def closedShapeProperVertexColouringEquiv
    (code : ShapeCode) (hwell : code.WellFormed)
    (hclosed : code.boundaryCount = 0)
    (hpositive : ∀ vertex : Fin code.vertexCount,
      0 < code.arity vertex) :
    {colour : Fin code.flagCount → Fin 3 //
      ProperThreeColouring (canonicalMap code hwell) colour} ≃
    {vertexColour : Fin code.vertexCount → Fin 3 //
      ClosedShapeVertexEdgesProper code hclosed vertexColour} where
  toFun colour := by
    let hproper :=
      (properThreeColouring_canonicalMap_iff_openShape
        code hwell colour.1).mp colour.2
    have hnonempty : ∀ vertex : Fin code.vertexCount,
        Nonempty (Fin (code.arity vertex)) :=
      closedShape_nonempty code hpositive
    let vertexColour :=
      openShapeVertexColour code hnonempty colour.1
    refine ⟨vertexColour, ?_⟩
    intro flag
    have hfirst :=
      openShapeProperThreeColouring_flag_eq_attachmentColour
        code hwell hnonempty
        colour.1 hproper.1 flag
    have hsecond :=
      openShapeProperThreeColouring_flag_eq_attachmentColour
        code hwell hnonempty
        colour.1 hproper.1 (code.pairing flag)
    have hboundary :
        (fun boundary : Fin code.boundaryCount =>
          colour.1 (code.boundaryFlag boundary)) =
        (fun boundary =>
          Fin.elim0 (Fin.cast hclosed boundary)) := by
      funext boundary
      exact (Fin.elim0 (Fin.cast hclosed boundary))
    rw [hboundary] at hfirst hsecond
    change colour.1 flag =
      closedShapeAttachedColour code hclosed vertexColour flag at hfirst
    change colour.1 (code.pairing flag) =
      closedShapeAttachedColour code hclosed vertexColour
        (code.pairing flag) at hsecond
    rw [← hfirst, ← hsecond]
    exact colour.2.2 flag
  invFun vertexColour :=
    ⟨closedShapeAttachedColour code hclosed vertexColour.1, by
      exact (closedShapeAttachedColour_proper_iff code hwell
        hclosed vertexColour.1).mpr vertexColour.2⟩
  left_inv colour := by
    apply Subtype.ext
    funext flag
    have hproper :=
      ((properThreeColouring_canonicalMap_iff_openShape
        code hwell colour.1).mp colour.2).1
    have hflag :=
      openShapeProperThreeColouring_flag_eq_attachmentColour
        code hwell (closedShape_nonempty code hpositive)
        colour.1 hproper flag
    have hboundary :
        (fun boundary : Fin code.boundaryCount =>
          colour.1 (code.boundaryFlag boundary)) =
        (fun boundary =>
          Fin.elim0 (Fin.cast hclosed boundary)) := by
      funext boundary
      exact (Fin.elim0 (Fin.cast hclosed boundary))
    simpa [closedShapeAttachedColour, hboundary] using hflag.symm
  right_inv vertexColour := by
    apply Subtype.ext
    exact openShapeVertexColour_attachmentColour_eq
      code hwell (closedShape_nonempty code hpositive)
      vertexColour.1
      (fun boundary => Fin.elim0 (Fin.cast hclosed boundary))

/-- The vertex table has exactly the original number of proper
colourings, including all colour permutations. -/
theorem closedShapeProperVertexColouring_card
    (code : ShapeCode) (hwell : code.WellFormed)
    (hclosed : code.boundaryCount = 0)
    (hpositive : ∀ vertex : Fin code.vertexCount,
      0 < code.arity vertex) :
    Nat.card {colour : Fin code.flagCount → Fin 3 //
      ProperThreeColouring (canonicalMap code hwell) colour} =
    Nat.card {vertexColour : Fin code.vertexCount → Fin 3 //
      ClosedShapeVertexEdgesProper code hclosed vertexColour} :=
  Nat.card_congr
    (closedShapeProperVertexColouringEquiv
      code hwell hclosed hpositive)

end Undec.Core.Holant.Problem
