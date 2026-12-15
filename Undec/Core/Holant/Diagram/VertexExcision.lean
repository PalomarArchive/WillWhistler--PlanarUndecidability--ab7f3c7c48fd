module

public import Undec.Core.Holant.Diagram.HalfEdge

/-!
# Ordered semantic vertex excision

Excising one internal tensor vertex leaves every edge and flag in place,
removes only that vertex from the vertex carrier, and turns its ordered
tensor ports into new boundary positions.

The construction is deliberately factored in two:

1. `exciseVertexByFlag` uses the subtype of flags attached to the removed
   vertex as its new boundary.  This structural operation does not bury a
   choice of port inverse in the attachment map.
2. `exciseVertex` relabels that boundary through the canonical equivalence
   with `Fin (diagram.arity removed)`.

Thus the public cut interface is definitionally ordered by the original
signature ports, while the small use of finite classical choice is isolated
in one explicit equivalence.  Effective finite-code excision and its bit cost
belong to later, separate modules.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.HalfEdge

universe u

variable {R : Type u} {domainCardinality : ℕ}
variable {Boundary : Type} [Fintype Boundary] [DecidableEq Boundary]

/-- Internal vertices surviving the removal of one named vertex. -/
abbrev SurvivingVertex
    (diagram : HalfEdge R domainCardinality Boundary)
    (removed : diagram.Vertex) :=
  {vertex : diagram.Vertex // vertex ≠ removed}

/-- Flags occupying ports of one named internal vertex. -/
abbrev VertexPortFlag
    (diagram : HalfEdge R domainCardinality Boundary)
    (vertex : diagram.Vertex) :=
  {flag : diagram.Flag //
    diagram.attach flag = Sum.inl vertex}

/-- The cut-flag subtype is finite because the ambient flag carrier is
finite.  This instance avoids making vertex equality part of the semantic
diagram structure. -/
noncomputable instance instFintypeVertexPortFlag
    (diagram : HalfEdge R domainCardinality Boundary)
    (vertex : diagram.Vertex) :
    Fintype (VertexPortFlag diagram vertex) :=
  Fintype.ofFinite _

/-- Split the old vertex carrier into the removed point and the surviving
vertex subtype.  This is the carrier decomposition used by the evaluation
proof, stated independently of any coefficient algebra. -/
noncomputable def removedVertexSumEquiv
    (diagram : HalfEdge R domainCardinality Boundary)
    (removed : diagram.Vertex) :
    diagram.Vertex ≃
      Unit ⊕ SurvivingVertex diagram removed := by
  classical
  exact
    { toFun := fun vertex =>
        if h : vertex = removed then
          Sum.inl ()
        else
          Sum.inr ⟨vertex, h⟩
      invFun := fun
        | Sum.inl _ => removed
        | Sum.inr vertex => vertex.val
      left_inv := fun vertex => by
        by_cases h : vertex = removed
        · subst vertex
          simp
        · simp [h]
      right_inv := fun value => by
        cases value with
        | inl point =>
            cases point
            simp
        | inr vertex =>
            simp [vertex.prop] }

@[simp]
theorem removedVertexSumEquiv_symm_inl
    (diagram : HalfEdge R domainCardinality Boundary)
    (removed : diagram.Vertex) :
    (diagram.removedVertexSumEquiv removed).symm
        (Sum.inl ()) =
      removed :=
  rfl

@[simp]
theorem removedVertexSumEquiv_symm_inr
    (diagram : HalfEdge R domainCardinality Boundary)
    (removed : diagram.Vertex)
    (vertex : SurvivingVertex diagram removed) :
    (diagram.removedVertexSumEquiv removed).symm
        (Sum.inr vertex) =
      vertex.val :=
  rfl

/-- Ordered ports are canonically equivalent to the flags attached to their
vertex.  Injectivity and completeness are exactly the two shape axioms used
by this equivalence. -/
noncomputable def portFlagEquiv
    (diagram : HalfEdge R domainCardinality Boundary)
    (vertex : diagram.Vertex) :
    Fin (diagram.arity vertex) ≃
      VertexPortFlag diagram vertex :=
  Equiv.ofBijective
    (fun port =>
      ⟨diagram.portFlag vertex port,
        diagram.attach_portFlag vertex port⟩)
    ⟨fun first second heq =>
        diagram.portFlag_injective vertex
          (congrArg Subtype.val heq),
      fun flag => by
        obtain ⟨port, hport⟩ :=
          diagram.portFlag_complete vertex flag.val flag.prop
        exact ⟨port, Subtype.ext hport⟩⟩

@[simp]
theorem portFlagEquiv_apply_val
    (diagram : HalfEdge R domainCardinality Boundary)
    (vertex : diagram.Vertex)
    (port : Fin (diagram.arity vertex)) :
    (diagram.portFlagEquiv vertex port).val =
      diagram.portFlag vertex port :=
  rfl

/-- Attachment after structural vertex excision.  Old boundaries occupy the
left boundary summand; flags of the removed vertex occupy the right summand. -/
@[reducible]
noncomputable def exciseAttachByFlag
    (diagram : HalfEdge R domainCardinality Boundary)
    (removed : diagram.Vertex) (flag : diagram.Flag) :
    SurvivingVertex diagram removed ⊕
      (Boundary ⊕ VertexPortFlag diagram removed) := by
  classical
  exact
    match hattach : diagram.attach flag with
    | Sum.inl vertex =>
        if hremoved : vertex = removed then
          Sum.inr
            (Sum.inr
              ⟨flag, by simpa [hremoved] using hattach⟩)
        else
          Sum.inl ⟨vertex, hremoved⟩
    | Sum.inr boundary =>
        Sum.inr (Sum.inl boundary)

/-- A port of a surviving vertex remains attached to that vertex after
structural excision. -/
theorem exciseAttachByFlag_survivingPort
    (diagram : HalfEdge R domainCardinality Boundary)
    (removed : diagram.Vertex)
    (vertex : SurvivingVertex diagram removed)
    (port : Fin (diagram.arity vertex.val)) :
    diagram.exciseAttachByFlag removed
        (diagram.portFlag vertex.val port) =
      Sum.inl vertex := by
  classical
  unfold exciseAttachByFlag
  split
  · rename_i oldVertex hattach
    have hvertex : oldVertex = vertex.val := by
      apply Sum.inl.inj
      exact hattach.symm.trans
        (diagram.attach_portFlag vertex.val port)
    subst oldVertex
    rw [dite_eq_right vertex.prop]
  · rename_i boundary hattach
    exact
      (Sum.inl_ne_inr
        ((diagram.attach_portFlag vertex.val port).symm.trans
          hattach)).elim

/-- A flag at the removed vertex becomes its corresponding flag-labelled
boundary. -/
theorem exciseAttachByFlag_cut
    (diagram : HalfEdge R domainCardinality Boundary)
    (removed : diagram.Vertex)
    (cut : VertexPortFlag diagram removed) :
    diagram.exciseAttachByFlag removed cut.val =
      Sum.inr (Sum.inr cut) := by
  classical
  unfold exciseAttachByFlag
  split
  · rename_i oldVertex hattach
    have hvertex : oldVertex = removed := by
      apply Sum.inl.inj
      exact hattach.symm.trans cut.prop
    subst oldVertex
    rw [dite_eq_left rfl]
  · rename_i boundary hattach
    exact
      (Sum.inl_ne_inr
        (cut.prop.symm.trans hattach)).elim

/-- An old boundary flag remains an old boundary flag in the left boundary
summand. -/
theorem exciseAttachByFlag_oldBoundary
    (diagram : HalfEdge R domainCardinality Boundary)
    (removed : diagram.Vertex) (boundary : Boundary) :
    diagram.exciseAttachByFlag removed
        (diagram.boundaryFlag boundary) =
      Sum.inr (Sum.inl boundary) := by
  classical
  unfold exciseAttachByFlag
  split
  · rename_i vertex hattach
    exact
      (Sum.inr_ne_inl
        ((diagram.attach_boundaryFlag boundary).symm.trans
          hattach)).elim
  · rename_i oldBoundary hattach
    have hboundary : oldBoundary = boundary := by
      apply Sum.inr.inj
      exact hattach.symm.trans
        (diagram.attach_boundaryFlag boundary)
    subst oldBoundary
    rfl

private theorem exciseAttachByFlag_inl_iff
    (diagram : HalfEdge R domainCardinality Boundary)
    (removed : diagram.Vertex) (flag : diagram.Flag)
    (vertex : SurvivingVertex diagram removed) :
    diagram.exciseAttachByFlag removed flag =
        Sum.inl vertex ↔
      diagram.attach flag = Sum.inl vertex.val := by
  constructor
  · intro hexcised
    classical
    unfold exciseAttachByFlag at hexcised
    split at hexcised
    · split at hexcised
      · exact (Sum.inr_ne_inl hexcised).elim
      · rename_i oldVertex hattach hne
        have hvertex :
            oldVertex = vertex.val :=
          Subtype.ext_iff.mp (Sum.inl.inj hexcised)
        simpa [hvertex] using hattach
    · exact (Sum.inr_ne_inl hexcised).elim
  · intro hold
    obtain ⟨port, hport⟩ :=
      diagram.portFlag_complete vertex.val flag hold
    rw [← hport]
    exact
      diagram.exciseAttachByFlag_survivingPort
        removed vertex port

private theorem exciseAttachByFlag_oldBoundary_iff
    (diagram : HalfEdge R domainCardinality Boundary)
    (removed : diagram.Vertex) (flag : diagram.Flag)
    (boundary : Boundary) :
    diagram.exciseAttachByFlag removed flag =
        Sum.inr (Sum.inl boundary) ↔
      diagram.attach flag = Sum.inr boundary := by
  constructor
  · intro hexcised
    classical
    unfold exciseAttachByFlag at hexcised
    split at hexcised
    · split at hexcised
      · exact
          (Sum.inr_ne_inl
            (Sum.inr.inj hexcised)).elim
      · exact (Sum.inl_ne_inr hexcised).elim
    · rename_i oldBoundary hattach
      have hboundary : oldBoundary = boundary :=
        Sum.inl.inj (Sum.inr.inj hexcised)
      simpa [hboundary] using hattach
  · intro hold
    have hflag :=
      diagram.boundaryFlag_complete boundary flag hold
    rw [hflag]
    exact
      diagram.exciseAttachByFlag_oldBoundary
        removed boundary

private theorem exciseAttachByFlag_cut_iff
    (diagram : HalfEdge R domainCardinality Boundary)
    (removed : diagram.Vertex) (flag : diagram.Flag)
    (cut : VertexPortFlag diagram removed) :
    diagram.exciseAttachByFlag removed flag =
        Sum.inr (Sum.inr cut) ↔
      flag = cut.val := by
  constructor
  · intro hexcised
    classical
    unfold exciseAttachByFlag at hexcised
    split at hexcised
    · rename_i oldVertex hattach
      split at hexcised
      · exact
          congrArg Subtype.val
            (Sum.inr.inj (Sum.inr.inj hexcised))
      · exact (Sum.inl_ne_inr hexcised).elim
    · exact
        (Sum.inl_ne_inr
          (Sum.inr.inj hexcised)).elim
  · rintro rfl
    exact diagram.exciseAttachByFlag_cut removed cut

/-- Structural vertex excision, before transporting the cut boundary to its
ordered `Fin` presentation. -/
@[reducible]
noncomputable def exciseVertexByFlag
    (diagram : HalfEdge R domainCardinality Boundary)
    (removed : diagram.Vertex) :
    HalfEdge R domainCardinality
      (Boundary ⊕ VertexPortFlag diagram removed) := by
  classical
  exact
    { Flag := diagram.Flag
      Vertex := SurvivingVertex diagram removed
      attach := diagram.exciseAttachByFlag removed
      pairing := diagram.pairing
      pairing_involutive := diagram.pairing_involutive
      pairing_fixedPointFree := diagram.pairing_fixedPointFree
      arity := fun vertex => diagram.arity vertex.val
      signature := fun vertex => diagram.signature vertex.val
      portFlag := fun vertex => diagram.portFlag vertex.val
      attach_portFlag :=
        diagram.exciseAttachByFlag_survivingPort removed
      portFlag_injective := fun vertex =>
        diagram.portFlag_injective vertex.val
      portFlag_complete := fun vertex flag hattach => by
        have hold :
            diagram.attach flag = Sum.inl vertex.val :=
          (exciseAttachByFlag_inl_iff
            diagram removed flag vertex).mp hattach
        exact diagram.portFlag_complete vertex.val flag hold
      boundaryFlag
        | Sum.inl boundary => diagram.boundaryFlag boundary
        | Sum.inr cut => cut.val
      attach_boundaryFlag
        | Sum.inl boundary =>
            diagram.exciseAttachByFlag_oldBoundary
              removed boundary
        | Sum.inr cut =>
            diagram.exciseAttachByFlag_cut removed cut
      boundaryFlag_complete
        | Sum.inl boundary, flag, hattach => by
            have hold :
                diagram.attach flag = Sum.inr boundary :=
              (exciseAttachByFlag_oldBoundary_iff
                diagram removed flag boundary).mp hattach
            exact
              diagram.boundaryFlag_complete boundary flag hold
        | Sum.inr cut, flag, hattach => by
            exact (exciseAttachByFlag_cut_iff
              diagram removed flag cut).mp hattach
      circles := diagram.circles }

/-- Relabelling from the flag-labelled cut boundary to the original ordered
port type. -/
noncomputable def exciseBoundaryEquiv
    (diagram : HalfEdge R domainCardinality Boundary)
    (removed : diagram.Vertex) :
    (Boundary ⊕ VertexPortFlag diagram removed) ≃
      (Boundary ⊕ Fin (diagram.arity removed)) :=
  Equiv.sumCongr (Equiv.refl Boundary)
    (diagram.portFlagEquiv removed).symm

/-- Remove one semantic tensor vertex and expose its ordered ports as a new
right boundary block. -/
@[reducible]
noncomputable def exciseVertex
    (diagram : HalfEdge R domainCardinality Boundary)
    (removed : diagram.Vertex) :
    HalfEdge R domainCardinality
      (Boundary ⊕ Fin (diagram.arity removed)) :=
  (diagram.exciseVertexByFlag removed).relabel
    (diagram.exciseBoundaryEquiv removed)

/-- Vertex excision keeps the original flag carrier definitionally. -/
def exciseVertexFlagEquiv
    (diagram : HalfEdge R domainCardinality Boundary)
    (removed : diagram.Vertex) :
    (diagram.exciseVertex removed).Flag ≃ diagram.Flag :=
  Equiv.refl _

/-- The excised diagram's vertex carrier is exactly the subtype of old
vertices distinct from the removed one. -/
def exciseVertexVertexEquiv
    (diagram : HalfEdge R domainCardinality Boundary)
    (removed : diagram.Vertex) :
    (diagram.exciseVertex removed).Vertex ≃
      SurvivingVertex diagram removed :=
  Equiv.refl _

@[simp]
theorem exciseVertex_pairing
    (diagram : HalfEdge R domainCardinality Boundary)
    (removed : diagram.Vertex)
    (flag : (diagram.exciseVertex removed).Flag) :
    (diagram.exciseVertex removed).pairing flag =
      diagram.pairing flag :=
  rfl

@[simp]
theorem exciseVertex_arity
    (diagram : HalfEdge R domainCardinality Boundary)
    (removed : diagram.Vertex)
    (vertex : (diagram.exciseVertex removed).Vertex) :
    (diagram.exciseVertex removed).arity vertex =
      diagram.arity vertex.val :=
  rfl

@[simp]
theorem exciseVertex_signature
    (diagram : HalfEdge R domainCardinality Boundary)
    (removed : diagram.Vertex)
    (vertex : (diagram.exciseVertex removed).Vertex) :
    (diagram.exciseVertex removed).signature vertex =
      diagram.signature vertex.val :=
  rfl

@[simp]
theorem exciseVertex_portFlag
    (diagram : HalfEdge R domainCardinality Boundary)
    (removed : diagram.Vertex)
    (vertex : (diagram.exciseVertex removed).Vertex)
    (port :
      Fin ((diagram.exciseVertex removed).arity vertex)) :
    (diagram.exciseVertex removed).portFlag vertex port =
      diagram.portFlag vertex.val port :=
  rfl

@[simp]
theorem exciseVertex_boundaryFlag_old
    (diagram : HalfEdge R domainCardinality Boundary)
    (removed : diagram.Vertex) (boundary : Boundary) :
    (diagram.exciseVertex removed).boundaryFlag
        (Sum.inl boundary) =
      diagram.boundaryFlag boundary :=
  rfl

@[simp]
theorem exciseVertex_boundaryFlag_port
    (diagram : HalfEdge R domainCardinality Boundary)
    (removed : diagram.Vertex)
    (port : Fin (diagram.arity removed)) :
    (diagram.exciseVertex removed).boundaryFlag
        (Sum.inr port) =
      diagram.portFlag removed port := by
  simp [exciseVertex, exciseBoundaryEquiv,
    exciseVertexByFlag, relabel]

@[simp]
theorem exciseVertex_circles
    (diagram : HalfEdge R domainCardinality Boundary)
    (removed : diagram.Vertex) :
    (diagram.exciseVertex removed).circles =
      diagram.circles :=
  rfl

end Undec.Core.Holant.Diagram.HalfEdge
