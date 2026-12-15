module

public import Undec.Core.Holant.Diagram.HalfEdge

/-!
# Pair gluing for semantic half-edge diagrams

Gluing removes two distinct boundary flags. If those flags already form one
edge, that edge becomes a free circle. Otherwise the far ends of their two
edges are rewired to each other. Ordered tensor ports and all surviving
boundary labels are preserved.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.HalfEdge

universe u

variable {R : Type u} {domainCardinality : ℕ}
variable {Boundary : Type} [Fintype Boundary] [DecidableEq Boundary]

/-- Boundary labels surviving a glue at two labels. -/
abbrev SurvivingBoundary (Boundary : Type) (first second : Boundary) :=
  {boundary : Boundary // boundary ≠ first ∧ boundary ≠ second}

/-- Flags surviving removal of two boundary flags. -/
abbrev SurvivingFlag
    (diagram : HalfEdge R domainCardinality Boundary)
    (first second : Boundary) :=
  {flag : diagram.Flag //
    flag ≠ diagram.boundaryFlag first ∧
      flag ≠ diagram.boundaryFlag second}

/-! ## Boundary contraction semantics -/

/-- Extend an assignment on surviving boundary labels by giving the same
value to the two labels being contracted. -/
def extendBoundaryAssignment
    (first second : Boundary)
    (survivingAssignment :
      SurvivingBoundary Boundary first second →
        Domain domainCardinality)
    (contractedValue : Domain domainCardinality) :
    Boundary → Domain domainCardinality :=
  fun boundary =>
    if hfirst : boundary = first then contractedValue
    else if hsecond : boundary = second then contractedValue
    else survivingAssignment ⟨boundary, hfirst, hsecond⟩

omit [Fintype Boundary] in
@[simp]
theorem extendBoundaryAssignment_first
    (first second : Boundary)
    (survivingAssignment :
      SurvivingBoundary Boundary first second →
        Domain domainCardinality)
    (contractedValue : Domain domainCardinality) :
    extendBoundaryAssignment first second survivingAssignment
      contractedValue first = contractedValue := by
  simp [extendBoundaryAssignment]

omit [Fintype Boundary] in
@[simp]
theorem extendBoundaryAssignment_second
    (first second : Boundary)
    (survivingAssignment :
      SurvivingBoundary Boundary first second →
        Domain domainCardinality)
    (contractedValue : Domain domainCardinality) :
    extendBoundaryAssignment first second survivingAssignment
      contractedValue second = contractedValue := by
  simp [extendBoundaryAssignment]

omit [Fintype Boundary] in
@[simp]
theorem extendBoundaryAssignment_surviving
    (first second : Boundary)
    (survivingAssignment :
      SurvivingBoundary Boundary first second →
        Domain domainCardinality)
    (contractedValue : Domain domainCardinality)
    (boundary : SurvivingBoundary Boundary first second) :
    extendBoundaryAssignment first second survivingAssignment
      contractedValue boundary.val = survivingAssignment boundary := by
  simp [extendBoundaryAssignment, boundary.prop.1, boundary.prop.2]

/-- Contract two boundary positions of an open value by summing over their
common domain value. -/
def contractBoundaryPair [AddCommMonoid R]
    (value : (Boundary → Domain domainCardinality) → R)
    (first second : Boundary)
    (survivingAssignment :
      SurvivingBoundary Boundary first second →
        Domain domainCardinality) : R :=
  ∑ contractedValue : Domain domainCardinality,
    value (extendBoundaryAssignment first second survivingAssignment
      contractedValue)

/-- The partner of one boundary flag is the other exactly symmetrically. -/
theorem pairing_boundaryFlag_comm
    (diagram : HalfEdge R domainCardinality Boundary)
    {first second : Boundary}
    (hpair :
      diagram.pairing (diagram.boundaryFlag first) =
        diagram.boundaryFlag second) :
    diagram.pairing (diagram.boundaryFlag second) =
      diagram.boundaryFlag first := by
  rw [← hpair, diagram.pairing_involutive]

/-- A surviving flag cannot be attached to either removed boundary. -/
theorem survivingFlag_attach_ne
    {diagram : HalfEdge R domainCardinality Boundary}
    {first second : Boundary}
    (flag : SurvivingFlag diagram first second) :
    diagram.attach flag.val ≠ Sum.inr first ∧
      diagram.attach flag.val ≠ Sum.inr second :=
  ⟨fun h => flag.prop.1
      (diagram.boundaryFlag_complete first flag.val h),
    fun h => flag.prop.2
      (diagram.boundaryFlag_complete second flag.val h)⟩

/-- Attachment map after removing two boundary flags. -/
def glueAttach
    (diagram : HalfEdge R domainCardinality Boundary)
    (first second : Boundary)
    (flag : SurvivingFlag diagram first second) :
    diagram.Vertex ⊕ SurvivingBoundary Boundary first second :=
  match hattach : diagram.attach flag.val with
  | Sum.inl vertex => Sum.inl vertex
  | Sum.inr boundary =>
      Sum.inr
        ⟨boundary,
          fun h => (survivingFlag_attach_ne flag).1 (h ▸ hattach),
          fun h => (survivingFlag_attach_ne flag).2 (h ▸ hattach)⟩

/-- `glueAttach` agrees with the old attachment after including surviving
boundary labels. -/
theorem glueAttach_spec
    (diagram : HalfEdge R domainCardinality Boundary)
    (first second : Boundary)
    (flag : SurvivingFlag diagram first second) :
    (glueAttach diagram first second flag).map id Subtype.val =
      diagram.attach flag.val := by
  unfold glueAttach
  split <;> simp_all

/-! ## Rewiring for the open-edge case -/

section Rewire

variable {diagram : HalfEdge R domainCardinality Boundary}
variable {first second : Boundary}

/-- Rewired pairing when the removed boundary flags lie on distinct edges. -/
def rewire
    (hopen :
      diagram.pairing (diagram.boundaryFlag first) ≠
        diagram.boundaryFlag second)
    (flag : SurvivingFlag diagram first second) :
    SurvivingFlag diagram first second :=
  if hfirst :
      diagram.pairing flag.val = diagram.boundaryFlag first then
    ⟨diagram.pairing (diagram.boundaryFlag second),
      fun h => hopen (diagram.pairing_boundaryFlag_comm h),
      fun h => diagram.pairing_fixedPointFree
        (diagram.boundaryFlag second) h⟩
  else if hsecond :
      diagram.pairing flag.val = diagram.boundaryFlag second then
    ⟨diagram.pairing (diagram.boundaryFlag first),
      fun h => diagram.pairing_fixedPointFree
        (diagram.boundaryFlag first) h,
      fun h => hopen h⟩
  else
    ⟨diagram.pairing flag.val, hfirst, hsecond⟩

/-- Rewiring is an involution. -/
theorem rewire_involutive
    (hdistinct : first ≠ second)
    (hopen :
      diagram.pairing (diagram.boundaryFlag first) ≠
        diagram.boundaryFlag second) :
    Function.Involutive (rewire hopen) := by
  intro flag
  have hboundary :
      diagram.boundaryFlag first ≠ diagram.boundaryFlag second :=
    fun h => hdistinct (diagram.boundaryFlag_injective h)
  unfold rewire
  split
  · rename_i hfirst
    rw [dite_eq_right (by
      rw [diagram.pairing_involutive]
      exact fun h => hboundary h.symm)]
    rw [dite_eq_left (by rw [diagram.pairing_involutive])]
    refine Subtype.ext ?_
    have hpair := congrArg diagram.pairing hfirst
    rw [diagram.pairing_involutive] at hpair
    exact hpair.symm
  · split
    · rename_i hfirst hsecond
      rw [dite_eq_left (by rw [diagram.pairing_involutive])]
      refine Subtype.ext ?_
      have hpair := congrArg diagram.pairing hsecond
      rw [diagram.pairing_involutive] at hpair
      exact hpair.symm
    · rename_i hfirst hsecond
      rw [dite_eq_right (by
        rw [diagram.pairing_involutive]
        exact fun h => flag.prop.1 h)]
      rw [dite_eq_right (by
        rw [diagram.pairing_involutive]
        exact fun h => flag.prop.2 h)]
      exact Subtype.ext (diagram.pairing_involutive flag.val)

/-- Rewiring has no fixed flag. -/
theorem rewire_fixedPointFree
    (hdistinct : first ≠ second)
    (hopen :
      diagram.pairing (diagram.boundaryFlag first) ≠
        diagram.boundaryFlag second)
    (flag : SurvivingFlag diagram first second) :
    rewire hopen flag ≠ flag := by
  have hboundary :
      diagram.boundaryFlag first ≠ diagram.boundaryFlag second :=
    fun h => hdistinct (diagram.boundaryFlag_injective h)
  unfold rewire
  split
  · rename_i hfirst
    intro h
    have hval := congrArg Subtype.val h
    have hsecond :
        diagram.pairing flag.val = diagram.boundaryFlag second := by
      rw [← hval, diagram.pairing_involutive]
    exact hboundary (hfirst ▸ hsecond)
  · split
    · rename_i hfirst hsecond
      intro h
      have hval := congrArg Subtype.val h
      exact hfirst (by rw [← hval, diagram.pairing_involutive])
    · intro h
      exact diagram.pairing_fixedPointFree flag.val
        (congrArg Subtype.val h)

end Rewire

/-! ## Port and boundary transport -/

section Transport

variable (diagram : HalfEdge R domainCardinality Boundary)
variable (first second : Boundary)

/-- Transport a vertex port to the surviving flags of a boundary gluing. -/
def gluePortFlag
    (vertex : diagram.Vertex) (port : Fin (diagram.arity vertex)) :
    SurvivingFlag diagram first second :=
  ⟨diagram.portFlag vertex port,
    diagram.portFlag_ne_boundaryFlag vertex port first,
    diagram.portFlag_ne_boundaryFlag vertex port second⟩

private theorem glueAttach_portFlag
    (vertex : diagram.Vertex) (port : Fin (diagram.arity vertex)) :
    glueAttach diagram first second
      (gluePortFlag diagram first second vertex port) =
        Sum.inl vertex := by
  unfold glueAttach gluePortFlag
  split
  · rename_i oldVertex hattach
    have hvertex : oldVertex = vertex := by
      apply Sum.inl.inj
      exact hattach.symm.trans (diagram.attach_portFlag vertex port)
    subst oldVertex
    rfl
  · rename_i boundary hattach
    have himpossible :
        (Sum.inl vertex : diagram.Vertex ⊕ Boundary) =
          Sum.inr boundary :=
      (diagram.attach_portFlag vertex port).symm.trans hattach
    exact (Sum.inl_ne_inr himpossible).elim

private theorem gluePortFlag_injective
    (vertex : diagram.Vertex) :
    Function.Injective (gluePortFlag diagram first second vertex) := by
  intro firstPort secondPort h
  exact diagram.portFlag_injective vertex
    (congrArg Subtype.val h)

private theorem gluePortFlag_complete
    (vertex : diagram.Vertex)
    (flag : SurvivingFlag diagram first second)
    (hattach :
      glueAttach diagram first second flag = Sum.inl vertex) :
    ∃ port, gluePortFlag diagram first second vertex port = flag := by
  have hold : diagram.attach flag.val = Sum.inl vertex := by
    rw [← glueAttach_spec diagram first second flag, hattach]
    rfl
  obtain ⟨port, hport⟩ :=
    diagram.portFlag_complete vertex flag.val hold
  exact ⟨port, Subtype.ext hport⟩

/-- Boundary flag of a surviving boundary label. -/
def glueBoundaryFlag
    (boundary : SurvivingBoundary Boundary first second) :
    SurvivingFlag diagram first second :=
  ⟨diagram.boundaryFlag boundary.val,
    fun h => boundary.prop.1 (diagram.boundaryFlag_injective h),
    fun h => boundary.prop.2 (diagram.boundaryFlag_injective h)⟩

private theorem glueAttach_inr
    {flag : SurvivingFlag diagram first second}
    {boundary : SurvivingBoundary Boundary first second} :
    glueAttach diagram first second flag = Sum.inr boundary ↔
      diagram.attach flag.val = Sum.inr boundary.val := by
  constructor
  · intro h
    have hspec := glueAttach_spec diagram first second flag
    rw [h] at hspec
    simpa using hspec.symm
  · intro h
    unfold glueAttach
    split
    · simp_all
    · rename_i oldBoundary hOld
      rw [hOld] at h
      exact congrArg Sum.inr
        (Subtype.ext (Sum.inr.inj h))

private theorem glue_attach_boundaryFlag
    (boundary : SurvivingBoundary Boundary first second) :
    glueAttach diagram first second
      (glueBoundaryFlag diagram first second boundary) =
        Sum.inr boundary :=
  (glueAttach_inr diagram first second).mpr
    (diagram.attach_boundaryFlag boundary.val)

private theorem glue_boundaryFlag_complete
    (boundary : SurvivingBoundary Boundary first second)
    (flag : SurvivingFlag diagram first second)
    (hattach :
      glueAttach diagram first second flag = Sum.inr boundary) :
    flag = glueBoundaryFlag diagram first second boundary :=
  Subtype.ext
    (diagram.boundaryFlag_complete boundary.val flag.val
      ((glueAttach_inr diagram first second).mp hattach))

end Transport

/-! ## Glued diagrams -/

/-- Glue two boundary labels whose flags already form one edge. The removed
edge becomes a free circle. -/
@[reducible]
def gluePairClosed
    (diagram : HalfEdge R domainCardinality Boundary)
    (first second : Boundary)
    (hclosed :
      diagram.pairing (diagram.boundaryFlag first) =
        diagram.boundaryFlag second) :
    HalfEdge R domainCardinality
      (SurvivingBoundary Boundary first second) where
  Flag := SurvivingFlag diagram first second
  Vertex := diagram.Vertex
  attach := glueAttach diagram first second
  pairing := fun flag =>
    ⟨diagram.pairing flag.val,
      fun h => flag.prop.2 (by
        rw [← diagram.pairing_involutive flag.val, h, hclosed]),
      fun h => flag.prop.1 (by
        rw [← diagram.pairing_involutive flag.val, h, ← hclosed,
          diagram.pairing_involutive])⟩
  pairing_involutive := fun flag =>
    Subtype.ext (diagram.pairing_involutive flag.val)
  pairing_fixedPointFree := fun flag h =>
    diagram.pairing_fixedPointFree flag.val
      (congrArg Subtype.val h)
  arity := diagram.arity
  signature := diagram.signature
  portFlag := gluePortFlag diagram first second
  attach_portFlag := by exact glueAttach_portFlag diagram first second
  portFlag_injective := by exact gluePortFlag_injective diagram first second
  portFlag_complete := by exact gluePortFlag_complete diagram first second
  boundaryFlag := glueBoundaryFlag diagram first second
  attach_boundaryFlag := by exact glue_attach_boundaryFlag diagram first second
  boundaryFlag_complete := by exact glue_boundaryFlag_complete diagram first second
  circles := diagram.circles + 1

/-- Glue two boundary labels whose flags lie on distinct edges. The far ends
of the two edges become paired. -/
@[reducible]
def gluePairOpen
    (diagram : HalfEdge R domainCardinality Boundary)
    (first second : Boundary)
    (hdistinct : first ≠ second)
    (hopen :
      diagram.pairing (diagram.boundaryFlag first) ≠
        diagram.boundaryFlag second) :
    HalfEdge R domainCardinality
      (SurvivingBoundary Boundary first second) where
  Flag := SurvivingFlag diagram first second
  Vertex := diagram.Vertex
  attach := glueAttach diagram first second
  pairing := rewire hopen
  pairing_involutive := rewire_involutive hdistinct hopen
  pairing_fixedPointFree := rewire_fixedPointFree hdistinct hopen
  arity := diagram.arity
  signature := diagram.signature
  portFlag := gluePortFlag diagram first second
  attach_portFlag := by exact glueAttach_portFlag diagram first second
  portFlag_injective := by exact gluePortFlag_injective diagram first second
  portFlag_complete := by exact gluePortFlag_complete diagram first second
  boundaryFlag := glueBoundaryFlag diagram first second
  attach_boundaryFlag := by exact glue_attach_boundaryFlag diagram first second
  boundaryFlag_complete := by exact glue_boundaryFlag_complete diagram first second
  circles := diagram.circles

/-- Glue two distinct boundary labels. -/
def gluePair
    (diagram : HalfEdge R domainCardinality Boundary)
    (first second : Boundary) (hdistinct : first ≠ second) :
    HalfEdge R domainCardinality
      (SurvivingBoundary Boundary first second) :=
  if hclosed :
      diagram.pairing (diagram.boundaryFlag first) =
        diagram.boundaryFlag second then
    gluePairClosed diagram first second hclosed
  else
    gluePairOpen diagram first second hdistinct hclosed

/-- The flag carrier of pair gluing is canonically the subtype of surviving
old flags, independently of the closed/open branch. -/
def gluePairFlagEquiv
    (diagram : HalfEdge R domainCardinality Boundary)
    (first second : Boundary) (hdistinct : first ≠ second) :
    (diagram.gluePair first second hdistinct).Flag ≃
      SurvivingFlag diagram first second := by
  unfold gluePair
  split <;> exact Equiv.refl _

/-- The vertex carrier of pair gluing is canonically the old vertex
carrier, independently of the closed/open branch. -/
def gluePairVertexEquiv
    (diagram : HalfEdge R domainCardinality Boundary)
    (first second : Boundary) (hdistinct : first ≠ second) :
    (diagram.gluePair first second hdistinct).Vertex ≃
      diagram.Vertex := by
  unfold gluePair
  split <;> exact Equiv.refl _

/-! ## Structural sanity checks -/

/-- Closing the two ends of the strand creates one free circle. -/
theorem strand_gluePair_circles (R : Type u) (domainCardinality : ℕ) :
    ((strand (R := R) (domainCardinality := domainCardinality)).gluePair
      0 1 (by decide)).circles = 1 := by
  unfold gluePair
  split
  · rfl
  · rename_i h
    exact (h rfl).elim

/-- Closing the strand leaves no surviving flags. -/
theorem strand_gluePair_flag_empty (R : Type u) (domainCardinality : ℕ) :
    ((strand (R := R) (domainCardinality := domainCardinality)).gluePair
      0 1 (by decide)).Flag → False := by
  intro flag
  unfold gluePair at flag
  split at flag
  · change
      SurvivingFlag
        (strand (R := R) (domainCardinality := domainCardinality)) 0 1 at flag
    have hcases : ∀ value : Fin 2, value = 0 ∨ value = 1 := by
      decide
    exact (hcases flag.val).elim flag.prop.1 flag.prop.2
  · rename_i h
    exact (h rfl).elim

end Undec.Core.Holant.Diagram.HalfEdge
