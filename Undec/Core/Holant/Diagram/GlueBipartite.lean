module

public import Undec.Core.Holant.Diagram.Glue

/-!
# Two-colour edges under semantic boundary gluing

The half-edge layer exposes pair-gluing's two cases: an existing
boundary-to-boundary edge becomes a free circle, or the far ends of two
distinct edges are rewired. These colour lemmas are independent of the
coefficient semiring and of the domain size.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.HalfEdge

universe u

variable {R : Type u} {domainCardinality : ℕ}
variable {Boundary : Type} [Fintype Boundary] [DecidableEq Boundary]

/-- Every edge whose two ends occupy vertex ports joins opposite colours. -/
def Bipartite
    (diagram : HalfEdge R domainCardinality Boundary)
    (colour : diagram.Vertex → Bool) : Prop :=
  ∀ (first : diagram.Vertex)
    (firstPort : Fin (diagram.arity first))
    (second : diagram.Vertex)
    (secondPort : Fin (diagram.arity second)),
    diagram.pairing (diagram.portFlag first firstPort) =
      diagram.portFlag second secondPort →
      colour first ≠ colour second

/-- The far end of a boundary wire reaches a vertex of the specified
colour. A boundary-to-boundary wire cannot satisfy this condition. -/
def BoundaryEndColour
    (diagram : HalfEdge R domainCardinality Boundary)
    (colour : diagram.Vertex → Bool)
    (boundary : Boundary) (side : Bool) : Prop :=
  ∃ (vertex : diagram.Vertex)
    (port : Fin (diagram.arity vertex)),
    diagram.pairing (diagram.boundaryFlag boundary) =
      diagram.portFlag vertex port ∧
      colour vertex = side

/-- Equality of port flags forces equality of their incident vertices. -/
theorem vertex_eq_of_portFlag_eq
    (diagram : HalfEdge R domainCardinality Boundary)
    {first second : diagram.Vertex}
    {firstPort : Fin (diagram.arity first)}
    {secondPort : Fin (diagram.arity second)}
    (hflag : diagram.portFlag first firstPort =
      diagram.portFlag second secondPort) :
    first = second := by
  have hattach := congrArg diagram.attach hflag
  rw [diagram.attach_portFlag, diagram.attach_portFlag] at hattach
  exact Sum.inl.inj hattach

/-- If the two removed boundary flags already form one edge, no
vertex-to-vertex edge is changed. -/
theorem Bipartite.gluePairClosed
    (diagram : HalfEdge R domainCardinality Boundary)
    (colour : diagram.Vertex → Bool)
    (hcolour : Bipartite diagram colour)
    (first second : Boundary)
    (hclosed : diagram.pairing (diagram.boundaryFlag first) =
      diagram.boundaryFlag second) :
    Bipartite (diagram.gluePairClosed first second hclosed) colour := by
  intro firstVertex firstPort secondVertex secondPort hpair
  have hold : diagram.pairing
      (diagram.portFlag firstVertex firstPort) =
        diagram.portFlag secondVertex secondPort := by
    exact congrArg Subtype.val hpair
  exact hcolour firstVertex firstPort secondVertex secondPort hold

/-- A boundary wire ending at a vertex cannot also end at a different
boundary flag. -/
theorem BoundaryEndColour.not_pairing_boundaryFlag
    (diagram : HalfEdge R domainCardinality Boundary)
    (colour : diagram.Vertex → Bool)
    (first second : Boundary) (side : Bool)
    (hfirst : BoundaryEndColour diagram colour first side) :
    diagram.pairing (diagram.boundaryFlag first) ≠
      diagram.boundaryFlag second := by
  rcases hfirst with ⟨vertex, port, hpair, _⟩
  intro hclosed
  exact diagram.portFlag_ne_boundaryFlag vertex port second
    (hpair.symm.trans hclosed)

/-- Rewiring two exposed vertex legs with opposite colours preserves
the colour condition on all internal edges. -/
theorem Bipartite.gluePairOpen
    (diagram : HalfEdge R domainCardinality Boundary)
    (colour : diagram.Vertex → Bool)
    (hcolour : Bipartite diagram colour)
    (first second : Boundary) (hdistinct : first ≠ second)
    (firstSide secondSide : Bool)
    (hfirst : BoundaryEndColour diagram colour first firstSide)
    (hsecond : BoundaryEndColour diagram colour second secondSide)
    (hopposite : firstSide ≠ secondSide) :
    Bipartite
      (diagram.gluePairOpen first second hdistinct
        (hfirst.not_pairing_boundaryFlag diagram colour first second firstSide))
      colour := by
  let hopen := hfirst.not_pairing_boundaryFlag
    diagram colour first second firstSide
  rcases hfirst with ⟨firstEnd, firstPort, hfirstPair, hfirstSide⟩
  rcases hsecond with ⟨secondEnd, secondPort, hsecondPair, hsecondSide⟩
  intro source sourcePort target targetPort hpair
  let sourceFlag : SurvivingFlag diagram first second :=
    ⟨diagram.portFlag source sourcePort,
      diagram.portFlag_ne_boundaryFlag source sourcePort first,
      diagram.portFlag_ne_boundaryFlag source sourcePort second⟩
  have hval : (rewire hopen sourceFlag).val =
      diagram.portFlag target targetPort := by
    exact congrArg Subtype.val hpair
  by_cases hhitFirst :
      diagram.pairing (diagram.portFlag source sourcePort) =
        diagram.boundaryFlag first
  · have hsourceFlag : diagram.portFlag source sourcePort =
        diagram.portFlag firstEnd firstPort := by
      calc
        diagram.portFlag source sourcePort =
            diagram.pairing
              (diagram.pairing (diagram.portFlag source sourcePort)) :=
          (diagram.pairing_involutive _).symm
        _ = diagram.pairing (diagram.boundaryFlag first) := by
          rw [hhitFirst]
        _ = diagram.portFlag firstEnd firstPort := hfirstPair
    have hsource := vertex_eq_of_portFlag_eq diagram hsourceFlag
    have htargetFlag : diagram.portFlag secondEnd secondPort =
        diagram.portFlag target targetPort := by
      simpa [rewire, sourceFlag, hhitFirst, hsecondPair] using hval
    have htarget := vertex_eq_of_portFlag_eq diagram htargetFlag
    subst source
    subst target
    rw [hfirstSide, hsecondSide]
    exact hopposite
  · by_cases hhitSecond :
        diagram.pairing (diagram.portFlag source sourcePort) =
          diagram.boundaryFlag second
    · have hsourceFlag : diagram.portFlag source sourcePort =
          diagram.portFlag secondEnd secondPort := by
        calc
          diagram.portFlag source sourcePort =
              diagram.pairing
                (diagram.pairing (diagram.portFlag source sourcePort)) :=
            (diagram.pairing_involutive _).symm
          _ = diagram.pairing (diagram.boundaryFlag second) := by
            rw [hhitSecond]
          _ = diagram.portFlag secondEnd secondPort := hsecondPair
      have hsource := vertex_eq_of_portFlag_eq diagram hsourceFlag
      have htargetFlag : diagram.portFlag firstEnd firstPort =
          diagram.portFlag target targetPort := by
        have hboundary : diagram.boundaryFlag second ≠
            diagram.boundaryFlag first := by
          intro heq
          exact hdistinct (diagram.boundaryFlag_injective heq).symm
        simpa [rewire, sourceFlag, hhitFirst, hhitSecond,
          hfirstPair, hboundary] using hval
      have htarget := vertex_eq_of_portFlag_eq diagram htargetFlag
      subst source
      subst target
      rw [hsecondSide, hfirstSide]
      exact hopposite.symm
    · have hold : diagram.pairing
          (diagram.portFlag source sourcePort) =
            diagram.portFlag target targetPort := by
        simpa [rewire, sourceFlag, hhitFirst, hhitSecond] using hval
      exact hcolour source sourcePort target targetPort hold

/-- An unglued boundary leg that reaches a vertex keeps that far end
through an open pair glue elsewhere in the diagram. -/
theorem BoundaryEndColour.gluePairOpen_surviving
    (diagram : HalfEdge R domainCardinality Boundary)
    (colour : diagram.Vertex → Bool)
    (first second : Boundary) (hdistinct : first ≠ second)
    (hopen : diagram.pairing (diagram.boundaryFlag first) ≠
      diagram.boundaryFlag second)
    (boundary : SurvivingBoundary Boundary first second)
    (side : Bool)
    (hboundary : BoundaryEndColour diagram colour boundary.val side) :
    BoundaryEndColour
      (diagram.gluePairOpen first second hdistinct hopen)
      colour boundary side := by
  rcases hboundary with ⟨vertex, port, hpair, hcolour⟩
  refine ⟨vertex, port, ?_, hcolour⟩
  have hfirst : diagram.pairing (diagram.boundaryFlag boundary.val) ≠
      diagram.boundaryFlag first := by
    intro h
    exact diagram.portFlag_ne_boundaryFlag vertex port first
      (hpair.symm.trans h)
  have hsecond : diagram.pairing (diagram.boundaryFlag boundary.val) ≠
      diagram.boundaryFlag second := by
    intro h
    exact diagram.portFlag_ne_boundaryFlag vertex port second
      (hpair.symm.trans h)
  apply Subtype.ext
  simp [rewire, glueBoundaryFlag,
    hfirst, hsecond]
  change diagram.pairing (diagram.boundaryFlag boundary.val) =
    diagram.portFlag vertex port
  exact hpair

end Undec.Core.Holant.Diagram.HalfEdge
