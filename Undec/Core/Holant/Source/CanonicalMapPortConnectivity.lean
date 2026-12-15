module

public import Undec.Core.Holant.Source.CanonicalRotationOrbitClass
public import Undec.Core.Holant.Source.CanonicalMapPermutations
public import Undec.Core.Holant.Source.MapComponentReachability
public import Undec.Core.Holant.Source.PermutationWalk

/-!
# All ports of one canonical vertex communicate by rotation

The canonical map's rotation is a single cycle on every nonempty
ordered vertex row. Thus any two ports of the same vertex are in the
same official rotation/pairing component. This is the local ingredient
for lifting connectedness from physical vertex edges to map darts.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.ShapeCode

open Undec.Core.Holant.Diagram

theorem canonicalMap_ports_eqvGen
    (code : ShapeCode) (hwell : code.WellFormed)
    (vertex : Fin code.vertexCount)
    (first second : Fin (code.arity vertex)) :
    Relation.EqvGen
      (canonicalMap code hwell).ComponentStep
      (code.portFlag vertex first)
      (code.portFlag vertex second) := by
  have hsame :
      (canonicalRotation code hwell).SameCycle
        (code.portFlag vertex first)
        (code.portFlag vertex second) := by
    apply (canonicalRotation_sameCycle_iff_sameVertexSlot
      code hwell _ _).2
    simp [SameVertexSlot]
  have hrot :
      Relation.EqvGen
        (Undec.Core.Holant.Source.Permutation.OrbitStep
          (canonicalRotation code hwell))
        (code.portFlag vertex first)
        (code.portFlag vertex second) :=
    (Undec.Core.Holant.Source.Permutation.eqvGen_orbitStep_iff_sameCycle
      (canonicalRotation code hwell) _ _).2 hsame
  apply Relation.EqvGen.mono (r :=
    Undec.Core.Holant.Source.Permutation.OrbitStep
      (canonicalRotation code hwell))
  · intro source target hstep
    exact Or.inl hstep
  · exact hrot

/-- One actual paired edge from a port of one internal vertex to a
port of another. It does not use the artificial outer boundary vertex. -/
def PhysicalVertexStep (code : ShapeCode)
    (first second : Fin code.vertexCount) : Prop :=
  ∃ (firstPort : Fin (code.arity first))
    (secondPort : Fin (code.arity second)),
      code.pairing (code.portFlag first firstPort) =
        code.portFlag second secondPort

/-- A physical edge and the two local rotation cycles connect any
specified ports of its endpoint vertices in the official map. -/
theorem canonicalMap_ports_eqvGen_of_physicalVertexStep
    (code : ShapeCode) (hwell : code.WellFormed)
    (first second : Fin code.vertexCount)
    (hstep : PhysicalVertexStep code first second)
    (firstPort : Fin (code.arity first))
    (secondPort : Fin (code.arity second)) :
    Relation.EqvGen
      (canonicalMap code hwell).ComponentStep
      (code.portFlag first firstPort)
      (code.portFlag second secondPort) := by
  obtain ⟨edgeFirst, edgeSecond, hedge⟩ := hstep
  exact Relation.EqvGen.trans _ _ _
    (canonicalMap_ports_eqvGen code hwell first firstPort edgeFirst)
    (Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.rel _ _ (Or.inr hedge))
      (canonicalMap_ports_eqvGen code hwell second edgeSecond secondPort))

/-- With a closed boundary, every flag is an actual internal vertex
port. Zero-arity vertices contribute no flags. -/
theorem exists_portFlag_of_boundaryCount_zero
    (code : ShapeCode) (hwell : code.WellFormed)
    (hboundary : code.boundaryCount = 0)
    (flag : Fin code.flagCount) :
    ∃ (vertex : Fin code.vertexCount)
      (port : Fin (code.arity vertex)),
      code.portFlag vertex port = flag := by
  let slot := (flagSlotEquiv code hwell).symm flag
  have hslot := (flagSlotEquiv code hwell).apply_symm_apply flag
  cases hcase : slot with
  | inl vertexPort =>
      rcases vertexPort with ⟨vertex, port⟩
      refine ⟨vertex, port, ?_⟩
      simpa only [slot, hcase, flagSlotEquiv_apply_port] using hslot
  | inr boundary =>
      exact (Fin.cast hboundary boundary).elim0

/-- If every listed vertex has a port and all vertices communicate
along actual paired edges, the closed canonical map is connected in
the official dart sense. The positive-arity premise can be weakened by
working only with occupied vertices, but is convenient for replacement
constructions whose vertex rows are all nonempty. -/
theorem canonicalMap_connected_of_physicalVertexConnected
    (code : ShapeCode) (hwell : code.WellFormed)
    (hboundary : code.boundaryCount = 0)
    (hpositive : ∀ vertex, 0 < code.arity vertex)
    (hvertices : ∀ first second : Fin code.vertexCount,
      Relation.EqvGen (PhysicalVertexStep code) first second) :
    (canonicalMap code hwell).Connected := by
  have hports : ∀ (first second : Fin code.vertexCount),
      Relation.EqvGen (PhysicalVertexStep code) first second →
      ∀ (firstPort : Fin (code.arity first))
        (secondPort : Fin (code.arity second)),
        Relation.EqvGen (canonicalMap code hwell).ComponentStep
          (code.portFlag first firstPort)
          (code.portFlag second secondPort) := by
    intro first second hpath
    induction hpath with
    | rel first second hstep =>
        intro firstPort secondPort
        exact canonicalMap_ports_eqvGen_of_physicalVertexStep
          code hwell first second hstep firstPort secondPort
    | refl vertex =>
        intro firstPort secondPort
        exact canonicalMap_ports_eqvGen code hwell
          vertex firstPort secondPort
    | symm first second _ ih =>
        intro firstPort secondPort
        exact (ih secondPort firstPort).symm
    | trans first middle last _ _ ihfirst ihsecond =>
        intro firstPort lastPort
        let middlePort : Fin (code.arity middle) :=
          ⟨0, hpositive middle⟩
        exact Relation.EqvGen.trans _ _ _
          (ihfirst firstPort middlePort)
          (ihsecond middlePort lastPort)
  intro first second
  obtain ⟨firstVertex, firstPort, hfirst⟩ :=
    exists_portFlag_of_boundaryCount_zero code hwell hboundary first
  obtain ⟨secondVertex, secondPort, hsecond⟩ :=
    exists_portFlag_of_boundaryCount_zero code hwell hboundary second
  apply ((canonicalMap code hwell).mem_reachableFrom_iff_eqvGen
    (canonicalMap_wellFormed code hwell) first second).2
  rw [← hfirst, ← hsecond]
  exact hports firstVertex secondVertex
    (hvertices firstVertex secondVertex) firstPort secondPort

end Undec.Core.Holant.Source.ShapeCode
