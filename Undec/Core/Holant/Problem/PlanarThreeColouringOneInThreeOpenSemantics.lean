module

public import Undec.Core.Holant.Problem.PlanarThreeColouringOneInThreeIncidenceBoundary
public import Undec.Core.Holant.Problem.PlanarThreeColouringOneInThreeOpenShape
public import Undec.Core.Holant.Problem.PlanarPottsOpenShapeColouring

/-!
# Proper-colouring relation of the open clause cell

The 40-flag cell has the original seventeen clause edges and three
pendant edges. Its three boundary colours are independent. This theorem
identifies the open-cell relation with the original 34-dart clause
relation and exactly one inequality at each pendant edge.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open Undec.Core.Holant.Diagram

/-- Colour every flag by its internal vertex or its independent boundary
position. No colour is assigned to a fictitious common boundary vertex. -/
def oneInThreeClauseOpenFlagColour
    (vertexColour : Fin 11 → Fin 3)
    (boundaryColour : Fin 3 → Fin 3) : Fin 40 → Fin 3 :=
  fun flag =>
    (oneInThreeClauseOpenShape.attach flag).elim
      vertexColour boundaryColour

/-- The eleven internal port cycles are automatically monochromatic for
the vertex-based colouring. -/
theorem oneInThreeClauseOpenFlagColour_internalRotation
    (vertexColour : Fin 11 → Fin 3)
    (boundaryColour : Fin 3 → Fin 3) :
    ∀ vertex : Fin oneInThreeClauseOpenShape.vertexCount,
      ∀ port : Fin (oneInThreeClauseOpenShape.arity vertex),
        oneInThreeClauseOpenFlagColour vertexColour boundaryColour
            (oneInThreeClauseOpenShape.portFlag vertex
              ((finRotate
                (oneInThreeClauseOpenShape.arity vertex)).symm port)) =
          oneInThreeClauseOpenFlagColour vertexColour boundaryColour
            (oneInThreeClauseOpenShape.portFlag vertex port) := by
  intro vertex port
  simp only [oneInThreeClauseOpenFlagColour,
    oneInThreeClauseOpenShape_wellFormed.attach_portFlag]

/-- The edge test of the open cell is exactly the seventeen original
clause-edge tests and the three actual pendant-edge tests. -/
theorem oneInThreeClauseOpenFlagColour_edges_iff
    (vertexColour : Fin 11 → Fin 3)
    (boundaryColour : Fin 3 → Fin 3) :
    (∀ flag : Fin 40,
      oneInThreeClauseOpenFlagColour vertexColour boundaryColour
        (oneInThreeClauseOpenShape.pairing flag) ≠
      oneInThreeClauseOpenFlagColour vertexColour boundaryColour flag) ↔
      oneInThreeClauseEdgesProper vertexColour ∧
        vertexColour 3 ≠ boundaryColour 0 ∧
        vertexColour 4 ≠ boundaryColour 1 ∧
        vertexColour 5 ≠ boundaryColour 2 := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro edge
      have htest := h (⟨2 * edge.val, by omega⟩ : Fin 40)
      fin_cases edge <;>
        simpa [oneInThreeClauseOpenFlagColour,
          oneInThreeClauseOpenShape, oneInThreeClauseOpenAttach,
          oneInThreeClauseOpenPairing, oneInThreeClauseEdge, ne_comm]
          using htest
    · simpa [oneInThreeClauseOpenFlagColour,
        oneInThreeClauseOpenShape, oneInThreeClauseOpenAttach,
        oneInThreeClauseOpenPairing, ne_comm]
        using h (34 : Fin 40)
    · simpa [oneInThreeClauseOpenFlagColour,
        oneInThreeClauseOpenShape, oneInThreeClauseOpenAttach,
        oneInThreeClauseOpenPairing, ne_comm]
        using h (36 : Fin 40)
    · simpa [oneInThreeClauseOpenFlagColour,
        oneInThreeClauseOpenShape, oneInThreeClauseOpenAttach,
        oneInThreeClauseOpenPairing, ne_comm]
        using h (38 : Fin 40)
  · rintro ⟨hcore, hfirst, hsecond, hthird⟩ flag
    by_cases hsmall : flag.val < 34
    · have hedge := hcore (⟨flag.val / 2, by omega⟩ : Fin 17)
      fin_cases flag <;> norm_num at hsmall <;>
        simpa [oneInThreeClauseOpenFlagColour,
          oneInThreeClauseOpenShape, oneInThreeClauseOpenAttach,
          oneInThreeClauseOpenPairing, oneInThreeClauseEdge,
          ne_comm] using hedge
    · fin_cases flag <;> norm_num at hsmall <;>
        first
        | simpa [oneInThreeClauseOpenFlagColour,
            oneInThreeClauseOpenShape, oneInThreeClauseOpenAttach,
            oneInThreeClauseOpenPairing, ne_comm] using hfirst
        | simpa [oneInThreeClauseOpenFlagColour,
            oneInThreeClauseOpenShape, oneInThreeClauseOpenAttach,
            oneInThreeClauseOpenPairing, ne_comm] using hsecond
        | simpa [oneInThreeClauseOpenFlagColour,
            oneInThreeClauseOpenShape, oneInThreeClauseOpenAttach,
            oneInThreeClauseOpenPairing, ne_comm] using hthird

/-- The full open-cell relation leaves its three boundary colours free
except for their respective pendant edges. -/
theorem oneInThreeClauseOpenFlagColour_iff
    (vertexColour : Fin 11 → Fin 3)
    (boundaryColour : Fin 3 → Fin 3) :
    OpenShapeProperThreeColouring oneInThreeClauseOpenShape
      (oneInThreeClauseOpenFlagColour vertexColour boundaryColour) ↔
      oneInThreeClauseEdgesProper vertexColour ∧
        vertexColour 3 ≠ boundaryColour 0 ∧
        vertexColour 4 ≠ boundaryColour 1 ∧
        vertexColour 5 ≠ boundaryColour 2 := by
  constructor
  · rintro ⟨_, hedges⟩
    exact (oneInThreeClauseOpenFlagColour_edges_iff
      vertexColour boundaryColour).mp hedges
  · intro h
    exact ⟨oneInThreeClauseOpenFlagColour_internalRotation
      vertexColour boundaryColour,
      (oneInThreeClauseOpenFlagColour_edges_iff
        vertexColour boundaryColour).mpr h⟩

/-- With the opposite Boolean colour on each independent boundary leg,
the open cell has precisely the source one-in-three relation. The bit
indices here are in gadget signal order; the separate port-order theorem
accounts for reversal when the disc is inserted in a host vertex. -/
theorem oneInThreeClauseOpen_sourceIncidence_iff
    (sourceBits signals : Fin 3 → Bool)
    (privateColour : Fin 5 → Fin 3) :
    OpenShapeProperThreeColouring oneInThreeClauseOpenShape
      (oneInThreeClauseOpenFlagColour
        (oneInThreeClauseColour signals privateColour)
        (fun port => sourceVariableColour (sourceBits port))) ↔
      OneInThree (sourceBits 0) (sourceBits 1) (sourceBits 2) ∧
        signals = sourceBits ∧
        privateColour = oneInThreeClausePrivate sourceBits := by
  rw [oneInThreeClauseOpenFlagColour_iff]
  have hboundary :
      ((oneInThreeClauseColour signals privateColour 3 ≠
          sourceVariableColour (sourceBits 0)) ∧
        (oneInThreeClauseColour signals privateColour 4 ≠
          sourceVariableColour (sourceBits 1)) ∧
        (oneInThreeClauseColour signals privateColour 5 ≠
          sourceVariableColour (sourceBits 2))) ↔
        ∀ port : Fin 3,
          sourceVariableColour (sourceBits port) ≠
            boolSignalColour (signals port) := by
    constructor
    · rintro ⟨hfirst, hsecond, hthird⟩ port
      fin_cases port
      · simpa [oneInThreeClauseColour, ne_comm] using hfirst
      · simpa [oneInThreeClauseColour, ne_comm] using hsecond
      · simpa [oneInThreeClauseColour, ne_comm] using hthird
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · simpa [oneInThreeClauseColour, ne_comm] using h 0
      · simpa [oneInThreeClauseColour, ne_comm] using h 1
      · simpa [oneInThreeClauseColour, ne_comm] using h 2
  have hcore :
      oneInThreeClauseEdgesProper
          (oneInThreeClauseColour signals privateColour) ↔
        ProperThreeColouring oneInThreeClauseCode
          (fun dart => oneInThreeClauseColour signals privateColour
            (oneInThreeClauseVertex dart)) :=
    (oneInThreeClause_proper_iff_edges
      (oneInThreeClauseColour signals privateColour)).symm
  have hlocal := oneInThreeClause_sourceIncidence_iff
    sourceBits signals privateColour
  apply Iff.trans ?_ hlocal
  constructor
  · rintro ⟨hedges, hfirst, hsecond, hthird⟩
    exact ⟨hboundary.mp ⟨hfirst, hsecond, hthird⟩,
      hcore.mp hedges⟩
  · rintro ⟨hports, hproper⟩
    obtain ⟨hfirst, hsecond, hthird⟩ := hboundary.mpr hports
    exact ⟨hcore.mpr hproper, hfirst, hsecond, hthird⟩

/-- The open-cell boundary fibre is exactly the previously verified
incidence-edge fibre, via the identity map on signal and private colours. -/
noncomputable def oneInThreeClauseOpenSourceFibreEquiv
    (sourceBits : Fin 3 → Bool) :
    {state : (Fin 3 → Bool) × (Fin 5 → Fin 3) //
      OpenShapeProperThreeColouring oneInThreeClauseOpenShape
        (oneInThreeClauseOpenFlagColour
          (oneInThreeClauseColour state.1 state.2)
          (fun port => sourceVariableColour (sourceBits port)))} ≃
    {state : (Fin 3 → Bool) × (Fin 5 → Fin 3) //
      (∀ port : Fin 3,
        sourceVariableColour (sourceBits port) ≠
          boolSignalColour (state.1 port)) ∧
        ProperThreeColouring oneInThreeClauseCode
          (fun dart => oneInThreeClauseColour state.1 state.2
            (oneInThreeClauseVertex dart))} :=
  Equiv.subtypeEquiv (Equiv.refl _)
    (fun state =>
      (oneInThreeClauseOpen_sourceIncidence_iff
        sourceBits state.1 state.2).trans
        (oneInThreeClause_sourceIncidence_iff
          sourceBits state.1 state.2).symm)

/-- Exactly one open-clause colouring extends a satisfying source-bit
triple, and none extends an unsatisfying triple. The boundary colours
are fixed independently at the three physical ports. -/
theorem oneInThreeClauseOpenSourceFibre_card
    (sourceBits : Fin 3 → Bool) :
    Nat.card
      {state : (Fin 3 → Bool) × (Fin 5 → Fin 3) //
        OpenShapeProperThreeColouring oneInThreeClauseOpenShape
          (oneInThreeClauseOpenFlagColour
            (oneInThreeClauseColour state.1 state.2)
            (fun port => sourceVariableColour (sourceBits port)))} =
      if OneInThree (sourceBits 0) (sourceBits 1) (sourceBits 2)
      then 1 else 0 := by
  classical
  rw [Nat.card_congr (oneInThreeClauseOpenSourceFibreEquiv sourceBits)]
  simpa only [Nat.card_eq_fintype_card] using
    sourceIncidenceClauseFibre_card sourceBits

end Undec.Core.Holant.Problem
