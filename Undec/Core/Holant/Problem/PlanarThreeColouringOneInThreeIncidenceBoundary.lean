module

public import Undec.Core.Holant.Problem.PlanarThreeColouringOneInThreeClause
public import Undec.Core.Holant.Problem.PlanarPottsTwoCornerEdgeColouring

/-!
# Boolean colours across a clause incidence edge

The planar one-in-three incidence drawing has an ordinary graph edge
between each variable and clause port. An edge between two vertices
guarded away from the reference colour transports the opposite Boolean
value. Coding a source bit by the opposite colour at its variable
vertex therefore presents the source bit at the clause port. The
three-edge relation below has exactly one local clause extension for
each satisfying source assignment.

These are colour relations for the actual two-corner edge operation and
the checked 34-dart clause cell. They do not supply the three reference
sectors or a planar clause-vertex replacement.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

/-- An edge between Boolean-guarded vertices forces opposite bits. -/
theorem boolSignalColour_ne_iff_not (first second : Bool) :
    boolSignalColour first ≠ boolSignalColour second ↔
      second = !first := by
  cases first <;> cases second <;> decide

/-- The actual two-corner map insertion imposes Boolean NOT when its
two endpoints carry guarded Boolean colours. Its other conditions are
exactly the old proper-colouring condition and the two colour copies. -/
theorem properThreeColouring_twoCornerEdge_boolNot_iff
    (code : MapCode) (hwell : code.WellFormed)
    (first second : Fin code.dartCount) (hdistinct : first ≠ second)
    (firstBit secondBit : Bool)
    (colour : Fin (code.dartCount + 2) → Fin 3)
    (hfirst : colour (pendantRootDart code) =
      boolSignalColour firstBit)
    (hsecond : colour (pendantLeafDart code) =
      boolSignalColour secondBit) :
    ProperThreeColouring (twoCornerEdgeMapCode code first second) colour ↔
      ProperThreeColouring code (restrictPendantColour code colour) ∧
      (restrictPendantColour code colour) first =
        boolSignalColour firstBit ∧
      (restrictPendantColour code colour) second =
        boolSignalColour secondBit ∧
      secondBit = !firstBit := by
  rw [properThreeColouring_twoCornerEdge_iff
    code hwell first second hdistinct colour]
  rw [hfirst, hsecond]
  rw [boolSignalColour_ne_iff_not]
  simp only [pendantOldDart, restrictPendantColour,
    Fin.castAdd, eq_comm]

/-- Three ordinary incidence edges force the clause's guarded signal
bits to be the complements of the guarded variable bits. -/
theorem threeBooleanIncidenceEdges_iff
    (variableBits signals : Fin 3 → Bool) :
    (∀ port : Fin 3,
      boolSignalColour (variableBits port) ≠
        boolSignalColour (signals port)) ↔
      signals = fun port => !(variableBits port) := by
  simp only [boolSignalColour_ne_iff_not]
  constructor
  · intro h
    funext port
    exact h port
  · intro h port
    exact congrFun h port

/-- The 34-dart cell together with three guarded ordinary incidence
edges has the one-in-three relation on the complements of the variable
bits, with a unique private colouring. -/
theorem oneInThreeClause_incidenceEdges_iff
    (variableBits signals : Fin 3 → Bool)
    (privateColour : Fin 5 → Fin 3) :
    (∀ port : Fin 3,
      boolSignalColour (variableBits port) ≠
        boolSignalColour (signals port)) ∧
      ProperThreeColouring oneInThreeClauseCode
        (fun dart => oneInThreeClauseColour signals privateColour
          (oneInThreeClauseVertex dart)) ↔
      OneInThree (!(variableBits 0)) (!(variableBits 1)) (!(variableBits 2)) ∧
        signals = (fun port => !(variableBits port)) ∧
        privateColour =
          oneInThreeClausePrivate (fun port => !(variableBits port)) := by
  rw [threeBooleanIncidenceEdges_iff,
    oneInThreeClause_proper_iff]
  constructor
  · rintro ⟨rfl, hone, hprivate⟩
    exact ⟨hone, rfl, hprivate⟩
  · rintro ⟨hone, rfl, hprivate⟩
    exact ⟨rfl, hone, hprivate⟩

/-- Encode a source bit at a variable vertex by the opposite Boolean
colour. The ordinary incidence edge then presents the original bit to
the clause cell. -/
def sourceVariableColour (bit : Bool) : Fin 3 :=
  boolSignalColour (!bit)

/-- For the opposite variable encoding, the three edge constraints
identify the clause signal bits with the source bits. -/
theorem threeSourceIncidenceEdges_iff
    (sourceBits signals : Fin 3 → Bool) :
    (∀ port : Fin 3,
      sourceVariableColour (sourceBits port) ≠
        boolSignalColour (signals port)) ↔
      signals = sourceBits := by
  simp only [sourceVariableColour, boolSignalColour_ne_iff_not,
    Bool.not_not]
  constructor
  · intro h
    funext port
    exact h port
  · intro h port
    exact congrFun h port

/-- Pointwise local boundary law in the source-bit convention. The
three incidence edges and the 34-dart cell permit exactly the intended
one-in-three assignments, with a unique internal colouring. -/
theorem oneInThreeClause_sourceIncidence_iff
    (sourceBits signals : Fin 3 → Bool)
    (privateColour : Fin 5 → Fin 3) :
    (∀ port : Fin 3,
      sourceVariableColour (sourceBits port) ≠
        boolSignalColour (signals port)) ∧
      ProperThreeColouring oneInThreeClauseCode
        (fun dart => oneInThreeClauseColour signals privateColour
          (oneInThreeClauseVertex dart)) ↔
      OneInThree (sourceBits 0) (sourceBits 1) (sourceBits 2) ∧
        signals = sourceBits ∧
        privateColour = oneInThreeClausePrivate sourceBits := by
  rw [threeSourceIncidenceEdges_iff,
    oneInThreeClause_proper_iff]
  constructor
  · rintro ⟨rfl, hone, hprivate⟩
    exact ⟨hone, rfl, hprivate⟩
  · rintro ⟨hone, rfl, hprivate⟩
    exact ⟨rfl, hone, hprivate⟩

/-- The signal and private-colour fibre over a fixed source assignment
is in exact bijection with the private-colour fibre of the original
factor-one clause cell. -/
def sourceIncidenceClauseFibreEquiv (sourceBits : Fin 3 → Bool) :
    {state : (Fin 3 → Bool) × (Fin 5 → Fin 3) //
      (∀ port : Fin 3,
        sourceVariableColour (sourceBits port) ≠
          boolSignalColour (state.1 port)) ∧
      ProperThreeColouring oneInThreeClauseCode
        (fun dart => oneInThreeClauseColour state.1 state.2
          (oneInThreeClauseVertex dart))} ≃
    {privateColour : Fin 5 → Fin 3 //
      ProperThreeColouring oneInThreeClauseCode
        (fun dart => oneInThreeClauseColour sourceBits privateColour
          (oneInThreeClauseVertex dart))} where
  toFun state := by
    refine ⟨state.1.2, ?_⟩
    have h := (oneInThreeClause_sourceIncidence_iff
      sourceBits state.1.1 state.1.2).mp state.2
    simpa [h.2.1] using state.2.2
  invFun privateColour := by
    refine ⟨(sourceBits, privateColour.val), ?_⟩
    constructor
    · intro port
      exact (threeSourceIncidenceEdges_iff sourceBits sourceBits).2 rfl port
    · exact privateColour.property
  left_inv state := by
    apply Subtype.ext
    have h := (threeSourceIncidenceEdges_iff
      sourceBits state.1.1).mp state.2.1
    exact Prod.ext h.symm rfl
  right_inv privateColour := by
    rfl

/-- There is no extra edge or port multiplier: the local extension
factor is exactly zero or one for each fixed source-bit triple. -/
theorem sourceIncidenceClauseFibre_card (sourceBits : Fin 3 → Bool) :
    Fintype.card
      {state : (Fin 3 → Bool) × (Fin 5 → Fin 3) //
        (∀ port : Fin 3,
          sourceVariableColour (sourceBits port) ≠
            boolSignalColour (state.1 port)) ∧
        ProperThreeColouring oneInThreeClauseCode
          (fun dart => oneInThreeClauseColour state.1 state.2
            (oneInThreeClauseVertex dart))} =
      if OneInThree (sourceBits 0) (sourceBits 1) (sourceBits 2)
      then 1 else 0 := by
  rw [Fintype.card_congr (sourceIncidenceClauseFibreEquiv sourceBits)]
  exact oneInThreeClause_private_count sourceBits

end Undec.Core.Holant.Problem
