module

public import Undec.Core.Holant.Problem.PlanarThreeColouringOneInThreeDiscEdgeConstraints

/-!
# Signal guards for the physical one-in-three clause disc

The three actual incidence edges alone leave the reference colour
available at a signal vertex. The explicit witness below exhibits
that gap even when the two anchor colours are fixed. With one
reference guard at each signal, the checked local cell recovers its
factor-one one-in-three relation.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open scoped Classical

/-- A literal proper core colouring whose three signals avoid the
all-false source far colour, although the source clause is false.
The middle signal takes the unguarded reference colour. -/
def oneInThreeClauseUnguardedWitness : Fin 11 → Fin 3 :=
  ![0, 1, 2, 0, 1, 0, 2, 2, 2, 0, 1]

theorem oneInThreeClauseUnguardedWitness_properties :
    oneInThreeClauseEdgesProper
        oneInThreeClauseUnguardedWitness ∧
      oneInThreeClauseUnguardedWitness 0 = 0 ∧
      oneInThreeClauseUnguardedWitness 1 = 1 ∧
      (∀ port : Fin 3,
        oneInThreeClauseUnguardedWitness
          ((![3, 4, 5] : Fin 3 → Fin 11) port) ≠
          sourceVariableColour false) ∧
      oneInThreeClauseUnguardedWitness 4 = 1 ∧
      ¬ OneInThree false false false := by
  decide

/-- Given the reference guard and the incidence-edge inequality,
each signal is exactly the intended Boolean colour in any frame. -/
theorem oneInThreeSignal_eq_of_guards
    (frame : Equiv.Perm (Fin 3)) (bit : Bool) (colour : Fin 3)
    (hreference : colour ≠ frame 1)
    (hsource : colour ≠ frame (sourceVariableColour bit)) :
    colour = frame (boolSignalColour bit) := by
  obtain ⟨raw, rfl⟩ := frame.surjective colour
  have href : raw ≠ 1 := by
    intro h
    exact hreference (by rw [h])
  have hfar : raw ≠ sourceVariableColour bit := by
    intro h
    exact hsource (by rw [h])
  fin_cases bit <;> fin_cases raw <;>
    simp_all [sourceVariableColour, boolSignalColour]

/-- A local eleven-vertex cell with the two fixed anchor colours,
three signal reference guards, three incidence-edge inequalities,
and all seventeen internal core edges. -/
def OneInThreeClauseGuardedFibre
    (frame : Equiv.Perm (Fin 3)) (bits : Fin 3 → Bool) :=
  {colour : Fin 11 → Fin 3 //
    colour 0 = frame 0 ∧
      colour 1 = frame 1 ∧
      (∀ port : Fin 3,
        colour ((![3, 4, 5] : Fin 3 → Fin 11) port) ≠
          frame 1) ∧
      (∀ port : Fin 3,
        colour ((![3, 4, 5] : Fin 3 → Fin 11) port) ≠
          frame (sourceVariableColour (bits port))) ∧
      oneInThreeClauseEdgesProper colour}

/-- The physical three incidence inequalities become the five-port
clause relation exactly when the three reference guards are supplied.
No equality at a signal is taken as an extra assumption. -/
theorem oneInThreeClauseGuarded_iff_fivePorts
    (frame : Equiv.Perm (Fin 3)) (bits : Fin 3 → Bool)
    (colour : Fin 11 → Fin 3) :
    (colour 0 = frame 0 ∧
        colour 1 = frame 1 ∧
        (∀ port : Fin 3,
          colour ((![3, 4, 5] : Fin 3 → Fin 11) port) ≠
            frame 1) ∧
        (∀ port : Fin 3,
          colour ((![3, 4, 5] : Fin 3 → Fin 11) port) ≠
            frame (sourceVariableColour (bits port))) ∧
        oneInThreeClauseEdgesProper colour) ↔
      oneInThreeClauseFivePortsMatch frame bits colour ∧
        oneInThreeClauseEdgesProper colour := by
  constructor
  · rintro ⟨hfalse, href, hguard, hcross, hcore⟩
    have hsignal (port : Fin 3) :
        colour ((![3, 4, 5] : Fin 3 → Fin 11) port) =
          frame (boolSignalColour (bits port)) :=
      oneInThreeSignal_eq_of_guards frame (bits port) _
        (hguard port) (hcross port)
    refine ⟨⟨hfalse, href, ?_, ?_, ?_⟩, hcore⟩
    · exact hsignal 0
    · exact hsignal 1
    · exact hsignal 2
  · rintro ⟨⟨hfalse, href, hx, hy, hz⟩, hcore⟩
    have hsignal (port : Fin 3) :
        colour ((![3, 4, 5] : Fin 3 → Fin 11) port) =
          frame (boolSignalColour (bits port)) := by
      fin_cases port
      · exact hx
      · exact hy
      · exact hz
    refine ⟨hfalse, href, ?_, ?_, hcore⟩
    · intro port
      rw [hsignal]
      exact frame.injective.ne
        (boolSignalColour_ne_reference (bits port))
    · intro port
      rw [hsignal]
      apply frame.injective.ne
      cases bits port <;> decide

/-- With actual reference guards supplied, the local cell fibre is
zero or one, with no hidden multiplier. -/
theorem oneInThreeClauseGuardedFibre_card
    (frame : Equiv.Perm (Fin 3)) (bits : Fin 3 → Bool) :
    Nat.card (OneInThreeClauseGuardedFibre frame bits) =
      if OneInThree (bits 0) (bits 1) (bits 2) then 1 else 0 := by
  calc
    Nat.card (OneInThreeClauseGuardedFibre frame bits) =
      Nat.card {colour : Fin 11 → Fin 3 //
        oneInThreeClauseFivePortsMatch frame bits colour ∧
          oneInThreeClauseEdgesProper colour} := by
        exact Nat.card_congr
          (Equiv.subtypeEquiv (Equiv.refl (Fin 11 → Fin 3))
            (fun colour => oneInThreeClauseGuarded_iff_fivePorts
              frame bits colour))
    _ = _ := by
      simpa only [Nat.card_eq_fintype_card] using
        oneInThreeClause_fivePort_count frame bits

variable {code : MapCode}
    (presentation : MapOrderedShapePresentation code)
    (hplane : code.IsPlane)
    (clause : Fin presentation.vertexCount)
    (hdegree : presentation.arity clause = 3)

/-- Read each surviving far-end host colour in the cell's reversed
signal order, relative to one supplied common colour frame. -/
def OneInThreeDiscFarColoursMatch
    (hostColour : Fin (presentation.vertexCount - 1) → Fin 3)
    (frame : Equiv.Perm (Fin 3))
    (bits : Fin 3 → Bool) : Prop :=
  ∀ (interfacePort : Fin (presentation.arity clause))
    (hostVertex : Fin presentation.vertexCount)
    (hne : hostVertex ≠ clause)
    (hostPort : Fin (presentation.arity hostVertex)),
      presentation.toShapeCode.pairing
        (presentation.toShapeCode.portFlag clause interfacePort) =
        presentation.toShapeCode.portFlag hostVertex hostPort →
      hostColour
          (presentation.toShapeCode.survivingVertexEquiv
            clause ⟨hostVertex, hne⟩) =
        frame (sourceVariableColour
          (bits ((Fin.cast hdegree interfacePort).rev)))

/-- A guarded cell fibre of the actual three-group physical edge
predicate. The three reference inequalities and two anchor colours
remain explicit extra resources. -/
def OneInThreeDiscGuardedPhysicalCellFibre
    (hostColour : Fin (presentation.vertexCount - 1) → Fin 3)
    (frame : Equiv.Perm (Fin 3)) :=
  {cellColour : Fin 11 → Fin 3 //
    OneInThreeDiscEdgeConstraints
      presentation clause hdegree hostColour cellColour ∧
      cellColour 0 = frame 0 ∧
      cellColour 1 = frame 1 ∧
      ∀ port : Fin 3,
        cellColour ((![3, 4, 5] : Fin 3 → Fin 11) port) ≠
          frame 1}

private theorem oneInThreeDiscCrossEdgesProper_iff_local
    (hostColour : Fin (presentation.vertexCount - 1) → Fin 3)
    (cellColour : Fin 11 → Fin 3)
    (frame : Equiv.Perm (Fin 3))
    (bits : Fin 3 → Bool)
    (hhostEnded : OneInThreeClauseHostPortEnded presentation clause)
    (hfar : OneInThreeDiscFarColoursMatch
      presentation clause hdegree hostColour frame bits) :
    OneInThreeDiscCrossEdgesProper
        presentation clause hdegree hostColour cellColour ↔
      ∀ port : Fin 3,
        cellColour ((![3, 4, 5] : Fin 3 → Fin 11) port) ≠
          frame (sourceVariableColour (bits port)) := by
  constructor
  · intro hcross port
    let interfacePort : Fin (presentation.arity clause) :=
      Fin.cast hdegree.symm port.rev
    have hport : (Fin.cast hdegree interfacePort).rev = port := by
      have hcast : Fin.cast hdegree interfacePort = port.rev := by
        apply Fin.ext
        rfl
      rw [hcast]
      exact Fin.rev_rev port
    obtain ⟨hostVertex, hne, hostPort, hpair⟩ :=
      hhostEnded interfacePort
    have hneCross := hcross interfacePort hostVertex hne hostPort hpair
    have hfarColour := hfar interfacePort hostVertex hne hostPort hpair
    rw [hfarColour, hport] at hneCross
    exact hneCross
  · intro hsignal interfacePort hostVertex hne hostPort hpair
    have hfarColour := hfar interfacePort hostVertex hne hostPort hpair
    rw [hfarColour]
    exact hsignal ((Fin.cast hdegree interfacePort).rev)

/-- Exact physical-cell-to-guarded-core equivalence for a fixed
proper surviving-host colouring and its three paired far-end bits.
This exposes the equivalence used by the local cardinality proof so
it can be composed across actual open-disc substitutions. -/
noncomputable def oneInThreeDiscGuardedPhysicalCellFibreEquiv
    (hostColour : Fin (presentation.vertexCount - 1) → Fin 3)
    (frame : Equiv.Perm (Fin 3)) (bits : Fin 3 → Bool)
    (hhostEnded : OneInThreeClauseHostPortEnded presentation clause)
    (hhostEdges : OneInThreeDiscHostEdgesProper
      presentation clause hostColour)
    (hfar : OneInThreeDiscFarColoursMatch
      presentation clause hdegree hostColour frame bits) :
    OneInThreeDiscGuardedPhysicalCellFibre
        presentation clause hdegree hostColour frame ≃
      OneInThreeClauseGuardedFibre frame bits := by
  exact Equiv.subtypeEquiv (Equiv.refl (Fin 11 → Fin 3))
    (fun colour => by
      have hcross := oneInThreeDiscCrossEdgesProper_iff_local
        presentation clause hdegree hostColour colour frame bits hhostEnded hfar
      constructor
      · rintro ⟨⟨_, hcore, hphysicalCross⟩,
          hfalse, href, hguard⟩
        exact ⟨hfalse, href, hguard,
          hcross.mp hphysicalCross, hcore⟩
      · rintro ⟨hfalse, href, hguard, hlocalCross, hcore⟩
        exact ⟨⟨hhostEdges, hcore,
          hcross.mpr hlocalCross⟩,
          hfalse, href, hguard⟩)

/-- Once the host far colours use the supplied frame and the
surviving host edges are proper, the *guarded* physical cell fibre
has exactly the familiar zero-or-one one-in-three count. -/
theorem oneInThreeDiscGuardedPhysicalCellFibre_card
    (hostColour : Fin (presentation.vertexCount - 1) → Fin 3)
    (frame : Equiv.Perm (Fin 3)) (bits : Fin 3 → Bool)
    (hhostEnded : OneInThreeClauseHostPortEnded presentation clause)
    (hhostEdges : OneInThreeDiscHostEdgesProper
      presentation clause hostColour)
    (hfar : OneInThreeDiscFarColoursMatch
      presentation clause hdegree hostColour frame bits) :
    Nat.card (OneInThreeDiscGuardedPhysicalCellFibre
      presentation clause hdegree hostColour frame) =
      if OneInThree (bits 0) (bits 1) (bits 2) then 1 else 0 := by
  rw [Nat.card_congr (oneInThreeDiscGuardedPhysicalCellFibreEquiv
    presentation clause hdegree hostColour frame bits
    hhostEnded hhostEdges hfar)]
  exact oneInThreeClauseGuardedFibre_card frame bits

end Undec.Core.Holant.Problem
