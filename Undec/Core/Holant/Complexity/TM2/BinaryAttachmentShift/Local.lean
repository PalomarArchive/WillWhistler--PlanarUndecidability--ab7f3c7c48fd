module

public import Undec.Core.Holant.Complexity.TM2.BinaryAttachmentShift.Definition

/-!
# Local transitions for parity-selected attachment preparation

This module exposes every caller-visible transition of the seven-stack
preparation machine.  It contains no recursive execution theorem and no
asymptotic bound.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryAttachmentShift

open Turing

/-! ## Stack representation equations -/

@[simp]
theorem workStacks_update_input
    (input replacement packedReverse packed
      vertexReverse boundaryReverse entryReverse output :
      List Bool) :
    Function.update
        (workStacks input packedReverse packed
          vertexReverse boundaryReverse entryReverse output)
        .input replacement =
      workStacks replacement packedReverse packed
        vertexReverse boundaryReverse entryReverse output := by
  funext stack
  cases stack <;> simp [workStacks]

@[simp]
theorem workStacks_update_packedReverse
    (input packedReverse replacement packed
      vertexReverse boundaryReverse entryReverse output :
      List Bool) :
    Function.update
        (workStacks input packedReverse packed
          vertexReverse boundaryReverse entryReverse output)
        .packedReverse replacement =
      workStacks input replacement packed
        vertexReverse boundaryReverse entryReverse output := by
  funext stack
  cases stack <;> simp [workStacks]

@[simp]
theorem workStacks_update_packed
    (input packedReverse packed replacement
      vertexReverse boundaryReverse entryReverse output :
      List Bool) :
    Function.update
        (workStacks input packedReverse packed
          vertexReverse boundaryReverse entryReverse output)
        .packed replacement =
      workStacks input packedReverse replacement
        vertexReverse boundaryReverse entryReverse output := by
  funext stack
  cases stack <;> simp [workStacks]

@[simp]
theorem workStacks_update_vertexReverse
    (input packedReverse packed vertexReverse replacement
      boundaryReverse entryReverse output :
      List Bool) :
    Function.update
        (workStacks input packedReverse packed
          vertexReverse boundaryReverse entryReverse output)
        .vertexReverse replacement =
      workStacks input packedReverse packed replacement
        boundaryReverse entryReverse output := by
  funext stack
  cases stack <;> simp [workStacks]

@[simp]
theorem workStacks_update_boundaryReverse
    (input packedReverse packed vertexReverse
      boundaryReverse replacement entryReverse output :
      List Bool) :
    Function.update
        (workStacks input packedReverse packed
          vertexReverse boundaryReverse entryReverse output)
        .boundaryReverse replacement =
      workStacks input packedReverse packed vertexReverse
        replacement entryReverse output := by
  funext stack
  cases stack <;> simp [workStacks]

@[simp]
theorem workStacks_update_entryReverse
    (input packedReverse packed vertexReverse
      boundaryReverse entryReverse replacement output :
      List Bool) :
    Function.update
        (workStacks input packedReverse packed
          vertexReverse boundaryReverse entryReverse output)
        .entryReverse replacement =
      workStacks input packedReverse packed vertexReverse
        boundaryReverse replacement output := by
  funext stack
  cases stack <;> simp [workStacks]

@[simp]
theorem workStacks_update_output
    (input packedReverse packed vertexReverse
      boundaryReverse entryReverse output replacement :
      List Bool) :
    Function.update
        (workStacks input packedReverse packed
          vertexReverse boundaryReverse entryReverse output)
        .output replacement =
      workStacks input packedReverse packed vertexReverse
        boundaryReverse entryReverse replacement := by
  funext stack
  cases stack <;> simp [workStacks]

/-! ## Outer product frame -/

theorem step_outerToken_payload
    (buffer : State)
    (bit : Bool)
    (remaining packedReverse packed vertexReverse
      boundaryReverse entryReverse output : List Bool) :
    machine.step
        (cfg .outerToken buffer
          (false :: bit :: remaining)
          packedReverse packed vertexReverse
          boundaryReverse entryReverse output) =
      some
        (cfg .outerPayload (some false)
          (bit :: remaining)
          packedReverse packed vertexReverse
          boundaryReverse entryReverse output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, machine, program, cfg,
    workStacks, store]
  rfl

theorem step_outerPayload
    (buffer : State)
    (bit : Bool)
    (remaining packedReverse packed vertexReverse
      boundaryReverse entryReverse output : List Bool) :
    machine.step
        (cfg .outerPayload buffer
          (bit :: remaining)
          packedReverse packed vertexReverse
          boundaryReverse entryReverse output) =
      some
        (cfg .outerToken (some bit)
          remaining (bit :: packedReverse) packed
          vertexReverse boundaryReverse entryReverse output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, machine, program, cfg,
    workStacks, store]
  rfl

theorem step_outerToken_delimiter
    (buffer : State)
    (remaining packedReverse packed vertexReverse
      boundaryReverse entryReverse output : List Bool) :
    machine.step
        (cfg .outerToken buffer
          (true :: remaining)
          packedReverse packed vertexReverse
          boundaryReverse entryReverse output) =
      some
        (cfg .restorePacked (some true)
          remaining packedReverse packed vertexReverse
          boundaryReverse entryReverse output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, machine, program, cfg,
    workStacks, store]
  rfl

/-! ## Restore and parse the retained offset pair -/

theorem step_restorePacked_cons
    (buffer : State)
    (bit : Bool)
    (remaining input packed vertexReverse
      boundaryReverse entryReverse output : List Bool) :
    machine.step
        (cfg .restorePacked buffer input
          (bit :: remaining) packed vertexReverse
          boundaryReverse entryReverse output) =
      some
        (cfg .restorePacked (some bit) input
          remaining (bit :: packed) vertexReverse
          boundaryReverse entryReverse output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, machine, program, cfg,
    workStacks, store]
  rfl

theorem step_restorePacked_nil
    (buffer : State)
    (input packed vertexReverse boundaryReverse
      entryReverse output : List Bool) :
    machine.step
        (cfg .restorePacked buffer input []
          packed vertexReverse boundaryReverse
          entryReverse output) =
      some
        (cfg .innerToken none input [] packed
          vertexReverse boundaryReverse entryReverse output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, machine, program, cfg,
    workStacks, store]
  rfl

theorem step_innerToken_payload
    (buffer : State)
    (bit : Bool)
    (remaining input packedReverse vertexReverse
      boundaryReverse entryReverse output : List Bool) :
    machine.step
        (cfg .innerToken buffer input packedReverse
          (false :: bit :: remaining) vertexReverse
          boundaryReverse entryReverse output) =
      some
        (cfg .innerPayload (some false) input packedReverse
          (bit :: remaining) vertexReverse
          boundaryReverse entryReverse output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, machine, program, cfg,
    workStacks, store]
  rfl

theorem step_innerPayload
    (buffer : State)
    (bit : Bool)
    (remaining input packedReverse vertexReverse
      boundaryReverse entryReverse output : List Bool) :
    machine.step
        (cfg .innerPayload buffer input packedReverse
          (bit :: remaining) vertexReverse
          boundaryReverse entryReverse output) =
      some
        (cfg .innerToken (some bit) input packedReverse
          remaining (bit :: vertexReverse)
          boundaryReverse entryReverse output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, machine, program, cfg,
    workStacks, store]
  rfl

theorem step_innerToken_delimiter
    (buffer : State)
    (remaining input packedReverse vertexReverse
      boundaryReverse entryReverse output : List Bool) :
    machine.step
        (cfg .innerToken buffer input packedReverse
          (true :: remaining) vertexReverse
          boundaryReverse entryReverse output) =
      some
        (cfg .moveBoundary (some true) input packedReverse
          remaining vertexReverse boundaryReverse
          entryReverse output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, machine, program, cfg,
    workStacks, store]
  rfl

theorem step_moveBoundary_cons
    (buffer : State)
    (bit : Bool)
    (remaining input packedReverse vertexReverse
      boundaryReverse entryReverse output : List Bool) :
    machine.step
        (cfg .moveBoundary buffer input packedReverse
          (bit :: remaining) vertexReverse
          boundaryReverse entryReverse output) =
      some
        (cfg .moveBoundary (some bit) input packedReverse
          remaining vertexReverse (bit :: boundaryReverse)
          entryReverse output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, machine, program, cfg,
    workStacks, store]
  rfl

theorem step_moveBoundary_nil
    (buffer : State)
    (input packedReverse vertexReverse boundaryReverse
      entryReverse output : List Bool) :
    machine.step
        (cfg .moveBoundary buffer input packedReverse []
          vertexReverse boundaryReverse entryReverse output) =
      some
        (cfg .entryHead none input packedReverse []
          vertexReverse boundaryReverse entryReverse output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, machine, program, cfg,
    workStacks, store]
  rfl

/-! ## Entry parity and order-preserving copy -/

theorem step_entryHead_nil
    (buffer : State)
    (packedReverse packed vertexReverse boundaryReverse
      entryReverse output : List Bool) :
    machine.step
        (cfg .entryHead buffer [] packedReverse packed
          vertexReverse boundaryReverse entryReverse output) =
      some
        (cfg .restoreEntryVertex none [] packedReverse packed
          vertexReverse boundaryReverse entryReverse output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, machine, program, cfg,
    workStacks, store]
  rfl

theorem step_entryHead_even
    (buffer : State)
    (remaining packedReverse packed vertexReverse
      boundaryReverse entryReverse output : List Bool) :
    machine.step
        (cfg .entryHead buffer (false :: remaining)
          packedReverse packed vertexReverse
          boundaryReverse entryReverse output) =
      some
        (cfg .moveEntryVertex (some false) remaining
          packedReverse packed vertexReverse boundaryReverse
          (false :: entryReverse) output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, machine, program, cfg,
    workStacks, store]
  rfl

theorem step_entryHead_odd
    (buffer : State)
    (remaining packedReverse packed vertexReverse
      boundaryReverse entryReverse output : List Bool) :
    machine.step
        (cfg .entryHead buffer (true :: remaining)
          packedReverse packed vertexReverse
          boundaryReverse entryReverse output) =
      some
        (cfg .moveEntryBoundary (some true) remaining
          packedReverse packed vertexReverse boundaryReverse
          (true :: entryReverse) output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, machine, program, cfg,
    workStacks, store]
  rfl

theorem step_moveEntryVertex_cons
    (buffer : State)
    (bit : Bool)
    (remaining packedReverse packed vertexReverse
      boundaryReverse entryReverse output : List Bool) :
    machine.step
        (cfg .moveEntryVertex buffer (bit :: remaining)
          packedReverse packed vertexReverse
          boundaryReverse entryReverse output) =
      some
        (cfg .moveEntryVertex (some bit) remaining
          packedReverse packed vertexReverse boundaryReverse
          (bit :: entryReverse) output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, machine, program, cfg,
    workStacks, store]
  rfl

theorem step_moveEntryVertex_nil
    (buffer : State)
    (packedReverse packed vertexReverse boundaryReverse
      entryReverse output : List Bool) :
    machine.step
        (cfg .moveEntryVertex buffer [] packedReverse packed
          vertexReverse boundaryReverse entryReverse output) =
      some
        (cfg .restoreEntryVertex none [] packedReverse packed
          vertexReverse boundaryReverse entryReverse output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, machine, program, cfg,
    workStacks, store]
  rfl

theorem step_moveEntryBoundary_cons
    (buffer : State)
    (bit : Bool)
    (remaining packedReverse packed vertexReverse
      boundaryReverse entryReverse output : List Bool) :
    machine.step
        (cfg .moveEntryBoundary buffer (bit :: remaining)
          packedReverse packed vertexReverse
          boundaryReverse entryReverse output) =
      some
        (cfg .moveEntryBoundary (some bit) remaining
          packedReverse packed vertexReverse boundaryReverse
          (bit :: entryReverse) output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, machine, program, cfg,
    workStacks, store]
  rfl

theorem step_moveEntryBoundary_nil
    (buffer : State)
    (packedReverse packed vertexReverse boundaryReverse
      entryReverse output : List Bool) :
    machine.step
        (cfg .moveEntryBoundary buffer [] packedReverse packed
          vertexReverse boundaryReverse entryReverse output) =
      some
        (cfg .restoreEntryBoundary none [] packedReverse packed
          vertexReverse boundaryReverse entryReverse output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, machine, program, cfg,
    workStacks, store]
  rfl

theorem step_restoreEntryVertex_cons
    (buffer : State)
    (bit : Bool)
    (remaining packedReverse packed vertexReverse
      boundaryReverse output : List Bool) :
    machine.step
        (cfg .restoreEntryVertex buffer [] packedReverse packed
          vertexReverse boundaryReverse (bit :: remaining)
          output) =
      some
        (cfg .restoreEntryVertex (some bit) [] packedReverse
          packed vertexReverse boundaryReverse remaining
          (bit :: output)) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, machine, program, cfg,
    workStacks, store]
  rfl

theorem step_restoreEntryVertex_nil
    (buffer : State)
    (packedReverse packed vertexReverse boundaryReverse
      output : List Bool) :
    machine.step
        (cfg .restoreEntryVertex buffer [] packedReverse packed
          vertexReverse boundaryReverse [] output) =
      some
        (cfg .emitVertex none [] packedReverse packed
          vertexReverse boundaryReverse [] (true :: output)) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, machine, program, cfg,
    workStacks, store]
  rfl

theorem step_restoreEntryBoundary_cons
    (buffer : State)
    (bit : Bool)
    (remaining packedReverse packed vertexReverse
      boundaryReverse output : List Bool) :
    machine.step
        (cfg .restoreEntryBoundary buffer [] packedReverse packed
          vertexReverse boundaryReverse (bit :: remaining)
          output) =
      some
        (cfg .restoreEntryBoundary (some bit) [] packedReverse
          packed vertexReverse boundaryReverse remaining
          (bit :: output)) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, machine, program, cfg,
    workStacks, store]
  rfl

theorem step_restoreEntryBoundary_nil
    (buffer : State)
    (packedReverse packed vertexReverse boundaryReverse
      output : List Bool) :
    machine.step
        (cfg .restoreEntryBoundary buffer [] packedReverse packed
          vertexReverse boundaryReverse [] output) =
      some
        (cfg .emitBoundary none [] packedReverse packed
          vertexReverse boundaryReverse [] (true :: output)) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, machine, program, cfg,
    workStacks, store]
  rfl

/-! ## Selected offset framing and cleanup -/

theorem step_emitVertex_cons
    (buffer : State)
    (bit : Bool)
    (remaining packedReverse packed boundaryReverse output :
      List Bool) :
    machine.step
        (cfg .emitVertex buffer [] packedReverse packed
          (bit :: remaining) boundaryReverse [] output) =
      some
        (cfg .emitVertex (some bit) [] packedReverse packed
          remaining boundaryReverse []
          (false :: bit :: output)) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, machine, program, cfg,
    workStacks, store]
  rfl

theorem step_emitVertex_nil
    (buffer : State)
    (packedReverse packed boundaryReverse output :
      List Bool) :
    machine.step
        (cfg .emitVertex buffer [] packedReverse packed
          [] boundaryReverse [] output) =
      some
        (cfg .dropBoundary none [] packedReverse packed
          [] boundaryReverse [] (false :: false :: output)) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, machine, program, cfg,
    workStacks, store]
  rfl

theorem step_emitBoundary_cons
    (buffer : State)
    (bit : Bool)
    (remaining packedReverse packed vertexReverse output :
      List Bool) :
    machine.step
        (cfg .emitBoundary buffer [] packedReverse packed
          vertexReverse (bit :: remaining) [] output) =
      some
        (cfg .emitBoundary (some bit) [] packedReverse packed
          vertexReverse remaining []
          (false :: bit :: output)) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, machine, program, cfg,
    workStacks, store]
  rfl

theorem step_emitBoundary_nil
    (buffer : State)
    (packedReverse packed vertexReverse output :
      List Bool) :
    machine.step
        (cfg .emitBoundary buffer [] packedReverse packed
          vertexReverse [] [] output) =
      some
        (cfg .dropVertex none [] packedReverse packed
          vertexReverse [] [] (false :: false :: output)) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, machine, program, cfg,
    workStacks, store]
  rfl

theorem step_dropVertex_cons
    (buffer : State)
    (bit : Bool)
    (remaining output : List Bool) :
    machine.step
        (cfg .dropVertex buffer [] [] []
          (bit :: remaining) [] [] output) =
      some
        (cfg .dropVertex (some bit) [] [] []
          remaining [] [] output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, machine, program, cfg,
    workStacks, store]
  rfl

theorem step_dropVertex_nil
    (buffer : State)
    (output : List Bool) :
    machine.step
        (cfg .dropVertex buffer [] [] [] [] [] [] output) =
      some (Turing.haltList machine output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, Turing.haltList,
    machine, program, cfg, workStacks, store]
  congr 2
  funext stack
  cases stack <;> rfl

theorem step_dropBoundary_cons
    (buffer : State)
    (bit : Bool)
    (remaining output : List Bool) :
    machine.step
        (cfg .dropBoundary buffer [] [] [] []
          (bit :: remaining) [] output) =
      some
        (cfg .dropBoundary (some bit) [] [] [] []
          remaining [] output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, machine, program, cfg,
    workStacks, store]
  rfl

theorem step_dropBoundary_nil
    (buffer : State)
    (output : List Bool) :
    machine.step
        (cfg .dropBoundary buffer [] [] [] [] [] [] output) =
      some (Turing.haltList machine output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, Turing.haltList,
    machine, program, cfg, workStacks, store]
  congr 2
  funext stack
  cases stack <;> rfl

end Undec.Core.Holant.Complexity.TM2BinaryAttachmentShift
