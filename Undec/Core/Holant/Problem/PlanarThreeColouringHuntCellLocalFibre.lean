module

public import Undec.Core.Holant.Problem.PlanarThreeColouringHuntTwoCellMarkedBoundary
public import Undec.Core.Holant.Problem.PlanarThreeColouringHuntMarkedCellFibre
public import Undec.Core.Holant.Problem.PlanarThreeColouringFourPortCellAttachment

/-!
# Uniform local fibre for every Hunt grid cell

The optional mark selects either the 64-dart weak crossover or the
66-dart cell carrying the source edge. This theorem packages their
kernel-checked fixed-boundary counts in exactly the form required by
the four-port physical schedule.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open scoped Classical

private theorem forall_fin_four_iff (predicate : Fin 4 → Prop) :
    (∀ index, predicate index) ↔
      predicate 0 ∧ predicate 1 ∧ predicate 2 ∧ predicate 3 := by
  constructor
  · intro h
    exact ⟨h 0, h 1, h 2, h 3⟩
  · rintro ⟨h0, h1, h2, h3⟩ index
    fin_cases index <;> assumption

/-- Every marked or unmarked physical cell has exactly two proper
extensions of an accepted W,N,E,S colouring and none otherwise. -/
theorem huntOptionalMarkedCell_localFibre_card
    (marked : Bool) (boundary : Fin 4 → Fin 3) :
    Nat.card {colour : Fin (huntOptionalMarkedCellInput marked).val.dartCount → Fin 3 //
      ProperThreeColouring (huntOptionalMarkedCellInput marked).val colour ∧
        ∀ index : Fin 4,
          colour (huntOptionalMarkedCellPort marked index) = boundary index} =
      if crossingBoundaryAccepted marked boundary then 2 else 0 := by
  classical
  cases marked with
  | false =>
      let fibres :
          {colour : Fin 64 → Fin 3 //
            ProperThreeColouring huntWeakCrossoverCode colour ∧
              ∀ index : Fin 4,
                colour (huntWeakCrossoverPort index) = boundary index} ≃
            HuntWeakPhysicalBoundaryFibre
              (boundary 0) (boundary 1) (boundary 2) (boundary 3) :=
        Equiv.subtypeEquiv (Equiv.refl _) (fun colour => by
          simp only [forall_fin_four_iff]
          rfl)
      change Nat.card {colour : Fin 64 → Fin 3 //
        ProperThreeColouring huntWeakCrossoverCode colour ∧
          ∀ index : Fin 4,
            colour (huntWeakCrossoverPort index) = boundary index} = _
      rw [Nat.card_congr fibres, Nat.card_eq_fintype_card,
        huntWeakPhysicalBoundaryFibre_card]
      simp [crossingBoundaryAccepted, eq_comm]
  | true =>
      let fibres :
          {colour : Fin 66 → Fin 3 //
            ProperThreeColouring huntMarkedCellCode colour ∧
              ∀ index : Fin 4,
                colour (huntMarkedCellPort index) = boundary index} ≃
            HuntMarkedPhysicalBoundaryFibre
              (boundary 0) (boundary 1) (boundary 2) (boundary 3) :=
        Equiv.subtypeEquiv (Equiv.refl _) (fun colour => by
          simp only [forall_fin_four_iff]
          rfl)
      change Nat.card {colour : Fin 66 → Fin 3 //
        ProperThreeColouring huntMarkedCellCode colour ∧
          ∀ index : Fin 4,
            colour (huntMarkedCellPort index) = boundary index} = _
      rw [Nat.card_congr fibres, Nat.card_eq_fintype_card,
        huntMarkedPhysicalBoundaryFibre_card]
      simp [crossingBoundaryAccepted, eq_comm]

/-- A physical four-port attachment inherits the local 2/0 law as
soon as its named cell ports are the literal Hunt exterior ports.
The host geometry and its four joining sites are separate resources. -/
theorem huntCellAttachment_localFibre_card
    {host : PlanarPottsInput} (marked : Bool)
    (data : FourPortCellAttachment host
      (huntOptionalMarkedCellInput marked))
    (hport : data.cellPort = huntOptionalMarkedCellPort marked)
    (boundary : Fin 4 → Fin 3) :
    Nat.card {colour : Fin (huntOptionalMarkedCellInput marked).val.dartCount → Fin 3 //
      ProperThreeColouring (huntOptionalMarkedCellInput marked).val colour ∧
        ∀ index : Fin 4,
          colour (data.cellPort index) = boundary index} =
      if crossingBoundaryAccepted marked boundary then 2 else 0 := by
  simpa only [hport] using
    huntOptionalMarkedCell_localFibre_card marked boundary

/-- For an actual certified four-port Hunt attachment, the official
colouring count is twice the number of old host colourings accepted
by the crossing relation and optional source-edge inequality. -/
theorem huntCellAttachment_count_filtered
    {host : PlanarPottsInput} (marked : Bool)
    (data : FourPortCellAttachment host
      (huntOptionalMarkedCellInput marked))
    (hport : data.cellPort = huntOptionalMarkedCellPort marked) :
    planarThreeColouringCount data.finalInput =
      2 * ∑ hostColour : Fin host.val.dartCount → Fin 3,
        if ProperThreeColouring host.val hostColour ∧
            crossingBoundaryAccepted marked
              (fun index => hostColour (data.hostPort index))
        then 1 else 0 := by
  classical
  exact data.count_final_two_filtered
    (crossingBoundaryAccepted marked)
    (huntCellAttachment_localFibre_card marked data hport)

end Undec.Core.Holant.Problem
