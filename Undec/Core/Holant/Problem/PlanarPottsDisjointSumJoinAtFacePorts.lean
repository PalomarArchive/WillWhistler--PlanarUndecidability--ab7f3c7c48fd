module

public import Undec.Core.Holant.Problem.PlanarPottsDisjointSumJoin
public import Undec.Core.Holant.Problem.PlanarPottsFacePortJoin

/-!
# First bridge at named face ports

Both selected physical darts are face ports. Their predecessor
corners determine the cross-component vertex join. The exact
colouring law compares the named ports and has multiplicity one.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open scoped Classical

/-- Place two separate connected plane maps together at named face
ports, using their predecessor corners for the actual vertex join. -/
noncomputable def joinDisjointPlanarPottsInputAtFacePorts
    (left right : PlanarPottsInput)
    (leftPort : Fin left.val.dartCount)
    (rightPort : Fin right.val.dartCount) : PlanarPottsInput :=
  joinDisjointPlanarPottsInput left right
    (predecessorCorner left leftPort)
    (predecessorCorner right rightPort)

/-- A proper colouring of the bridge is exactly a pair of old
proper colourings whose named face-port colours agree. -/
theorem properThreeColouring_joinDisjointAtFacePorts_iff
    (left right : PlanarPottsInput)
    (leftPort : Fin left.val.dartCount)
    (rightPort : Fin right.val.dartCount)
    (colour : Fin (left.val.dartCount + right.val.dartCount) → Fin 3) :
    ProperThreeColouring
        (joinDisjointPlanarPottsInputAtFacePorts left right
          leftPort rightPort).val colour ↔
      ProperThreeColouring left.val
          (disjointSumColourEquiv left.val right.val (Fin 3) colour).1 ∧
        ProperThreeColouring right.val
          (disjointSumColourEquiv left.val right.val (Fin 3) colour).2 ∧
        (disjointSumColourEquiv left.val right.val (Fin 3) colour).1
            leftPort =
          (disjointSumColourEquiv left.val right.val (Fin 3) colour).2
            rightPort := by
  let pair := disjointSumColourEquiv left.val right.val (Fin 3) colour
  have hraw := properThreeColouring_disjointSum_join_iff
    left.val right.val left.property.1 right.property.1
    (predecessorCorner left leftPort)
    (predecessorCorner right rightPort) colour
  change _ ↔ _ at hraw
  constructor
  · intro h
    obtain ⟨hl, hr, heq⟩ := hraw.mp h
    have hlport := colour_predecessorCorner left pair.1 hl leftPort
    have hrport := colour_predecessorCorner right pair.2 hr rightPort
    exact ⟨hl, hr, hlport.symm.trans (heq.trans hrport)⟩
  · rintro ⟨hl, hr, heq⟩
    apply hraw.mpr
    have hlport := colour_predecessorCorner left pair.1 hl leftPort
    have hrport := colour_predecessorCorner right pair.2 hr rightPort
    exact ⟨hl, hr, hlport.trans (heq.trans hrport.symm)⟩

/-- Exact factor-one official count for the cross-component bridge
at the two displayed physical face ports. -/
theorem planarThreeColouringCount_joinDisjointAtFacePorts
    (left right : PlanarPottsInput)
    (leftPort : Fin left.val.dartCount)
    (rightPort : Fin right.val.dartCount) :
    planarThreeColouringCount
        (joinDisjointPlanarPottsInputAtFacePorts left right
          leftPort rightPort) =
      ∑ pair : (Fin left.val.dartCount → Fin 3) ×
          (Fin right.val.dartCount → Fin 3),
        if ProperThreeColouring left.val pair.1 ∧
            ProperThreeColouring right.val pair.2 ∧
              pair.1 leftPort = pair.2 rightPort then 1 else 0 := by
  classical
  rw [joinDisjointPlanarPottsInputAtFacePorts,
    planarThreeColouringCount_joinDisjoint]
  apply Finset.sum_congr rfl
  intro pair _
  have hiff :
      (ProperThreeColouring left.val pair.1 ∧
          ProperThreeColouring right.val pair.2 ∧
            pair.1 (predecessorCorner left leftPort) =
              pair.2 (predecessorCorner right rightPort)) ↔
        (ProperThreeColouring left.val pair.1 ∧
          ProperThreeColouring right.val pair.2 ∧
            pair.1 leftPort = pair.2 rightPort) := by
    constructor
    · rintro ⟨hl, hr, heq⟩
      exact ⟨hl, hr,
        (colour_predecessorCorner left pair.1 hl leftPort).symm.trans
          (heq.trans
            (colour_predecessorCorner right pair.2 hr rightPort))⟩
    · rintro ⟨hl, hr, heq⟩
      exact ⟨hl, hr,
        (colour_predecessorCorner left pair.1 hl leftPort).trans
          (heq.trans
            (colour_predecessorCorner right pair.2 hr rightPort).symm)⟩
  simp only [hiff]

end Undec.Core.Holant.Problem
