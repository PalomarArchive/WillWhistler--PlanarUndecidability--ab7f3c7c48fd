module

public import Undec.Core.Holant.Bridge.ChallengePaletteRawRecoveryEdgeRanks

/-!
# Row-major order of recovery port frames

The raw-table port enumeration visits vertices in numeric order and, within
each vertex, ports in numeric order. Filtering by side preserves that order.
These facts are the order-theoretic input for comparing frame ranks with the
canonical `leftEdgeNumbering` equivalence.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge
open Undec.Core.Holant.Diagram

/-- Lexicographic order on a frame's vertex and port positions. -/
def frameKeyLess (first second : ℕ × (ℕ × ℕ)) : Prop :=
  first.1 < second.1 ∨
    (first.1 = second.1 ∧ first.2.1 < second.2.1)

/-- Every physical port frame appears after all earlier vertex/port pairs. -/
theorem orderedPhysicalPortFrames_sorted
    (code : LabelledCode (fun _ => Bool × ℕ)) :
    (orderedPhysicalPortFrames code).Pairwise frameKeyLess := by
  rw [orderedPhysicalPortFrames_eq_ofFn]
  rw [List.pairwise_flatten]
  constructor
  · intro row hrow
    obtain ⟨vertex, rfl⟩ := List.mem_ofFn.mp hrow
    rw [List.pairwise_ofFn]
    intro first second hlt
    exact Or.inr ⟨rfl, hlt⟩
  · rw [List.pairwise_ofFn]
    intro first second hlt firstFrame hfirst secondFrame hsecond
    obtain ⟨firstPort, rfl⟩ := List.mem_ofFn.mp hfirst
    obtain ⟨secondPort, rfl⟩ := List.mem_ofFn.mp hsecond
    exact Or.inl hlt

/-- Side filtering preserves the frame order. -/
theorem orderedSidePhysicalPortFrames_sorted (side : Bool)
    (code : LabelledCode (fun _ => Bool × ℕ)) :
    (orderedSidePhysicalPortFrames side code).Pairwise frameKeyLess := by
  rw [orderedSidePhysicalPortFrames,
    sidePhysicalPortFrames_eq_filter]
  exact (orderedPhysicalPortFrames_sorted code).filter _

end Undec.Core.Holant.Bridge
