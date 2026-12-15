module

public import Undec.Core.Holant.Problem.PlanarPottsProgramRecoveryAdapter
public import Undec.Core.Holant.Problem.CountingOneInThreeHardness

/-!
# Conditional named planar three-colouring completeness

The remaining geometric and semantic step is a costed exact recovery
reduction from the already proved positive one-in-three counting source
to certified planar maps. Once supplied, the named challenge-level
three-colouring anchor follows with the actual public singleton query
and recovery machines, not merely a semantic count equality.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Bridge
open Undec.Core.Holant.Reduction.Exact

/-- A supplied costed positive one-in-three to planar-map reduction
discharges the *exact* named sharp-#P-completeness anchor. Its target
map is certified planar, and its source is the entire numbered positive
one-in-three formula class. -/
theorem planarThreeColouringsSharpPComplete_of_positiveOneInThreeRecovery
    (geometric : ProgramRecovery
      PositiveOneInThreeHardness.targetEncoding
      pottsInputBitEncoding
      natBitEncoding natBitEncoding
      PositiveOneInThreeCNF.count
      planarThreeColouringCount) :
    PlanarThreeColouringsSharpPComplete := by
  intro problem
  obtain ⟨initial⟩ :=
    PositiveOneInThreeHardness.positiveOneInThreeSharpPComplete
      problem
  let combined := geometric.precomposeParsimonious initial
  exact ⟨PlanarPottsProgramRecoveryAdapter.finiteQuery combined⟩

end Undec.Core.Holant.Problem
