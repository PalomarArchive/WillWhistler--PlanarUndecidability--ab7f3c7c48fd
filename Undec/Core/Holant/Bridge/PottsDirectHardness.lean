module

public import Undec.Core.Holant.Bridge.PottsDirectQueryOutput
public import Undec.Core.Holant.Problem.PlanarPottsSourceTableProgram

/-!
# Complete direct encoded Potts reduction

The public map parser, numeric expansion, official planar-output serializer,
and singleton query-list machine now compose without a machine hypothesis.
The resulting `EncodedFiniteQuery` proves the exact source count from one
fixed-palette rational Holant answer. Hardness transfer retains only the
explicitly named three-colouring completeness premise.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Problem
open Undec.Core.Holant.Reduction.Exact

/-- The source map's public word can be read into its two numeric successor
tables by the certified standard TM2. -/
theorem pottsDirectTablesMachine : PottsDirectTablesMachine :=
  ⟨Potts.pottsSourceTablesWitness⟩

/-- One exact, planar, polynomial-time fixed-palette query with polynomial
query and response transcripts. -/
noncomputable def pottsDirectEncodedReduction :
    EncodedFiniteQuery
      encodePlanarPottsInput encodeNat
      (encodePlaneInput Potts.rationalPottsPresentation)
      (encodeValue Potts.rationalPottsPresentation)
      planarThreeColouringCount
      (planarHolantTarget Potts.rationalPottsPresentation) :=
  pottsDirectEncoded
    (pottsDirectQueryMachine_of_tablesMachine
      pottsDirectTablesMachine)

/-- The named planar three-colouring anchor transfers to a specific fixed
rational three-state planar bipartite Holant palette through a fully proved
encoded finite-query reduction. The anchor completeness remains explicit. -/
theorem rationalPotts_isSharpPHard
    (hanchor : PlanarThreeColouringsSharpPComplete) :
    IsSharpPHard Potts.rationalPottsPresentation :=
  isSharpPHard_of_pottsEncodedReduction
    Potts.rationalPottsPresentation hanchor
    pottsDirectEncodedReduction

end Undec.Core.Holant.Bridge
