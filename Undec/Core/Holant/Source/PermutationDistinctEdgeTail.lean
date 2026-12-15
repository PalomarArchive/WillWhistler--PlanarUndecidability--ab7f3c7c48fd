module

public import Undec.Core.Holant.Source.PermutationNonloopEdgeContractionCycle

/-!
# Surviving signed darts of a finite injective edge family

One non-loop contraction deletes exactly the two signed darts of its
chosen edge. If a displayed edge family has injective signed darts,
every other edge and both of its darts survive with injectivity and
their old pairing unchanged. This is the carrier half of a later
branched-forest contraction trace; rotation classes remain separate.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

open Permutation

variable {edge carrier : Type*}

/-- The original signed dart of a displayed edge. -/
def signedEdgeDart
    (start finish : edge → carrier)
    (label : edge × Bool) : carrier :=
  if label.2 then finish label.1 else start label.1

/-- An unchosen edge's signed dart differs from both deleted darts of
the chosen edge. -/
theorem signedEdgeDart_ne_chosen
    (start finish : edge → carrier)
    (hinjective : Function.Injective (signedEdgeDart start finish))
    (chosen other : edge) (hne : other ≠ chosen)
    (side chosenSide : Bool) :
    signedEdgeDart start finish (other, side) ≠
      signedEdgeDart start finish (chosen, chosenSide) := by
  intro heq
  have hkey := hinjective heq
  exact hne (congrArg Prod.fst hkey)

/-- A signed dart after one selected edge has been deleted. -/
def survivingSignedEdgeDart
    [DecidableEq carrier]
    (start finish : edge → carrier)
    (hinjective : Function.Injective (signedEdgeDart start finish))
    (chosen : edge)
    (label : {other : edge // other ≠ chosen} × Bool) :
    PairSurvivor (start chosen) (finish chosen) :=
  ⟨signedEdgeDart start finish (label.1.1, label.2),
    signedEdgeDart_ne_chosen start finish hinjective
      chosen label.1.1 label.1.2 label.2 false,
    signedEdgeDart_ne_chosen start finish hinjective
      chosen label.1.1 label.1.2 label.2 true⟩

theorem survivingSignedEdgeDart_injective
    [DecidableEq carrier]
    (start finish : edge → carrier)
    (hinjective : Function.Injective (signedEdgeDart start finish))
    (chosen : edge) :
    Function.Injective
      (survivingSignedEdgeDart start finish hinjective chosen) := by
  intro first second heq
  have hval := congrArg Subtype.val heq
  have hpair := hinjective hval
  have hfirst : first.1 = second.1 :=
    Subtype.ext (congrArg Prod.fst hpair)
  have hsecond : first.2 = second.2 :=
    congrArg (fun pair : edge × Bool => pair.2) hpair
  exact Prod.ext hfirst hsecond

/-- All remaining displayed edges are still literal paired edges in
the contracted survivor system. -/
theorem survivingSignedEdgeDart_paired
    [Fintype carrier]
    [DecidableEq carrier]
    (system : PermutationSystem carrier)
    (start finish : edge → carrier)
    (hinjective : Function.Injective (signedEdgeDart start finish))
    (chosen : edge)
    (hdistinct : start chosen ≠ finish chosen)
    (hpaired : ∀ selected, system.right (start selected) = finish selected)
    (other : {other : edge // other ≠ chosen}) :
    (system.contractNonloopEdge
        (start chosen) (finish chosen) hdistinct).right
          (survivingSignedEdgeDart start finish hinjective chosen (other, false)) =
      survivingSignedEdgeDart start finish hinjective chosen (other, true) := by
  change erasePair system.right (start chosen) (finish chosen) hdistinct
      (survivingSignedEdgeDart start finish hinjective chosen (other, false)) =
    survivingSignedEdgeDart start finish hinjective chosen (other, true)
  exact PermutationSystem.erasePair_preserves_surviving_pair
    system.right (start chosen) (finish chosen) hdistinct
    (survivingSignedEdgeDart start finish hinjective chosen (other, false))
    (survivingSignedEdgeDart start finish hinjective chosen (other, true))
    (hpaired other.1)

end Undec.Core.Holant.Source
