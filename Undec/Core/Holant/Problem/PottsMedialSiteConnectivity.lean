module

public import Undec.Core.Holant.Problem.PottsMedialSiteOrbitCount
public import Undec.Core.Holant.Source.MapGeneratedComponents
public import Mathlib.Tactic

/-!
# Connectivity of the medial site graph

Two site-rotation steps cross a source edge; a site step followed by a
medial wire crosses a source vertex corner. Thus a connected nonempty
source map gives one connected medial site graph.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.PottsMedial

open Undec.Core.Holant.Source
open Undec.Core.Holant.Source.Permutation

/-- The two finite permutations generating the unsplit medial site
graph on source-dart ports. -/
noncomputable def siteSystem
    (code : MapCode) (hwell : code.WellFormed) :
    PermutationSystem (Fin code.dartCount × Bool) where
  left := siteRotation (code.pairingPermutation hwell)
    hwell.2.1
  right := wirePairing (code.rotationPermutation hwell)

/-- The own and successor ports of one source dart lie on the same
site vertex. -/
private theorem connected_own_next
    (code : MapCode) (hwell : code.WellFormed)
    (dart : Fin code.dartCount) :
    (siteSystem code hwell).Connected
      (dart, false) (dart, true) := by
  apply Relation.EqvGen.rel
  left
  rfl

/-- Two site-rotation steps connect the own ports of paired darts. -/
private theorem connected_pairing
    (code : MapCode) (hwell : code.WellFormed)
    (dart : Fin code.dartCount) :
    (siteSystem code hwell).Connected
      (dart, false) (code.pairing dart, false) := by
  exact Relation.EqvGen.trans _ _ _
    (connected_own_next code hwell dart)
    (Relation.EqvGen.rel _ _
      (Or.inl rfl))

/-- A successor site port wires to the own port of the next source
dart at its vertex. -/
private theorem connected_rotation
    (code : MapCode) (hwell : code.WellFormed)
    (dart : Fin code.dartCount) :
    (siteSystem code hwell).Connected
      (dart, false) (code.rotation dart, false) := by
  exact Relation.EqvGen.trans _ _ _
    (connected_own_next code hwell dart)
    (Relation.EqvGen.rel _ _
      (Or.inr rfl))

/-- Every source generated path lifts to a medial path between the
corresponding own ports. -/
theorem connected_own_of_source
    (code : MapCode) (hwell : code.WellFormed)
    {first second : Fin code.dartCount}
    (hconnected : Relation.EqvGen code.ComponentStep
      first second) :
    (siteSystem code hwell).Connected
      (first, false) (second, false) := by
  apply eqvGen_map_of_rel (fun dart => (dart, false))
    (fun first second hstep => ?_) hconnected
  rcases hstep with hrotation | hpairing
  · rw [← hrotation]
    exact connected_rotation code hwell first
  · rw [← hpairing]
    exact connected_pairing code hwell first

/-- A connected source map produces a connected medial site graph,
including source loops and parallel edges. -/
theorem siteSystem_connected_of_source
    (code : MapCode) (hplane : code.IsPlane)
    (first second : Fin code.dartCount × Bool) :
    (siteSystem code hplane.1).Connected first second := by
  rcases first with ⟨first, firstRole⟩
  rcases second with ⟨second, secondRole⟩
  have hsource : Relation.EqvGen code.ComponentStep
      first second :=
    (code.mem_reachableFrom_iff_eqvGen hplane.1
      first second).mp (hplane.2.2.1 first second)
  have hown := connected_own_of_source code hplane.1 hsource
  cases firstRole <;> cases secondRole
  · exact hown
  · exact Relation.EqvGen.trans _ _ _ hown
      (connected_own_next code hplane.1 second)
  · exact Relation.EqvGen.trans _ _ _
      (connected_own_next code hplane.1 first).symm hown
  · exact Relation.EqvGen.trans _ _ _
      (connected_own_next code hplane.1 first).symm
      (Relation.EqvGen.trans _ _ _ hown
        (connected_own_next code hplane.1 second))

end Undec.Core.Holant.Problem.PottsMedial
