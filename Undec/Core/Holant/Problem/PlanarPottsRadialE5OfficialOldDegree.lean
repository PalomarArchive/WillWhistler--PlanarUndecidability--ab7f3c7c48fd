module

public import Undec.Core.Holant.Problem.PlanarPottsRadialE5CompactOldDegree
public import Undec.Core.Holant.Problem.PlanarPottsRadialE5SelectedDartIdentity
public import Undec.Core.Holant.Problem.PlanarPottsRadialE5BlueVertexOrbit
public import Undec.Core.Holant.Problem.PlanarPottsRadialE5OldOrbitCoverage
public import Undec.Core.Holant.Source.PermutationWalk
public import Undec.Core.Holant.Source.PermutationInjectiveOrbitReflection

/-!
# Selected degree at old vertices of the official E5 graph

Red subdivision retains every old rotation entry and the selected
status of every old dart. We transfer the compact main and joined-leaf
degree calculations to the official sorted occurrence graph.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open Undec.Core.Holant.Source.Permutation

theorem radialE5OldDart_rotation
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (dart : Fin (radialSourceJoinedMap source.val source.property.1
      k hk).dartCount) :
    (radialSourceE5Input source k hk).val.rotation
        (radialE5OldDart source k hk dart) =
      radialE5OldDart source k hk
        ((radialSourceJoinedMap source.val source.property.1
          k hk).rotation dart) := by
  let hplane := radialSourceJoinedMap_isPlane_of_source
    source.val source.property k hk
  let extra := pottsE5RedPathLength k source.val.edgeCount - 1
  change (radialSourceJoinedRedSubdivisionState source.val
      source.property.1 k hk hplane extra).input.val.rotation
        ((radialSourceJoinedRedSubdivisionState source.val
          source.property.1 k hk hplane extra).oldDart dart) =
      (radialSourceJoinedRedSubdivisionState source.val
        source.property.1 k hk hplane extra).oldDart
          ((radialSourceJoinedMap source.val source.property.1
            k hk).rotation dart)
  exact radialSourceJoinedRedSubdivision_rotation_old
    source.val source.property.1 k hk hplane extra dart

private theorem radialE5OldDart_injective
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k) :
    Function.Injective (radialE5OldDart source k hk) := by
  intro first second heq
  apply Fin.ext
  have hval := congrArg Fin.val heq
  simpa only [radialE5OldDart_val] using hval

theorem radialE5OldDart_sameCycle_of_compact
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (first second : Fin (radialSourceJoinedMap source.val
      source.property.1 k hk).dartCount)
    (hsame : ((radialE5CompactInput source k hk).val.rotationPermutation
      (radialE5CompactInput source k hk).property.1).SameCycle
        first second) :
    ((radialSourceE5Input source k hk).val.rotationPermutation
      (radialSourceE5Input source k hk).property.1).SameCycle
        (radialE5OldDart source k hk first)
        (radialE5OldDart source k hk second) := by
  let compactRotation :=
    (radialE5CompactInput source k hk).val.rotationPermutation
      (radialE5CompactInput source k hk).property.1
  let outputRotation :=
    (radialSourceE5Input source k hk).val.rotationPermutation
      (radialSourceE5Input source k hk).property.1
  have hwalk := (Permutation.eqvGen_orbitStep_iff_sameCycle
    compactRotation first second).mpr hsame
  apply (Permutation.eqvGen_orbitStep_iff_sameCycle
    outputRotation _ _).mp
  apply Permutation.eqvGen_map_of_rel
    (radialE5OldDart source k hk) _ hwalk
  intro a b hab
  apply Relation.EqvGen.rel
  change outputRotation (radialE5OldDart source k hk a) =
    radialE5OldDart source k hk b
  rw [show outputRotation (radialE5OldDart source k hk a) =
    radialE5OldDart source k hk
      ((radialSourceJoinedMap source.val source.property.1
        k hk).rotation a) from
    radialE5OldDart_rotation source k hk a]
  exact congrArg (radialE5OldDart source k hk) hab

theorem radialE5OldDart_orbit_of_compact
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (first second : Fin (radialSourceJoinedMap source.val
      source.property.1 k hk).dartCount)
    (heq : canonicalOrbitIndex
        ((radialE5CompactInput source k hk).val.rotationPermutation
          (radialE5CompactInput source k hk).property.1) first =
      canonicalOrbitIndex
        ((radialE5CompactInput source k hk).val.rotationPermutation
          (radialE5CompactInput source k hk).property.1) second) :
    canonicalOrbitIndex
        ((radialSourceE5Input source k hk).val.rotationPermutation
          (radialSourceE5Input source k hk).property.1)
        (radialE5OldDart source k hk first) =
      canonicalOrbitIndex
        ((radialSourceE5Input source k hk).val.rotationPermutation
          (radialSourceE5Input source k hk).property.1)
        (radialE5OldDart source k hk second) := by
  apply (canonicalOrbitIndex_eq_iff_sameCycle _ _ _).mpr
  exact radialE5OldDart_sameCycle_of_compact source k hk first second
    ((canonicalOrbitIndex_eq_iff_sameCycle _ _ _).mp heq)

private theorem radialE5Old_selectedOrbit_card_eq_of_coverage
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (verticalTiles : Finset (Fin source.val.edgeCount))
    (base : Fin (radialSourceJoinedMap source.val source.property.1
      k hk).dartCount)
    (hcoverage : ∀ dart : Fin
      (radialSourceE5Input source k hk).val.dartCount,
      canonicalOrbitIndex
          ((radialSourceE5Input source k hk).val.rotationPermutation
            (radialSourceE5Input source k hk).property.1) dart =
        canonicalOrbitIndex
          ((radialSourceE5Input source k hk).val.rotationPermutation
            (radialSourceE5Input source k hk).property.1)
          (radialE5OldDart source k hk base) →
      ∃ old, dart = radialE5OldDart source k hk old)
    (hreflect : ∀ old : Fin
      (radialSourceJoinedMap source.val source.property.1
        k hk).dartCount,
      canonicalOrbitIndex
          ((radialSourceE5Input source k hk).val.rotationPermutation
            (radialSourceE5Input source k hk).property.1)
          (radialE5OldDart source k hk old) =
        canonicalOrbitIndex
          ((radialSourceE5Input source k hk).val.rotationPermutation
            (radialSourceE5Input source k hk).property.1)
          (radialE5OldDart source k hk base) →
      canonicalOrbitIndex
          ((radialE5CompactInput source k hk).val.rotationPermutation
            (radialE5CompactInput source k hk).property.1) old =
        canonicalOrbitIndex
          ((radialE5CompactInput source k hk).val.rotationPermutation
            (radialE5CompactInput source k hk).property.1) base) :
    ((pairedDartSelection (radialSourceE5Input source k hk)
      (selectedSortedRepresentativeDarts
        (radialSourceE5Input source k hk)
        (radialE5EdgesOfVerticalTiles source k hk verticalTiles))).filter
      (fun dart => canonicalOrbitIndex
        ((radialSourceE5Input source k hk).val.rotationPermutation
          (radialSourceE5Input source k hk).property.1) dart =
        canonicalOrbitIndex
          ((radialSourceE5Input source k hk).val.rotationPermutation
            (radialSourceE5Input source k hk).property.1)
          (radialE5OldDart source k hk base))).card =
    ((radialE5CompactSelectedDarts source k hk verticalTiles).filter
      (fun old => canonicalOrbitIndex
        ((radialE5CompactInput source k hk).val.rotationPermutation
          (radialE5CompactInput source k hk).property.1) old =
        canonicalOrbitIndex
          ((radialE5CompactInput source k hk).val.rotationPermutation
            (radialE5CompactInput source k hk).property.1) base)).card := by
  let outputSelected := pairedDartSelection
    (radialSourceE5Input source k hk)
    (selectedSortedRepresentativeDarts
      (radialSourceE5Input source k hk)
      (radialE5EdgesOfVerticalTiles source k hk verticalTiles))
  let compactSelected := radialE5CompactSelectedDarts
    source k hk verticalTiles
  let outputPred : Fin (radialSourceE5Input source k hk).val.dartCount →
      Prop := fun dart => canonicalOrbitIndex
    ((radialSourceE5Input source k hk).val.rotationPermutation
      (radialSourceE5Input source k hk).property.1) dart =
    canonicalOrbitIndex
      ((radialSourceE5Input source k hk).val.rotationPermutation
        (radialSourceE5Input source k hk).property.1)
      (radialE5OldDart source k hk base)
  let compactPred : Fin (radialSourceJoinedMap source.val
      source.property.1 k hk).dartCount → Prop := fun old =>
    canonicalOrbitIndex
      ((radialE5CompactInput source k hk).val.rotationPermutation
        (radialE5CompactInput source k hk).property.1) old =
    canonicalOrbitIndex
      ((radialE5CompactInput source k hk).val.rotationPermutation
        (radialE5CompactInput source k hk).property.1) base
  letI : DecidablePred outputPred := by
    intro dart
    dsimp [outputPred]
    infer_instance
  letI : DecidablePred compactPred := by
    intro old
    dsimp [compactPred]
    infer_instance
  have hselected (old) :
      radialE5OldDart source k hk old ∈ outputSelected ↔
        old ∈ compactSelected :=
    ⟨radialE5CompactSelectedDarts_of_official_old
      source k hk verticalTiles old,
     radialE5OfficialSelectedDart_old_of_compact
      source k hk verticalTiles old⟩
  have hpredForward (old) : compactPred old →
      outputPred (radialE5OldDart source k hk old) :=
    radialE5OldDart_orbit_of_compact source k hk old base
  have hset : outputSelected.filter outputPred =
      (compactSelected.filter compactPred).image
        (radialE5OldDart source k hk) := by
    ext dart
    constructor
    · intro hmem
      have hchosen := (Finset.mem_filter.mp hmem).1
      have horbit := (Finset.mem_filter.mp hmem).2
      obtain ⟨old, rfl⟩ := hcoverage dart horbit
      apply Finset.mem_image.mpr
      exact ⟨old, Finset.mem_filter.mpr
        ⟨(hselected old).mp hchosen, hreflect old horbit⟩, rfl⟩
    · intro hmem
      obtain ⟨old, hold, rfl⟩ := Finset.mem_image.mp hmem
      exact Finset.mem_filter.mpr
        ⟨(hselected old).mpr (Finset.mem_filter.mp hold).1,
          hpredForward old (Finset.mem_filter.mp hold).2⟩
  have hcard : (outputSelected.filter outputPred).card =
      (compactSelected.filter compactPred).card := by
    rw [hset]
    exact Finset.card_image_of_injective _
      (radialE5OldDart_injective source k hk)
  change (outputSelected.filter outputPred).card =
    (compactSelected.filter compactPred).card
  exact hcard

/-- Every old compact rotation vertex has two selected edge ends,
whether it is a tile vertex or a joined boundary-leaf vertex. -/
theorem radialE5CompactOld_selectedOrbit_card_two
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (verticalTiles : Finset (Fin source.val.edgeCount))
    (old : Fin (radialSourceJoinedMap source.val source.property.1
      k hk).dartCount) :
    ((radialE5CompactSelectedDarts source k hk verticalTiles).filter
      (fun dart => canonicalOrbitIndex
        ((radialE5CompactInput source k hk).val.rotationPermutation
          (radialE5CompactInput source k hk).property.1) dart =
        canonicalOrbitIndex
          ((radialE5CompactInput source k hk).val.rotationPermutation
            (radialE5CompactInput source k hk).property.1) old)).card = 2 := by
  let code := source.val
  let hwell := source.property.1
  let rotation :=
    (radialE5CompactInput source k hk).val.rotationPermutation
      (radialE5CompactInput source k hk).property.1
  cases hclass : radialChosenCompactDartClass
    code hwell k hk old with
  | inl point =>
      rcases point with ⟨representative, slot⟩
      let tile := radialRepresentativeNumbering code hwell representative
      let base := radialJoinedBlueSlotDart code hwell k hk tile slot 0
      have hbaseClass : radialChosenCompactDartClass
          code hwell k hk base = .inl (representative, slot) := by
        simp only [base, tile,
          radialChosenCompactDartClass_blueSlot,
          Equiv.symm_apply_apply]
      have hsame : rotation.SameCycle old base := by
        apply radialChosenCompactDartClass_fibre_sameCycle
          code hwell k hk
        rw [hclass, hbaseClass]
      have hindex : canonicalOrbitIndex rotation old =
          canonicalOrbitIndex rotation base :=
        (canonicalOrbitIndex_eq_iff_sameCycle rotation old base).mpr
          hsame
      simpa only [rotation, base, hindex] using
        (radialE5CompactMain_selectedOrbit_card_two
          source k hk verticalTiles tile slot)
  | inr site =>
      let base := radialIndexedTilePortLeaf code hwell k hk
        (radialChosenLeafLeftPort code hwell k site)
      have hbaseClass : radialChosenCompactDartClass
          code hwell k hk base = .inr site := by
        simp only [base, radialChosenCompactDartClass_leaf,
          radialChosenLeafSiteOfPort_left]
      have hsame : rotation.SameCycle old base := by
        apply radialChosenCompactDartClass_fibre_sameCycle
          code hwell k hk
        rw [hclass, hbaseClass]
      have hindex : canonicalOrbitIndex rotation old =
          canonicalOrbitIndex rotation base :=
        (canonicalOrbitIndex_eq_iff_sameCycle rotation old base).mpr
          hsame
      simpa only [rotation, base, hindex] using
        (radialE5CompactJoinedLeaf_selectedOrbit_card_two
          source k hk verticalTiles site)

/-- Rotation-orbit equivalence between old darts is reflected through
the injective red-subdivision embedding. -/
theorem radialE5OldDart_orbit_reflect
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (first second : Fin (radialSourceJoinedMap source.val
      source.property.1 k hk).dartCount)
    (heq : canonicalOrbitIndex
        ((radialSourceE5Input source k hk).val.rotationPermutation
          (radialSourceE5Input source k hk).property.1)
        (radialE5OldDart source k hk first) =
      canonicalOrbitIndex
        ((radialSourceE5Input source k hk).val.rotationPermutation
          (radialSourceE5Input source k hk).property.1)
        (radialE5OldDart source k hk second)) :
    canonicalOrbitIndex
        ((radialE5CompactInput source k hk).val.rotationPermutation
          (radialE5CompactInput source k hk).property.1) first =
      canonicalOrbitIndex
        ((radialE5CompactInput source k hk).val.rotationPermutation
          (radialE5CompactInput source k hk).property.1) second := by
  let compactRotation :=
    (radialE5CompactInput source k hk).val.rotationPermutation
      (radialE5CompactInput source k hk).property.1
  let outputRotation :=
    (radialSourceE5Input source k hk).val.rotationPermutation
      (radialSourceE5Input source k hk).property.1
  have hcommute (old) : radialE5OldDart source k hk
      (compactRotation old) =
        outputRotation (radialE5OldDart source k hk old) := by
    change radialE5OldDart source k hk
        ((radialSourceJoinedMap source.val source.property.1
          k hk).rotation old) =
      (radialSourceE5Input source k hk).val.rotation
        (radialE5OldDart source k hk old)
    exact (radialE5OldDart_rotation source k hk old).symm
  apply (canonicalOrbitIndex_eq_iff_sameCycle
    compactRotation first second).mpr
  apply Permutation.sameCycle_reflect_of_injective_semiconj
    compactRotation outputRotation (radialE5OldDart source k hk)
    (radialE5OldDart_injective source k hk) hcommute
  exact (canonicalOrbitIndex_eq_iff_sameCycle
    outputRotation _ _).mp heq

/-- Every old vertex has selected half-edge degree two in the
official sorted E5 occurrence graph. -/
theorem radialE5Old_selectedHalfEdgeDegree_two
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (verticalTiles : Finset (Fin source.val.edgeCount))
    (old : Fin (radialSourceJoinedMap source.val source.property.1
      k hk).dartCount) :
    (planarPottsSortedOccurrenceGraph
      (radialSourceE5Input source k hk)).selectedHalfEdgeDegree
        (radialE5EdgesOfVerticalTiles source k hk verticalTiles)
        (canonicalOrbitIndex
          ((radialSourceE5Input source k hk).val.rotationPermutation
            (radialSourceE5Input source k hk).property.1)
          (radialE5OldDart source k hk old)) = 2 := by
  let output := radialSourceE5Input source k hk
  let selected := radialE5EdgesOfVerticalTiles
    source k hk verticalTiles
  let vertex := canonicalOrbitIndex
    (output.val.rotationPermutation output.property.1)
    (radialE5OldDart source k hk old)
  have hcard := radialE5Old_selectedOrbit_card_eq_of_coverage
    source k hk verticalTiles old
    (radialE5OldDart_orbit_coverage source k hk old)
    (radialE5OldDart_orbit_reflect source k hk · old)
  have hcompact := radialE5CompactOld_selectedOrbit_card_two
    source k hk verticalTiles old
  have hfinal : ((pairedDartSelection output
      (selectedSortedRepresentativeDarts output selected)).filter
      (fun dart => canonicalOrbitIndex
        (output.val.rotationPermutation output.property.1) dart =
        vertex)).card = 2 := by
    simpa only [output, selected, vertex] using hcard.trans hcompact
  change (planarPottsSortedOccurrenceGraph output).selectedHalfEdgeDegree
    selected vertex = 2
  apply Eq.trans
    (planarPottsSorted_selectedHalfEdgeDegree_eq_pairedDartFilter_card
      output selected vertex)
  convert hfinal using 1
  apply congrArg Finset.card
  ext dart
  simp only [Finset.mem_filter]

end Undec.Core.Holant.Problem
