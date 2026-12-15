module

public import Undec.Core.Holant.Problem.PlanarPottsParallelColouring
public import Undec.Core.Holant.Problem.PlanarPottsOrbitGraphValue

/-!
# Edge weights under a public parallel insertion

The appended root dart is the unique new paired-edge representative.
Its interaction is the same as the old selected edge interaction.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open scoped Classical BigOperators

theorem parallelInsert_edgeRepresentatives
    (code : MapCode) (first second : Fin code.dartCount) :
    planarPottsEdgeRepresentatives
        (twoCornerEdgeMapCode code first second) =
      (planarPottsEdgeRepresentatives code).map (Fin.castAddEmb 2) ∪
        {pendantRootDart code} := by
  classical
  change (Finset.univ.filter
      (fun dart : Fin (code.dartCount + 2) =>
        dart < appendedPairing code dart)) = _
  ext dart
  rcases pendantDart_cases code dart with ⟨old, rfl⟩ | rfl | rfl
  · have hnew : pendantOldDart code old ∈
        (Finset.univ.filter (fun dart : Fin (code.dartCount + 2) =>
          dart < appendedPairing code dart)) ↔
        old ∈ planarPottsEdgeRepresentatives code := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        appendedPairing_old]
      change (old < code.pairing old) ↔
        old ∈ planarPottsEdgeRepresentatives code
      simp [planarPottsEdgeRepresentatives]
    have hmap : pendantOldDart code old ∈
        (planarPottsEdgeRepresentatives code).map (Fin.castAddEmb 2) ↔
        old ∈ planarPottsEdgeRepresentatives code := by
      rw [Finset.mem_map]
      constructor
      · rintro ⟨prior, hmem, heq⟩
        have h := (Fin.castAdd_injective code.dartCount 2) heq
        simpa only [Fin.castAddEmb, pendantOldDart] using h ▸ hmem
      · intro hmem
        exact ⟨old, hmem, rfl⟩
    have hnot : pendantOldDart code old ≠ pendantRootDart code := by
      intro heq
      have hval := congrArg Fin.val heq
      simp [pendantOldDart, pendantRootDart] at hval
      omega
    rw [hnew, Finset.mem_union, hmap]
    simp [hnot]
  · have hnew : pendantRootDart code ∈
        (Finset.univ.filter (fun dart : Fin (code.dartCount + 2) =>
          dart < appendedPairing code dart)) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        appendedPairing_root]
      change code.dartCount < code.dartCount + 1
      omega
    simp [hnew]
  · have hnew : pendantLeafDart code ∉
        (Finset.univ.filter (fun dart : Fin (code.dartCount + 2) =>
          dart < appendedPairing code dart)) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        appendedPairing_leaf]
      change ¬ code.dartCount + 1 < code.dartCount
      omega
    have hnotMap : pendantLeafDart code ∉
        (planarPottsEdgeRepresentatives code).map (Fin.castAddEmb 2) := by
      intro hmem
      obtain ⟨prior, _, heq⟩ := Finset.mem_map.mp hmem
      have hval := congrArg Fin.val heq
      simp [Fin.castAddEmb, pendantLeafDart] at hval
      omega
    have hright : pendantLeafDart code ∉
        (planarPottsEdgeRepresentatives code).map (Fin.castAddEmb 2) ∪
          {pendantRootDart code} := by
      simp only [Finset.mem_union, Finset.mem_singleton, not_or]
      refine ⟨hnotMap, ?_⟩
      simp [pendantRootDart, pendantLeafDart]
    exact iff_of_false hnew hright

theorem parallelInsert_edgeWeightProduct
    (K : Type*) [CommRing K] (q : ℕ) (v : K)
    (code : MapCode) (first second : Fin code.dartCount)
    (old : Fin code.dartCount → Fin q) :
    (∏ dart ∈ planarPottsEdgeRepresentatives
        (twoCornerEdgeMapCode code first second),
      pottsPointMatrix v
        (extendParallelColour code first second old dart)
        (extendParallelColour code first second old
          ((twoCornerEdgeMapCode code first second).pairing dart))) =
      (∏ dart ∈ planarPottsEdgeRepresentatives code,
        pottsPointMatrix v (old dart) (old (code.pairing dart))) *
        pottsPointMatrix v (old first) (old second) := by
  classical
  rw [parallelInsert_edgeRepresentatives]
  have hdisjoint : Disjoint
      ((planarPottsEdgeRepresentatives code).map (Fin.castAddEmb 2))
      ({pendantRootDart code} : Finset (Fin (code.dartCount + 2))) := by
    rw [Finset.disjoint_singleton_right]
    intro hmem
    obtain ⟨dart, _, heq⟩ := Finset.mem_map.mp hmem
    have hval := congrArg Fin.val heq
    simp [pendantRootDart, Fin.castAddEmb] at hval
    omega
  change (∏ dart ∈
      (planarPottsEdgeRepresentatives code).map (Fin.castAddEmb 2) ∪
        {pendantRootDart code},
      pottsPointMatrix v
        (extendParallelColour code first second old dart)
        (extendParallelColour code first second old
          (appendedPairing code dart))) = _
  rw [Finset.prod_union hdisjoint]
  rw [Finset.prod_map]
  have hcast (dart : Fin code.dartCount) :
      (Fin.castAddEmb 2) dart = pendantOldDart code dart := rfl
  simp_rw [hcast]
  simp only [Finset.prod_singleton, appendedPairing_old,
    appendedPairing_root, extendParallelColour_old,
    extendParallelColour_root, extendParallelColour_leaf]

end Undec.Core.Holant.Problem
