module

public import Undec.Core.Holant.Problem.PlanarPottsRepresentativeCount
public import Undec.Core.Holant.Problem.PlanarPottsCanonicalOrbitGraph
public import Undec.Core.Holant.Problem.PlanarPottsOccurrenceGraph

/-!
# Sorted writer indices versus canonical Potts edge indices

The executable all-edge writer uses `Finset.sort`, while the existing
canonical occurrence graph uses `Finset.toList`. Both enumerate the
same distinct paired-edge representatives, but their indices need an
explicit equivalence; no order equality is assumed.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

private noncomputable def nodupPermIndexEquiv
    {α : Type*} [BEq α] [LawfulBEq α]
    (first second : List α)
    (hperm : first.Perm second)
    (hfirst : first.Nodup) (hsecond : second.Nodup) :
    Fin first.length ≃ Fin second.length where
  toFun index :=
    ⟨second.idxOf first[index],
      List.idxOf_lt_length_iff.mpr
        ((hperm.mem_iff).mp (List.getElem_mem index.isLt))⟩
  invFun index :=
    ⟨first.idxOf second[index],
      List.idxOf_lt_length_iff.mpr
        ((hperm.mem_iff).mpr (List.getElem_mem index.isLt))⟩
  left_inv := by
    intro index
    apply Fin.ext
    have hmem : second.idxOf first[index] < second.length :=
      (List.idxOf_lt_length_iff).mpr
        ((hperm.mem_iff).mp (List.getElem_mem index.isLt))
    change first.idxOf
      (second[second.idxOf first[index]]'hmem) = index.val
    rw [List.getElem_idxOf hmem]
    exact hfirst.idxOf_getElem index.val index.isLt
  right_inv := by
    intro index
    apply Fin.ext
    have hmem : first.idxOf second[index] < first.length :=
      (List.idxOf_lt_length_iff).mpr
        ((hperm.mem_iff).mpr (List.getElem_mem index.isLt))
    change second.idxOf
      (first[first.idxOf second[index]]'hmem) = index.val
    rw [List.getElem_idxOf hmem]
    exact hsecond.idxOf_getElem index.val index.isLt

private theorem nodupPermIndexEquiv_getElem
    {α : Type*} [BEq α] [LawfulBEq α]
    (first second : List α)
    (hperm : first.Perm second)
    (hfirst : first.Nodup) (hsecond : second.Nodup)
    (index : Fin first.length) :
    second[nodupPermIndexEquiv first second hperm hfirst hsecond index] =
      first[index] := by
  exact List.getElem_idxOf
    ((List.idxOf_lt_length_iff).mpr
      ((hperm.mem_iff).mp (List.getElem_mem index.isLt)))

/-- Computable ascending list of the public paired-edge representatives. -/
def planarPottsSortedEdgeRepresentatives (code : MapCode) :
    List (Fin code.dartCount) :=
  (planarPottsEdgeRepresentatives code).sort (· ≤ ·)

theorem planarPottsSortedEdgeRepresentatives_length (code : MapCode) :
    (planarPottsSortedEdgeRepresentatives code).length =
      (planarPottsEdgeRepresentatives code).card := by
  simp [planarPottsSortedEdgeRepresentatives]

/-- Semantic equivalence from the writer's ascending index to the
existing `Finset.toList` index. -/
@[no_expose]
noncomputable def planarPottsSortedToListIndex (code : MapCode) :
    Fin (planarPottsSortedEdgeRepresentatives code).length ≃
      Fin (planarPottsEdgeRepresentatives code).toList.length :=
  nodupPermIndexEquiv _ _
    (Finset.sort_perm_toList
      (planarPottsEdgeRepresentatives code) (· ≤ ·))
    (Finset.sort_nodup
      (planarPottsEdgeRepresentatives code) (· ≤ ·))
    (Finset.nodup_toList _)

theorem planarPottsSortedToListIndex_getElem (code : MapCode)
    (index : Fin (planarPottsSortedEdgeRepresentatives code).length) :
    ((planarPottsEdgeRepresentatives code).toList)[
        (planarPottsSortedToListIndex code index).val] =
      (planarPottsSortedEdgeRepresentatives code)[index] := by
  exact nodupPermIndexEquiv_getElem _ _
    (Finset.sort_perm_toList
      (planarPottsEdgeRepresentatives code) (· ≤ ·))
    (Finset.sort_nodup
      (planarPottsEdgeRepresentatives code) (· ≤ ·))
    (Finset.nodup_toList _) index

theorem planarPottsCanonicalEdges_length_eq_representatives
    (input : PlanarPottsInput) :
    (planarPottsCanonicalEdges input).length =
      (planarPottsEdgeRepresentatives input.val).toList.length := by
  simp [planarPottsCanonicalEdges]

/-- Relabel the writer's sorted occurrence index to the existing
canonical graph edge index. The map is semantic; the writer does not
compute the canonical graph's `Finset.toList` order. -/
noncomputable def planarPottsSortedToCanonicalEdgeIndex
    (input : PlanarPottsInput) :
    Fin (planarPottsSortedEdgeRepresentatives input.val).length ≃
      Fin (planarPottsCanonicalEdges input).length :=
  (planarPottsSortedToListIndex input.val).trans
    (Fin.castOrderIso
      (planarPottsCanonicalEdges_length_eq_representatives input).symm).toEquiv

/-- The index permutation preserves the actual paired-dart occurrence. -/
theorem planarPottsCanonicalEdges_get_sorted (input : PlanarPottsInput)
    (index : Fin (planarPottsSortedEdgeRepresentatives input.val).length) :
    (planarPottsCanonicalEdges input)[
        (planarPottsSortedToCanonicalEdgeIndex input index).val] =
      (canonicalOrbitIndex
        (input.val.rotationPermutation input.property.1)
        ((planarPottsSortedEdgeRepresentatives input.val)[index]),
       canonicalOrbitIndex
        (input.val.rotationPermutation input.property.1)
        (input.val.pairing
          ((planarPottsSortedEdgeRepresentatives input.val)[index]))) := by
  have hindex :
      (planarPottsSortedToCanonicalEdgeIndex input index).val =
        (planarPottsSortedToListIndex input.val index).val := by
    simp [planarPottsSortedToCanonicalEdgeIndex]
  have hdart :
      ((planarPottsEdgeRepresentatives input.val).toList)[
          (planarPottsSortedToCanonicalEdgeIndex input index).val] =
        (planarPottsSortedEdgeRepresentatives input.val)[index] := by
    have hbound :
        (planarPottsSortedToCanonicalEdgeIndex input index).val <
          (planarPottsEdgeRepresentatives input.val).toList.length := by
      rw [hindex]
      exact (planarPottsSortedToListIndex input.val index).isLt
    exact (getElem_congr rfl hindex hbound).trans
      (planarPottsSortedToListIndex_getElem input.val index)
  simp only [planarPottsCanonicalEdges, List.getElem_map,
    planarPottsCanonicalVertexCount]
  apply Prod.ext
  · exact congrArg
      (canonicalOrbitIndex
        (input.val.rotationPermutation input.property.1)) hdart
  · exact congrArg
      (fun dart => canonicalOrbitIndex
        (input.val.rotationPermutation input.property.1)
        (input.val.pairing dart)) hdart

/-- Same old rotation-orbit vertices, with edge occurrences indexed in
computable ascending representative order. -/
noncomputable def planarPottsSortedOccurrenceGraph
    (input : PlanarPottsInput) :
    EdgeOccurrenceGraph
      (Fin (planarPottsCanonicalVertexCount input))
      (Fin (planarPottsSortedEdgeRepresentatives input.val).length) where
  source edge := canonicalOrbitIndex
    (input.val.rotationPermutation input.property.1)
    ((planarPottsSortedEdgeRepresentatives input.val)[edge])
  target edge := canonicalOrbitIndex
    (input.val.rotationPermutation input.property.1)
    (input.val.pairing
      ((planarPottsSortedEdgeRepresentatives input.val)[edge]))

theorem planarPottsOccurrenceGraph_source_sorted
    (input : PlanarPottsInput)
    (edge : Fin (planarPottsSortedEdgeRepresentatives input.val).length) :
    (planarPottsOccurrenceGraph input).source
      (planarPottsSortedToCanonicalEdgeIndex input edge) =
        (planarPottsSortedOccurrenceGraph input).source edge := by
  simpa [planarPottsOccurrenceGraph_source,
    planarPottsSortedOccurrenceGraph] using
      congrArg Prod.fst
        (planarPottsCanonicalEdges_get_sorted input edge)

theorem planarPottsOccurrenceGraph_target_sorted
    (input : PlanarPottsInput)
    (edge : Fin (planarPottsSortedEdgeRepresentatives input.val).length) :
    (planarPottsOccurrenceGraph input).target
      (planarPottsSortedToCanonicalEdgeIndex input edge) =
        (planarPottsSortedOccurrenceGraph input).target edge := by
  simpa [planarPottsOccurrenceGraph_target,
    planarPottsSortedOccurrenceGraph] using
      congrArg Prod.snd
        (planarPottsCanonicalEdges_get_sorted input edge)

/-- Relabel a finite set of sorted edge occurrences to the canonical
list indices without identifying the two list orders. -/
noncomputable def planarPottsCanonicalSelectedEdges
    (input : PlanarPottsInput)
    (selected : Finset
      (Fin (planarPottsSortedEdgeRepresentatives input.val).length)) :
    Finset (Fin (planarPottsCanonicalEdges input).length) :=
  selected.image (planarPottsSortedToCanonicalEdgeIndex input)

theorem planarPottsSorted_selectedStep_iff
    (input : PlanarPottsInput)
    (selected : Finset
      (Fin (planarPottsSortedEdgeRepresentatives input.val).length))
    (first second : Fin (planarPottsCanonicalVertexCount input)) :
    (planarPottsSortedOccurrenceGraph input).selectedStep
        selected first second ↔
      (planarPottsOccurrenceGraph input).selectedStep
        (planarPottsCanonicalSelectedEdges input selected)
        first second := by
  constructor
  · rintro ⟨edge, hedge, hsource, htarget⟩
    refine ⟨planarPottsSortedToCanonicalEdgeIndex input edge,
      Finset.mem_image.mpr ⟨edge, hedge, rfl⟩, ?_, ?_⟩
    · rw [planarPottsOccurrenceGraph_source_sorted]
      exact hsource
    · rw [planarPottsOccurrenceGraph_target_sorted]
      exact htarget
  · rintro ⟨edge, hedge, hsource, htarget⟩
    obtain ⟨sorted, hsorted, heq⟩ := Finset.mem_image.mp hedge
    subst edge
    refine ⟨sorted, hsorted, ?_, ?_⟩
    · rw [← planarPottsOccurrenceGraph_source_sorted]
      exact hsource
    · rw [← planarPottsOccurrenceGraph_target_sorted]
      exact htarget

theorem planarPottsSorted_selectedSetoid_eq
    (input : PlanarPottsInput)
    (selected : Finset
      (Fin (planarPottsSortedEdgeRepresentatives input.val).length)) :
    (planarPottsSortedOccurrenceGraph input).selectedSetoid selected =
      (planarPottsOccurrenceGraph input).selectedSetoid
        (planarPottsCanonicalSelectedEdges input selected) := by
  have hstep :
      (planarPottsSortedOccurrenceGraph input).selectedStep selected =
        (planarPottsOccurrenceGraph input).selectedStep
          (planarPottsCanonicalSelectedEdges input selected) := by
    funext first second
    exact propext
      (planarPottsSorted_selectedStep_iff input selected first second)
  simp only [EdgeOccurrenceGraph.selectedSetoid, hstep]

theorem planarPottsSorted_componentCount_eq
    (input : PlanarPottsInput)
    (selected : Finset
      (Fin (planarPottsSortedEdgeRepresentatives input.val).length)) :
    (planarPottsSortedOccurrenceGraph input).componentCount selected =
      (planarPottsOccurrenceGraph input).componentCount
        (planarPottsCanonicalSelectedEdges input selected) := by
  classical
  change Fintype.card (Quotient
      ((planarPottsSortedOccurrenceGraph input).selectedSetoid selected)) =
    Fintype.card (Quotient
      ((planarPottsOccurrenceGraph input).selectedSetoid
        (planarPottsCanonicalSelectedEdges input selected)))
  rw [planarPottsSorted_selectedSetoid_eq]

end Undec.Core.Holant.Problem
