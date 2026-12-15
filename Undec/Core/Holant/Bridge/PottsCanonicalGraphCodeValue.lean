module

public import Undec.Core.Holant.Bridge.PottsCanonicalGraphCodeProgram
public import Undec.Core.Holant.Problem.GraphMatrixComponents

/-!
# Exact value of the costed canonical Potts graph code

The public writer selects undirected map edges in numeric dart order.
The semantic graph code lists a finite set of those same edges. Their
orders may differ, but the fixed-matrix graph value is invariant under
permuting edge occurrences.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Problem
open Undec.Core.Holant.Problem.CSP
open Undec.Core.Holant.Source
open scoped Classical BigOperators

/-- The costed numeric endpoint rows equipped with the verified
vertex bounds. -/
noncomputable def pottsCanonicalGraphPrintedEdges
    (input : PlanarPottsInput) :
    List (Fin (planarPottsCanonicalVertexCount input) ×
      Fin (planarPottsCanonicalVertexCount input)) := by
  let rows := pottsCanonicalGraphEdgeRowsProgram.run input
  exact rows.pmap
    (fun edge h =>
      (⟨edge.1, by
          have hb := pottsCanonicalGraphEdgeRowsProgram_bounded
            input edge h
          simpa only [pottsCanonicalGraphVertexCount_eq input] using
            hb.1⟩,
       ⟨edge.2, by
          have hb := pottsCanonicalGraphEdgeRowsProgram_bounded
            input edge h
          simpa only [pottsCanonicalGraphVertexCount_eq input] using
            hb.2⟩))
    (fun edge h => h)

theorem pottsCanonicalGraphPrintedEdges_valMap
    (input : PlanarPottsInput) :
    (pottsCanonicalGraphPrintedEdges input).map
      (fun edge => (edge.1.val, edge.2.val)) =
      pottsCanonicalGraphEdgeRowsProgram.run input := by
  unfold pottsCanonicalGraphPrintedEdges
  rw [List.map_pmap]
  simp only [List.pmap_eq_map]
  have hidentity :
      (fun edge : ℕ × ℕ => (edge.1, edge.2)) = id := by
    funext ⟨first, second⟩
    rfl
  rw [hidentity, List.map_id]

/-- The writer's bounded edge list is a permutation of the semantic
canonical graph edges. -/
theorem pottsCanonicalGraphPrintedEdges_perm_canonical
    (input : PlanarPottsInput) :
    (pottsCanonicalGraphPrintedEdges input).Perm
      (planarPottsCanonicalEdges input) := by
  let valPair :
      (Fin (planarPottsCanonicalVertexCount input) ×
        Fin (planarPottsCanonicalVertexCount input)) →
        ℕ × ℕ := fun edge => (edge.1.val, edge.2.val)
  have hinj : Function.Injective valPair := by
    intro first second h
    apply Prod.ext
    · apply Fin.ext
      exact congrArg Prod.fst h
    · apply Fin.ext
      exact congrArg Prod.snd h
  apply (List.map_perm_map_iff hinj).mp
  simpa only [valPair,
    pottsCanonicalGraphPrintedEdges_valMap] using
    pottsCanonicalGraphEdgeRowsProgram_perm_canonical input

/-- The checked writer output is the ordinary graph code of its
bounded printed edge list. -/
theorem pottsCanonicalGraphCheckedCode_eq_ofEdges
    (input : PlanarPottsInput) :
    pottsCanonicalGraphCheckedCode input =
      GraphMatrix.ofEdges
        (planarPottsCanonicalVertexCount input)
        (pottsCanonicalGraphPrintedEdges input) := by
  apply Subtype.ext
  change pottsCanonicalGraphRawCode input =
    { variableCount := planarPottsCanonicalVertexCount input
      constraints :=
        (pottsCanonicalGraphPrintedEdges input).map
          (fun edge =>
            { label := 0,
              scope := [edge.1.val, edge.2.val] }) }
  apply RawInstance.ext
  · exact pottsCanonicalGraphVertexCount_eq input
  · change (pottsCanonicalGraphEdgeRowsProgram.run input).map
        pottsCanonicalGraphConstraint =
        (pottsCanonicalGraphPrintedEdges input).map
          (fun edge =>
            { label := 0,
              scope := [edge.1.val, edge.2.val] })
    rw [← pottsCanonicalGraphPrintedEdges_valMap]
    simp [pottsCanonicalGraphConstraint, List.map_map,
      Function.comp_def]

/-- The source-paid checked graph code has exactly the fixed-field
Potts point value. -/
theorem planarPottsQPointValue_eq_printedGraphMatrix
    (K : Type*) [CommRing K]
    (q : ℕ) (v : K) (input : PlanarPottsInput) :
    planarPottsQPointValue K q v input =
      GraphMatrix.value (pottsPointMatrix (q := q) v)
        (pottsCanonicalGraphCheckedCodeProgram.run input) := by
  rw [pottsCanonicalGraphCheckedCodeProgram_run,
    pottsCanonicalGraphCheckedCode_eq_ofEdges,
    GraphMatrix.value_ofEdges_perm
      (pottsPointMatrix (q := q) v)
      (pottsCanonicalGraphPrintedEdges_perm_canonical input)]
  exact planarPottsQPointValue_eq_canonicalGraphMatrix K q v input

end Undec.Core.Holant.Bridge
