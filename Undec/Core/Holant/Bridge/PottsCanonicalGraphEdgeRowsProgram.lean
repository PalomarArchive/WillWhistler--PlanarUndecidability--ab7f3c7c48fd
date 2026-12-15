module

public import Undec.Core.Holant.Bridge.PottsCanonicalGraphEdgeRepresentativesProgram
public import Undec.Core.Holant.Bridge.PottsCanonicalGraphVertexIndexProgram
public import Undec.Core.Holant.Problem.PlanarPottsCanonicalOrbitGraph
public import Undec.Core.Holant.Complexity.Structured.FramedListSelect
public import Undec.Core.Holant.Complexity.Structured.RetainedWordRow

/-!
# Source-paid canonical Potts orbit-graph edge rows

For each selected smaller dart, the public pairing table gives its
partner. Two source-paid orbit-index lookups then print the graph
edge's numbered endpoints. The retained-row machine pays for every
edge by its physical framed representative row.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Problem
open Undec.Core.Holant.Source
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "NL" => listBitEncoding N
local notation "NN" => prodBitEncoding N N
local notation "Input" =>
  prodBitEncoding pottsInputBitEncoding N

/-- Lookup of the paired dart from the public pairing row. The program
returns zero for an out-of-range numeric index. -/
noncomputable def pottsSourcePartnerAtProgram :
    Program (PlanarPottsInput × ℕ) ℕ Input N := by
  let source : Program _ _ Input pottsInputBitEncoding :=
    projectFirst pottsInputBitEncoding N
  let index : Program _ _ Input N :=
    projectSecond pottsInputBitEncoding N
  let pairing : Program _ _ Input NL :=
    ((projectSecond NL NL).comp
      pottsBitizedSourceTablesProgram).comp source
  exact (selectFramedListGetD N 0).comp
    (index.fanout pairing)

@[simp] theorem pottsSourcePartnerAtProgram_run
    (input : PlanarPottsInput) (dart : ℕ) :
    pottsSourcePartnerAtProgram.run (input, dart) =
      (Potts.numericPottsTables input).2[dart]?.getD 0 := by
  simp [pottsSourcePartnerAtProgram]

theorem pottsSourcePartnerAtProgram_correct
    (input : PlanarPottsInput)
    (dart : Fin input.val.dartCount) :
    pottsSourcePartnerAtProgram.run (input, dart.val) =
      (input.val.pairing dart).val := by
  simp [pottsSourcePartnerAtProgram_run,
    Potts.numericPottsTables]

/-- The two canonical graph-vertex numbers at one selected dart. -/
noncomputable def pottsCanonicalGraphEdgeAtProgram :
    Program (PlanarPottsInput × ℕ) (ℕ × ℕ)
      Input NN := by
  let sourceIndex : Program _ _ Input N :=
    pottsSourceOrderedVertexAtProgram
  let source : Program _ _ Input pottsInputBitEncoding :=
    projectFirst pottsInputBitEncoding N
  let partner : Program _ _ Input N :=
    pottsSourcePartnerAtProgram
  let partnerIndex : Program _ _ Input N :=
    pottsSourceOrderedVertexAtProgram.comp
      (source.fanout partner)
  exact sourceIndex.fanout partnerIndex

theorem pottsCanonicalGraphEdgeAtProgram_correct
    (input : PlanarPottsInput)
    (dart : Fin input.val.dartCount) :
    pottsCanonicalGraphEdgeAtProgram.run (input, dart.val) =
      ((canonicalOrbitIndex
        (input.val.rotationPermutation input.property.1) dart).val,
       (canonicalOrbitIndex
        (input.val.rotationPermutation input.property.1)
        (input.val.pairing dart)).val) := by
  change
    (pottsSourceOrderedVertexAtProgram.run (input, dart.val),
      pottsSourceOrderedVertexAtProgram.run
        (input, pottsSourcePartnerAtProgram.run (input, dart.val))) = _
  rw [pottsSourcePartnerAtProgram_correct]
  simp [pottsSourceOrderedVertexAtProgram_canonicalOrbitIndex]

/-- All canonical orbit-graph edge endpoint pairs, in the selected
dart order. -/
noncomputable def pottsCanonicalGraphEdgeRowsProgram :
    Program PlanarPottsInput (List (ℕ × ℕ))
      pottsInputBitEncoding (listBitEncoding NN) :=
  (retainedWordRow pottsCanonicalGraphEdgeAtProgram).comp
    ((Program.identity pottsInputBitEncoding).fanout
      pottsCanonicalEdgeDartsProgram)

theorem pottsCanonicalGraphEdgeRowsProgram_run
    (input : PlanarPottsInput) :
    pottsCanonicalGraphEdgeRowsProgram.run input =
      (pottsCanonicalEdgeDartsProgram.run input).map
        (fun dart =>
          pottsCanonicalGraphEdgeAtProgram.run (input, dart)) := by
  rfl

/-- The physically enumerated smaller darts are a permutation of
the proof-side finite-set edge representatives. -/
theorem pottsCanonicalEdgeDartsProgram_perm_representatives
    (input : PlanarPottsInput) :
    ((List.finRange input.val.dartCount).filter
      (fun dart => decide (dart < input.val.pairing dart))).Perm
      (planarPottsEdgeRepresentatives input.val).toList := by
  apply (List.perm_ext_iff_of_nodup
    ((List.nodup_finRange input.val.dartCount).filter _)
    (Finset.nodup_toList _)).mpr
  intro dart
  simp [planarPottsEdgeRepresentatives]

/-- The costed edge row and the semantic graph code have the same
edge occurrences, up to order. The value of a fixed-matrix graph is
invariant under this permutation. -/
theorem pottsCanonicalGraphEdgeRowsProgram_perm_canonical
    (input : PlanarPottsInput) :
    (pottsCanonicalGraphEdgeRowsProgram.run input).Perm
      ((planarPottsCanonicalEdges input).map
        (fun edge => (edge.1.val, edge.2.val))) := by
  rw [pottsCanonicalGraphEdgeRowsProgram_run,
    pottsCanonicalEdgeDartsProgram_correct]
  have hpoint (dart : Fin input.val.dartCount) :
      pottsCanonicalGraphEdgeAtProgram.run (input, dart.val) =
        ((canonicalOrbitIndex
          (input.val.rotationPermutation input.property.1) dart).val,
         (canonicalOrbitIndex
          (input.val.rotationPermutation input.property.1)
          (input.val.pairing dart)).val) :=
    pottsCanonicalGraphEdgeAtProgram_correct input dart
  rw [List.map_map]
  simp only [Function.comp_def, hpoint]
  change ((List.finRange input.val.dartCount).filter
      (fun dart => decide (dart < input.val.pairing dart))).map
        (fun dart =>
          ((canonicalOrbitIndex
            (input.val.rotationPermutation input.property.1) dart).val,
           (canonicalOrbitIndex
            (input.val.rotationPermutation input.property.1)
            (input.val.pairing dart)).val)) |>.Perm _
  simpa only [planarPottsCanonicalEdges, List.map_map,
    Function.comp_def] using
    (pottsCanonicalEdgeDartsProgram_perm_representatives input).map
      (fun dart =>
        ((canonicalOrbitIndex
          (input.val.rotationPermutation input.property.1) dart).val,
         (canonicalOrbitIndex
          (input.val.rotationPermutation input.property.1)
          (input.val.pairing dart)).val))

end Undec.Core.Holant.Bridge
