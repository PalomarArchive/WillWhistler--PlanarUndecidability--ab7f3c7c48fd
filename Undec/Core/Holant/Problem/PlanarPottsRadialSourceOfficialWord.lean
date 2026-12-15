module

public import Undec.Core.Holant.Problem.PlanarPottsRadialBoundaryFaceBalanceGate
public import Undec.Core.Holant.Problem.PlanarPottsRadialSourceWordProgram

/-!
# Official radial input and source-paid word

The all-width compact boundary calculation supplies a plane-map
certificate for the physical radial join. The existing standard-TM2
writer therefore prints the official public query word, with its
quadratic bound in the repeated tile dart count.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open Undec.Core.Holant.Bridge
open Undec.Core.Holant.Complexity.Structured

/-- The plane input obtained from the source-indexed physical radial
join at any positive width. -/
noncomputable def radialSourceJoinedPlaneInput
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k) :
    PlanarPottsInput :=
  ⟨radialSourceJoinedMap source.val source.property.1 k hk,
    radialSourceJoinedMap_isPlane_of_source
      source.val source.property k hk⟩

/-- The source-paid word writer prints the exact official map word
for the physical radial construction. -/
theorem radialSourceJoinedWordProgram_official
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k) :
    radialSourceJoinedWordProgram.run (source, k) =
      encodePlanarPottsInput
        (radialSourceJoinedPlaneInput source k hk) := by
  rw [radialSourceJoinedWordProgram_raw source k hk]
  exact Potts.rawTablesWordProgram_correct
    (radialSourceJoinedPlaneInput source k hk)

/-- The official public query word has the existing explicit
quadratic bound in the joined map's dart count. -/
theorem radialSourceJoinedWordProgram_size_le
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k) :
    alphabetWordBitEncoding.size
      (radialSourceJoinedWordProgram.run (source, k)) ≤
        3 * (2 *
          (source.val.edgeCount * RadialTileDartCount k + 1) ^ 2 + 4) := by
  rw [radialSourceJoinedWordProgram_run,
    radialSourceLeafPairNumbersProgram_correct source k hk]
  exact Potts.radialLeafMatchingWordFromRowsProgram_size_le
    k source.val.edgeCount hk
    (radialIndexedLeafPairs source.val source.property.1 k hk)
    (radialSourceJoinedMap_isPlane_of_source
      source.val source.property k hk)

end Undec.Core.Holant.Problem
