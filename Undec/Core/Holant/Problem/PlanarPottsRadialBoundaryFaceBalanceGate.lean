module

public import Undec.Core.Holant.Problem.PlanarPottsRadialBoundaryPermutationOrbitCount
public import Undec.Core.Holant.Problem.PlanarPottsRadialSourceLeafJoin
public import Undec.Core.Holant.Problem.PlanarPottsRadialPortSwapPacket
public import Undec.Core.Holant.Source.PermutationFirstReturnEmbeddingSwapBalance
public import Undec.Core.Holant.Problem.PlanarPottsRadialSourceConnectivity
public import Mathlib.Tactic

/-!
# Compact boundary balance as a radial planarity criterion

The compact boundary calculation determines the exact face count of
the physical radial map and certifies planarity for every connected
plane source at positive width.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source.Permutation

/-- The radial tile has an Euler-equivalent face-count equation. -/
theorem radialTileArithmeticMapCode_faceCount_add_twice_width
    (k : ℕ) (hk : 0 < k) :
    (radialTileArithmeticMapCode k hk).faceCount + 2 * k =
      2 * k * k + 2 := by
  have hv := radialTileArithmeticMapCode_vertexCount k hk
  have he := radialTileArithmeticMapCode_edgeCount k hk
  have hEuler := (radialTileArithmeticMapCode_isPlane k hk).2.2.2
  unfold Undec.Core.Holant.Source.MapCode.eulerCharacteristic at hEuler
  nlinarith

/-- The physical face-count change of all source-indexed leaf joins
is exactly the change of the compact boundary permutation. -/
theorem radialSourceJoinedMap_compactFaceBalance
    (code : Undec.Core.Holant.Source.MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k) :
    (radialSourceJoinedMap code hwell k hk).faceCount +
      code.edgeCount =
    code.edgeCount * (radialTileArithmeticMapCode k hk).faceCount +
      orbitCount
        (radialIndexedPortPairing code hwell k *
          radialIndexedBoundaryNext code hwell k) := by
  let base := repeatedRadialTileMapCode k hk code.edgeCount
  let pairs := radialIndexedLeafPairs code hwell k hk
  let compactPairs := radialIndexedPortPairs code k
  let embed := radialSourceIndexedLeaf code hwell k hk
  let hbase := (repeatedRadialTileMapCode_isPlanar k hk code.edgeCount).1
  have h := orbitCount_embeddedSwapFold_balance_of_firstReturn
    (base.facePermutation hbase)
    (radialIndexedBoundaryNext code hwell k)
    embed (radialSourceIndexedLeaf_injective code hwell k hk)
    (radialSourceIndexedLeaf_firstReturn code hwell k hk)
    compactPairs
  have hpacket : compactPairs.map (fun pair =>
      (embed pair.1, embed pair.2)) = pairs :=
    radialIndexedPortPairs_map_leaf code hwell k hk
  rw [hpacket] at h
  have hphysical := base.joinLeafPairs_facePermutation_eq_swapFold
    hbase pairs
    (radialIndexedLeafPairs_disjoint code hwell k hk)
    (radialIndexedLeafPairs_fixed code hwell k hk)
  have hjoinedCount :=
    (base.joinLeafPairs pairs).faceCount_eq_orbitCount
      (base.joinLeafPairs_wellFormed hbase pairs)
  have hbaseCount := base.faceCount_eq_orbitCount hbase
  have hcompactCount :=
    radialIndexedBoundaryNext_orbitCount code hwell k hk
  have hcompactFinal :=
    radialIndexedPortPairs_boundarySwapFold code hwell k
  have htiles : base.faceCount =
      code.edgeCount * (radialTileArithmeticMapCode k hk).faceCount :=
    repeatedRadialTileMapCode_faceCount k hk code.edgeCount
  have hphysicalOrbit :
      orbitCount (swapFoldFrom (base.facePermutation hbase) pairs) =
        (base.joinLeafPairs pairs).faceCount := by
    have hperm := congrArg orbitCount hphysical
    exact hperm.symm.trans hjoinedCount.symm
  have hbaseOrbit : orbitCount (base.facePermutation hbase) =
      base.faceCount := hbaseCount.symm
  have hcompactFinalOrbit :
      orbitCount (swapFoldFrom (radialIndexedBoundaryNext code hwell k)
        compactPairs) =
      orbitCount (radialIndexedPortPairing code hwell k *
        radialIndexedBoundaryNext code hwell k) :=
    congrArg orbitCount hcompactFinal
  change (base.joinLeafPairs pairs).faceCount + code.edgeCount =
    code.edgeCount * (radialTileArithmeticMapCode k hk).faceCount +
      orbitCount (radialIndexedPortPairing code hwell k *
        radialIndexedBoundaryNext code hwell k)
  omega

/-- For a connected plane source, the exact physical-versus-compact
face balance certifies planarity of the joined radial map. -/
theorem radialSourceJoinedMap_isPlane_of_compactFaceBalance
    (code : Undec.Core.Holant.Source.MapCode) (hplane : code.IsPlane)
    (k : ℕ) (hk : 0 < k)
    (hconnected : (radialSourceJoinedMap code hplane.1 k hk).Connected)
    (hbalance :
      (radialSourceJoinedMap code hplane.1 k hk).faceCount +
        code.edgeCount =
      code.edgeCount * (radialTileArithmeticMapCode k hk).faceCount +
        orbitCount
          (radialIndexedPortPairing code hplane.1 k *
            radialIndexedBoundaryNext code hplane.1 k)) :
    (radialSourceJoinedMap code hplane.1 k hk).IsPlane := by
  have hsourceDarts :=
    Undec.Core.Holant.Problem.MapCode.dartCount_eq_two_mul_edgeCount
      code hplane.1
  have hedge : 0 < code.edgeCount := by
    have := hplane.2.1
    omega
  have hnonempty :
      0 < (radialSourceJoinedMap code hplane.1 k hk).dartCount := by
    rw [radialSourceJoinedMap_dartCount code hplane.1 k hk,
      radialTileDartCount_eq k hk]
    positivity
  have hcompact :=
    radialIndexedMatchedBoundary_orbitCount_of_plane code hplane k hk
  have htile := radialTileArithmeticMapCode_faceCount_add_twice_width k hk
  have hfaces :
      (radialSourceJoinedMap code hplane.1 k hk).faceCount =
        2 + code.edgeCount * (2 * k * k) := by
    rw [hcompact] at hbalance
    have hk1 : k - 1 + 1 = k := by omega
    have htwok : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
    rw [htwok] at hbalance
    nlinarith
  have hv := radialSourceJoinedMap_vertexCount_exact code hplane.1 k hk
  have he := radialSourceJoinedMap_edgeCount code hplane.1 k hk
  refine ⟨radialSourceJoinedMap_wellFormed code hplane.1 k hk,
    hnonempty, hconnected, ?_⟩
  unfold Undec.Core.Holant.Source.MapCode.eulerCharacteristic
  nlinarith

/-- The physical radial gluing of every connected plane source is a
connected plane map at each positive width. -/
theorem radialSourceJoinedMap_isPlane_of_source
    (code : Undec.Core.Holant.Source.MapCode) (hplane : code.IsPlane)
    (k : ℕ) (hk : 0 < k) :
    (radialSourceJoinedMap code hplane.1 k hk).IsPlane :=
  radialSourceJoinedMap_isPlane_of_compactFaceBalance code hplane k hk
    (radialSourceJoinedMap_connected_of_source code hplane.1
      hplane.2.2.1 k hk)
    (radialSourceJoinedMap_compactFaceBalance code hplane.1 k hk)

end Undec.Core.Holant.Problem
