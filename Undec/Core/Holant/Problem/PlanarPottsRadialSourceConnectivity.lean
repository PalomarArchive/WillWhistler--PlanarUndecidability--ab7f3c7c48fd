module

public import Undec.Core.Holant.Problem.PlanarPottsRadialRepeatedTileConnectivity
public import Undec.Core.Holant.Problem.PlanarPottsRadialSourceLeafJoin
public import Undec.Core.Holant.Source.MapFiniteLeafMatchingConnectivity

/-!
# Component paths in source-indexed radial joins

The base map has one connected component per radial tile. Source
rotation pairs add paths between those components. This module
expresses the resulting connectivity through the finite leaf-pair
spanning relation.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open Undec.Core.Holant.Source.Permutation

def radialSourceSpanningRel
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k) :
    Fin (repeatedRadialTileMapCode k hk code.edgeCount).dartCount →
    Fin (repeatedRadialTileMapCode k hk code.edgeCount).dartCount → Prop :=
  fun first second =>
    (repeatedRadialTileMapCode k hk code.edgeCount).ComponentStep first second ∨
      ∃ pair ∈ radialIndexedLeafPairs code hwell k hk,
        first = pair.1 ∧ second = pair.2

theorem radialSameTile_spanning
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k) (tile : Fin code.edgeCount)
    (first second : Fin (RadialTileDartCount k)) :
    Relation.EqvGen (radialSourceSpanningRel code hwell k hk)
      (radialRepeatedDart k hk code.edgeCount tile first)
      (radialRepeatedDart k hk code.edgeCount tile second) := by
  have h := radialRepeatedDart_sameTile_connected k hk code.edgeCount
    tile first second
  change Relation.EqvGen
    (repeatedRadialTileMapCode k hk code.edgeCount).ComponentStep
    (radialRepeatedDart k hk code.edgeCount tile first)
    (radialRepeatedDart k hk code.edgeCount tile second) at h
  apply eqvGen_map_of_rel id
    (sourceRelation :=
      (repeatedRadialTileMapCode k hk code.edgeCount).ComponentStep)
  · intro source target hstep
    exact Relation.EqvGen.rel _ _ (Or.inl hstep)
  · exact h

theorem radialRepeatedDart_surjective
    (k : ℕ) (hk : 0 < k) (count : ℕ)
    (dart : Fin (repeatedRadialTileMapCode k hk count).dartCount) :
    ∃ tile : Fin count, ∃ slot : Fin (RadialTileDartCount k),
      radialRepeatedDart k hk count tile slot = dart := by
  let pair := finProdFinEquiv.symm
    (Fin.cast (repeatedRadialTileMapCode_dartCount k hk count) dart)
  refine ⟨pair.1, pair.2, ?_⟩
  apply Fin.ext
  simp [radialRepeatedDart, pair]
  exact Nat.mod_add_div dart.val (RadialTileDartCount k)

/-- Two source-indexed boundary ports on one original source dart
belong to the same connected radial tile, regardless of side or
width index. -/
theorem radialSourceIndexedLeaf_sameDart_spanning
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (dart : Fin code.dartCount) (firstIndex secondIndex : Fin k)
    (firstSide secondSide : Bool) :
    Relation.EqvGen (radialSourceSpanningRel code hwell k hk)
      (radialSourceIndexedLeaf code hwell k hk
        ((dart, firstIndex), firstSide))
      (radialSourceIndexedLeaf code hwell k hk
        ((dart, secondIndex), secondSide)) := by
  let firstPort := radialIndexedTilePortEquiv code hwell k
    ((dart, firstIndex), firstSide)
  let secondPort := radialIndexedTilePortEquiv code hwell k
    ((dart, secondIndex), secondSide)
  have htile : firstPort.1 = secondPort.1 := rfl
  change Relation.EqvGen (radialSourceSpanningRel code hwell k hk)
    (radialRepeatedDart k hk code.edgeCount
      (radialRepresentativeNumbering code hwell firstPort.1)
      (radialLocalLeafDart k firstPort.2))
    (radialRepeatedDart k hk code.edgeCount
      (radialRepresentativeNumbering code hwell secondPort.1)
      (radialLocalLeafDart k secondPort.2))
  rw [← htile]
  exact radialSameTile_spanning code hwell k hk
    (radialRepresentativeNumbering code hwell firstPort.1)
    (radialLocalLeafDart k firstPort.2)
    (radialLocalLeafDart k secondPort.2)

/-- The source dart's lower endpoint labels its repeated radial tile. -/
noncomputable def radialSourceTileRepresentative
    (code : MapCode) (hwell : code.WellFormed)
    (dart : Fin code.dartCount) : RadialEdgeRepresentative code :=
  ((FinitePairing.boolProdLowerEndpointEquiv code.pairing
    hwell.2.1 hwell.2.2).symm dart).2

theorem radialSourceTileRepresentative_pairing
    (code : MapCode) (hwell : code.WellFormed)
    (dart : Fin code.dartCount) :
    radialSourceTileRepresentative code hwell (code.pairing dart) =
      radialSourceTileRepresentative code hwell dart := by
  apply Subtype.ext
  by_cases hsmall : dart < code.pairing dart
  · have hreverse : ¬ code.pairing dart < dart := by omega
    simp [radialSourceTileRepresentative,
      FinitePairing.boolProdLowerEndpointEquiv,
      hsmall, hreverse, hwell.2.1 dart]
  · have hreverse : code.pairing dart < dart := by
      have hne := hwell.2.2 dart
      omega
    simp [radialSourceTileRepresentative,
      FinitePairing.boolProdLowerEndpointEquiv,
      hsmall, hreverse, hwell.2.1 dart]

/-- The tile coordinate of a typed source port depends only on its
source edge, independently of the side and width index. -/
theorem radialIndexedTilePortEquiv_fst
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (port : RadialIndexedPort code k) :
    (radialIndexedTilePortEquiv code hwell k port).1 =
      radialSourceTileRepresentative code hwell port.1.1 := rfl

theorem radialSourceIndexedLeaf_sameRepresentative_spanning
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (first second : RadialIndexedPort code k)
    (hsame : radialSourceTileRepresentative code hwell first.1.1 =
      radialSourceTileRepresentative code hwell second.1.1) :
    Relation.EqvGen (radialSourceSpanningRel code hwell k hk)
      (radialSourceIndexedLeaf code hwell k hk first)
      (radialSourceIndexedLeaf code hwell k hk second) := by
  let firstPort := radialIndexedTilePortEquiv code hwell k first
  let secondPort := radialIndexedTilePortEquiv code hwell k second
  have htile : firstPort.1 = secondPort.1 := by
    rw [radialIndexedTilePortEquiv_fst,
      radialIndexedTilePortEquiv_fst]
    exact hsame
  change Relation.EqvGen (radialSourceSpanningRel code hwell k hk)
    (radialRepeatedDart k hk code.edgeCount
      (radialRepresentativeNumbering code hwell firstPort.1)
      (radialLocalLeafDart k firstPort.2))
    (radialRepeatedDart k hk code.edgeCount
      (radialRepresentativeNumbering code hwell secondPort.1)
      (radialLocalLeafDart k secondPort.2))
  rw [← htile]
  exact radialSameTile_spanning code hwell k hk
    (radialRepresentativeNumbering code hwell firstPort.1)
    (radialLocalLeafDart k firstPort.2)
    (radialLocalLeafDart k secondPort.2)

theorem radialSourceIndexedLeaf_pairing_spanning
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (dart : Fin code.dartCount) (index : Fin k) :
    Relation.EqvGen (radialSourceSpanningRel code hwell k hk)
      (radialSourceIndexedLeaf code hwell k hk ((dart, index), false))
      (radialSourceIndexedLeaf code hwell k hk
        ((code.pairing dart, index), false)) := by
  exact radialSourceIndexedLeaf_sameRepresentative_spanning
    code hwell k hk _ _
    (radialSourceTileRepresentative_pairing code hwell dart).symm

/-- A declared radial pair connects left-port anchors across one
source rotation step. -/
theorem radialSourceIndexedLeaf_rotation_spanning
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (dart : Fin code.dartCount) (index : Fin k) :
    Relation.EqvGen (radialSourceSpanningRel code hwell k hk)
      (radialSourceIndexedLeaf code hwell k hk ((dart, index), false))
      (radialSourceIndexedLeaf code hwell k hk
        ((code.rotation dart, index), false)) := by
  have hpair : radialIndexedLeafPair code hwell k hk (dart, index) ∈
      radialIndexedLeafPairs code hwell k hk :=
    radialIndexedLeafPair_mem code hwell k hk (dart, index)
  have hbridge : Relation.EqvGen
      (radialSourceSpanningRel code hwell k hk)
      (radialIndexedLeafPair code hwell k hk (dart, index)).1
      (radialIndexedLeafPair code hwell k hk (dart, index)).2 := by
    exact Relation.EqvGen.rel _ _
      (Or.inr ⟨radialIndexedLeafPair code hwell k hk (dart, index),
        hpair, rfl, rfl⟩)
  have hwithin := radialSourceIndexedLeaf_sameDart_spanning
    code hwell k hk (code.rotation dart) index index true false
  change Relation.EqvGen (radialSourceSpanningRel code hwell k hk)
    (radialSourceIndexedLeaf code hwell k hk ((dart, index), false))
    (radialSourceIndexedLeaf code hwell k hk
      ((code.rotation dart, index), true)) at hbridge
  exact Relation.EqvGen.trans _ _ _ hbridge hwithin

/-- The left boundary port at a fixed width index is a representative
dart for the source edge's tile. -/
noncomputable def radialSourceAnchor
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k) (index : Fin k)
    (dart : Fin code.dartCount) :
    Fin (repeatedRadialTileMapCode k hk code.edgeCount).dartCount :=
  radialSourceIndexedLeaf code hwell k hk ((dart, index), false)

/-- A source component path lifts to paths among its tile anchors. -/
theorem radialSourceAnchor_spanning_of_connected
    (code : MapCode) (hwell : code.WellFormed)
    (hconnected : code.Connected)
    (k : ℕ) (hk : 0 < k) (index : Fin k)
    (first second : Fin code.dartCount) :
    Relation.EqvGen (radialSourceSpanningRel code hwell k hk)
      (radialSourceAnchor code hwell k hk index first)
      (radialSourceAnchor code hwell k hk index second) := by
  have hsource : Relation.EqvGen code.ComponentStep first second :=
    (code.mem_reachableFrom_iff_eqvGen hwell first second).1
      (hconnected first second)
  apply eqvGen_map_of_rel
    (radialSourceAnchor code hwell k hk index)
    (sourceRelation := code.ComponentStep)
  · intro source target hstep
    rcases hstep with hrotation | hpairing
    · simpa only [radialSourceAnchor, hrotation] using
        radialSourceIndexedLeaf_rotation_spanning code hwell k hk
          source index
    · simpa only [radialSourceAnchor, hpairing] using
        radialSourceIndexedLeaf_pairing_spanning code hwell k hk
          source index
  · exact hsource

/-- Every numbered tile has a canonical source anchor on its smaller
paired dart. -/
theorem radialSourceAnchor_of_tile
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k) (index : Fin k)
    (tile : Fin code.edgeCount) :
    radialSourceAnchor code hwell k hk index
        ((radialRepresentativeNumbering code hwell).symm tile).val =
      radialRepeatedDart k hk code.edgeCount tile
        (radialLocalLeafDart k ((2 : Fin 4), index)) := by
  let representative := (radialRepresentativeNumbering code hwell).symm tile
  change radialIndexedTilePortLeaf code hwell k hk
      (radialIndexedTilePortEquiv code hwell k
        ((representative.val, index), false)) = _
  rw [radialIndexedTilePortEquiv_tl code hwell k representative index]
  change radialRepeatedDart k hk code.edgeCount
    (radialRepresentativeNumbering code hwell representative)
    (radialLocalLeafDart k ((2 : Fin 4), index)) = _
  rw [(radialRepresentativeNumbering code hwell).apply_symm_apply tile]

/-- Every base dart reaches the canonical source anchor of its tile
using only old component steps. -/
theorem radialSourceDart_spanning_to_anchor
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k) (index : Fin k)
    (dart : Fin (repeatedRadialTileMapCode k hk code.edgeCount).dartCount) :
    ∃ source : Fin code.dartCount,
      Relation.EqvGen (radialSourceSpanningRel code hwell k hk)
        dart (radialSourceAnchor code hwell k hk index source) := by
  obtain ⟨tile, slot, hnumber⟩ :=
    radialRepeatedDart_surjective k hk code.edgeCount dart
  let representative := (radialRepresentativeNumbering code hwell).symm tile
  refine ⟨representative.val, ?_⟩
  rw [← hnumber]
  have hanchor := radialSourceAnchor_of_tile
    code hwell k hk index tile
  change radialSourceAnchor code hwell k hk index representative.val = _
    at hanchor
  rw [hanchor]
  exact radialSameTile_spanning code hwell k hk tile slot
    (radialLocalLeafDart k ((2 : Fin 4), index))

/-- Source connectedness alone makes the radial leaf matching span
every tile; the geometric face trace is a separate obligation. -/
theorem radialSourceLeafPairs_spanning_of_connected
    (code : MapCode) (hwell : code.WellFormed)
    (hconnected : code.Connected)
    (k : ℕ) (hk : 0 < k) :
    (repeatedRadialTileMapCode k hk code.edgeCount).LeafPairSpanning
      (radialIndexedLeafPairs code hwell k hk) := by
  let index : Fin k := ⟨0, hk⟩
  intro first second
  change Relation.EqvGen (radialSourceSpanningRel code hwell k hk)
    first second
  obtain ⟨firstSource, hfirst⟩ :=
    radialSourceDart_spanning_to_anchor code hwell k hk index first
  obtain ⟨secondSource, hsecond⟩ :=
    radialSourceDart_spanning_to_anchor code hwell k hk index second
  have hsource := radialSourceAnchor_spanning_of_connected
    code hwell hconnected k hk index firstSource secondSource
  exact Relation.EqvGen.trans _ _ _ hfirst
    (Relation.EqvGen.trans _ _ _ hsource hsecond.symm)

/-- A certificate that the source rotation pairs span the repeated
tile components gives connectedness of the physical joined map. -/
theorem radialSourceJoinedMap_connected_of_spanning
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (hspan : (repeatedRadialTileMapCode k hk code.edgeCount).LeafPairSpanning
      (radialIndexedLeafPairs code hwell k hk)) :
    (radialSourceJoinedMap code hwell k hk).Connected := by
  exact (repeatedRadialTileMapCode k hk code.edgeCount)
    |>.joinLeafPairs_connected_of_spanning
      (repeatedRadialTileMapCode_isPlanar k hk code.edgeCount).1
      (radialIndexedLeafPairs code hwell k hk)
      (radialIndexedLeafPairs_disjoint code hwell k hk)
      (radialIndexedLeafPairs_fixed code hwell k hk)
      hspan

/-- Gluing the source-indexed radial leaves of a connected source
produces a connected map at every positive width. -/
theorem radialSourceJoinedMap_connected_of_source
    (code : MapCode) (hwell : code.WellFormed)
    (hconnected : code.Connected)
    (k : ℕ) (hk : 0 < k) :
    (radialSourceJoinedMap code hwell k hk).Connected :=
  radialSourceJoinedMap_connected_of_spanning code hwell k hk
    (radialSourceLeafPairs_spanning_of_connected
      code hwell hconnected k hk)

end Undec.Core.Holant.Problem
