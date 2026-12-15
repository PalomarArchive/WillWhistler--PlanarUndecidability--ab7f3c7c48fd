module

public import Undec.Core.Holant.Problem.PlanarPottsRadialIndexedTilePorts
public import Undec.Core.Holant.Problem.PlanarPottsRadialRepeatedTiles
public import Undec.Core.Holant.Problem.PlanarPottsRepresentativeCount
public import Undec.Core.Holant.Source.MapFiniteLeafMatchingJoin
public import Mathlib.Data.Finset.Sort
public import Mathlib.Tactic
/-!
# Numbered radial leaves for indexed source ports

Each source edge selects its tile by the increasing lower paired dart.
The source rotation pairs a left port with the next dart's right port.
The arithmetic tile numbering sends that typed port to its leaf dart
inside the corresponding block of the repeated disjoint tile map.
The resulting finite pair list uses every endpoint at most once, and
all selected endpoints are fixed by the base rotation.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem
open Undec.Core.Holant.Source

/-- Increasing lower-endpoint order numbers the paired source edges. -/
noncomputable def radialRepresentativeNumbering
    (code : MapCode) (hwell : code.WellFormed) :
    RadialEdgeRepresentative code ≃ Fin code.edgeCount := by
  classical
  letI : LinearOrder (RadialEdgeRepresentative code) :=
    (inferInstance : LinearOrder {d : Fin code.dartCount // d < code.pairing d})
  letI : Fintype (RadialEdgeRepresentative code) :=
    (inferInstance : Fintype {d : Fin code.dartCount // d < code.pairing d})
  have hcard : Fintype.card (RadialEdgeRepresentative code) = code.edgeCount := by
    calc
      Fintype.card (RadialEdgeRepresentative code) =
          (Finset.univ.filter (fun d : Fin code.dartCount =>
            d < code.pairing d)).card := by
        change Fintype.card {d : Fin code.dartCount // d < code.pairing d} = _
        rw [Fintype.card_subtype]
      _ = code.edgeCount :=
        planarPottsEdgeRepresentatives_card_eq_edgeCount code hwell
  exact (Fintype.orderIsoFinOfCardEq _ hcard).symm.toEquiv

/-- Arithmetic dart number of a physical boundary leaf in one tile. -/
def radialLocalLeafDart (k : ℕ) (port : RadialBoundaryPort k) :
    Fin (RadialTileDartCount k) :=
  radialTileDartNumberEquiv k (.inr port)

theorem radialLocalLeafDart_fixed (k : ℕ) (hk : 0 < k)
    (port : RadialBoundaryPort k) :
    (radialTileArithmeticMapCode k hk).rotation
      (radialLocalLeafDart k port) = radialLocalLeafDart k port := by
  simpa [radialLocalLeafDart, radialTileRotation] using
    radialTileArithmeticMapCode_rotation_encode k hk (.inr port)

/-- Place a tile dart in its numbered block of the repeated disjoint map. -/
def radialRepeatedDart (k : ℕ) (hk : 0 < k)
    (count : ℕ) (tile : Fin count)
    (dart : Fin (RadialTileDartCount k)) :
    Fin (repeatedRadialTileMapCode k hk count).dartCount :=
  Fin.cast (repeatedRadialTileMapCode_dartCount k hk count).symm
    (finProdFinEquiv (tile, dart))


theorem radialRepeatedDart_val (k : ℕ) (hk : 0 < k)
    (count : ℕ) (tile : Fin count)
    (dart : Fin (RadialTileDartCount k)) :
    (radialRepeatedDart k hk count tile dart).val =
      tile.val * RadialTileDartCount k + dart.val := by
  simp only [radialRepeatedDart, Fin.val_cast, finProdFinEquiv_apply_val]
  ac_rfl


theorem radialRepeatedDart_injective (k : ℕ) (hk : 0 < k)
    (count : ℕ) :
    Function.Injective (fun pair : Fin count × Fin (RadialTileDartCount k) =>
      radialRepeatedDart k hk count pair.1 pair.2) := by
  intro first second heq
  apply finProdFinEquiv.injective
  exact Fin.cast_injective _ heq

theorem radialRepeatedDart_fixed (k : ℕ) (hk : 0 < k)
    (count : ℕ) (tile : Fin count)
    (dart : Fin (RadialTileDartCount k))
    (hfixed : (radialTileArithmeticMapCode k hk).rotation dart = dart) :
    (repeatedRadialTileMapCode k hk count).rotation
      (radialRepeatedDart k hk count tile dart) =
        radialRepeatedDart k hk count tile dart := by
  induction count with
  | zero => exact Fin.elim0 tile
  | succ count ih =>
      by_cases hlt : tile.val < count
      · let oldTile : Fin count := ⟨tile.val, hlt⟩
        have hnumber : radialRepeatedDart k hk (count + 1) tile dart =
            finSumFinEquiv (Sum.inl
              (radialRepeatedDart k hk count oldTile dart)) := by
          apply Fin.ext
          simp only [radialRepeatedDart_val, finSumFinEquiv_apply_left,
            Fin.val_castAdd]
          rfl
        rw [hnumber]
        exact MapCode.disjointSum_rotation_fixed_left
          (repeatedRadialTileMapCode k hk count)
          (radialTileArithmeticMapCode k hk)
          (radialRepeatedDart k hk count oldTile dart)
          (ih oldTile)
      · have heq : tile.val = count := by omega
        have hnumber : radialRepeatedDart k hk (count + 1) tile dart =
            finSumFinEquiv (Sum.inr dart) := by
          apply Fin.ext
          simp only [radialRepeatedDart_val, finSumFinEquiv_apply_right,
            Fin.val_natAdd, repeatedRadialTileMapCode_dartCount]
          simp [heq]
        rw [hnumber]
        exact MapCode.disjointSum_rotation_fixed_right
          (repeatedRadialTileMapCode k hk count)
          (radialTileArithmeticMapCode k hk) dart hfixed


/-- Numbered leaf dart of a physical tile port in the repeated base. -/
noncomputable def radialIndexedTilePortLeaf
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (port : RadialEdgeRepresentative code × RadialBoundaryPort k) :
    Fin (repeatedRadialTileMapCode k hk code.edgeCount).dartCount :=
  radialRepeatedDart k hk code.edgeCount
    (radialRepresentativeNumbering code hwell port.1)
    (radialLocalLeafDart k port.2)

theorem radialLocalLeafDart_injective (k : ℕ) :
    Function.Injective (radialLocalLeafDart k) := by
  intro first second heq
  have h := (radialTileDartNumberEquiv k).injective heq
  exact Sum.inr.inj h

theorem radialIndexedTilePortLeaf_injective
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k) :
    Function.Injective (radialIndexedTilePortLeaf code hwell k hk) := by
  intro first second heq
  unfold radialIndexedTilePortLeaf at heq
  change (fun pair : Fin code.edgeCount × Fin (RadialTileDartCount k) =>
    radialRepeatedDart k hk code.edgeCount pair.1 pair.2)
      ((radialRepresentativeNumbering code hwell first.1),
       radialLocalLeafDart k first.2) =
    (fun pair : Fin code.edgeCount × Fin (RadialTileDartCount k) =>
      radialRepeatedDart k hk code.edgeCount pair.1 pair.2)
      ((radialRepresentativeNumbering code hwell second.1),
       radialLocalLeafDart k second.2) at heq
  have hp := radialRepeatedDart_injective k hk code.edgeCount heq
  apply Prod.ext
  · exact (radialRepresentativeNumbering code hwell).injective
      (congrArg Prod.fst hp)
  · exact (radialLocalLeafDart_injective k)
      (congrArg Prod.snd hp)

theorem radialIndexedTilePortLeaf_fixed
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (port : RadialEdgeRepresentative code × RadialBoundaryPort k) :
    (repeatedRadialTileMapCode k hk code.edgeCount).rotation
      (radialIndexedTilePortLeaf code hwell k hk port) =
        radialIndexedTilePortLeaf code hwell k hk port := by
  exact radialRepeatedDart_fixed k hk code.edgeCount
    (radialRepresentativeNumbering code hwell port.1)
    (radialLocalLeafDart k port.2)
    (radialLocalLeafDart_fixed k hk port.2)


/-- Numbered leaf dart of a typed left/right source port. -/
noncomputable def radialSourceIndexedLeaf
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (port : RadialIndexedPort code k) :
    Fin (repeatedRadialTileMapCode k hk code.edgeCount).dartCount :=
  radialIndexedTilePortLeaf code hwell k hk
    (radialIndexedTilePortEquiv code hwell k port)

theorem radialSourceIndexedLeaf_injective
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k) :
    Function.Injective (radialSourceIndexedLeaf code hwell k hk) :=
  (radialIndexedTilePortLeaf_injective code hwell k hk).comp
    (radialIndexedTilePortEquiv code hwell k).injective

theorem radialSourceIndexedLeaf_fixed
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (port : RadialIndexedPort code k) :
    (repeatedRadialTileMapCode k hk code.edgeCount).rotation
      (radialSourceIndexedLeaf code hwell k hk port) =
        radialSourceIndexedLeaf code hwell k hk port :=
  radialIndexedTilePortLeaf_fixed code hwell k hk _

/-- One source rotation join between its left and successor right ports. -/
noncomputable def radialIndexedLeafPair
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (site : Fin code.dartCount × Fin k) :
    Fin (repeatedRadialTileMapCode k hk code.edgeCount).dartCount ×
    Fin (repeatedRadialTileMapCode k hk code.edgeCount).dartCount :=
  (radialSourceIndexedLeaf code hwell k hk (site, false),
   radialSourceIndexedLeaf code hwell k hk
     ((code.rotation site.1, site.2), true))

/-- Enumerate all source rotation joins in source-dart and type order. -/
noncomputable def radialIndexedLeafPairs
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k) :
    List (Fin (repeatedRadialTileMapCode k hk code.edgeCount).dartCount ×
      Fin (repeatedRadialTileMapCode k hk code.edgeCount).dartCount) :=
  List.ofFn (fun number : Fin (code.dartCount * k) =>
    radialIndexedLeafPair code hwell k hk (finProdFinEquiv.symm number))

/-- Every source dart and type contributes its rotation pair. -/
theorem radialIndexedLeafPair_mem
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (site : Fin code.dartCount × Fin k) :
    radialIndexedLeafPair code hwell k hk site ∈
      radialIndexedLeafPairs code hwell k hk := by
  apply List.mem_ofFn.mpr
  exact ⟨finProdFinEquiv site, by simp⟩

/-- The pair agrees with the physical tile-port matching. -/
theorem radialIndexedLeafPair_matching
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (site : Fin code.dartCount × Fin k) :
    (radialIndexedLeafPair code hwell k hk site).2 =
      radialIndexedTilePortLeaf code hwell k hk
        (radialIndexedTilePortPairing code hwell k
          (radialIndexedTilePortEquiv code hwell k (site, false))) := by
  simpa only [radialIndexedLeafPair, radialSourceIndexedLeaf] using
    congrArg (radialIndexedTilePortLeaf code hwell k hk)
      (radialIndexedTilePortPairing_left code hwell k site.1 site.2).symm


private theorem leafPairEndpoints_perm_sides {n : ℕ}
    (pairs : List (Fin n × Fin n)) :
    (MapCode.leafPairEndpoints pairs).Perm
      (pairs.map Prod.fst ++ pairs.map Prod.snd) := by
  induction pairs with
  | nil => simp [MapCode.leafPairEndpoints]
  | cons pair rest ih =>
      simp only [MapCode.leafPairEndpoints, List.map_cons]
      change (pair.1 :: pair.2 :: MapCode.leafPairEndpoints rest).Perm
        (pair.1 :: (rest.map Prod.fst ++ pair.2 :: rest.map Prod.snd))
      apply List.Perm.cons
      have hfirst := List.Perm.cons pair.2 ih
      have hsecond : (pair.2 ::
          (rest.map Prod.fst ++ rest.map Prod.snd)).Perm
            (rest.map Prod.fst ++ pair.2 :: rest.map Prod.snd) := by
        simpa [List.cons_append, List.append_assoc] using
          (List.perm_append_comm (l₁ := [pair.2])
            (l₂ := rest.map Prod.fst)).append_right (rest.map Prod.snd)
      exact hfirst.trans hsecond

/-- No leaf dart occurs in two source rotation joins. -/
theorem radialIndexedLeafPairs_disjoint
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k) :
    MapCode.LeafPairsDisjoint (radialIndexedLeafPairs code hwell k hk) := by
  let e := finProdFinEquiv (m := code.dartCount) (n := k)
  let left : Fin (code.dartCount * k) →
      Fin (repeatedRadialTileMapCode k hk code.edgeCount).dartCount :=
    fun number => radialSourceIndexedLeaf code hwell k hk
      (e.symm number, false)
  let right : Fin (code.dartCount * k) →
      Fin (repeatedRadialTileMapCode k hk code.edgeCount).dartCount :=
    fun number => radialSourceIndexedLeaf code hwell k hk
      ((code.rotation (e.symm number).1, (e.symm number).2), true)
  have hleft : Function.Injective left := by
    intro first second heq
    have hp := (radialSourceIndexedLeaf_injective code hwell k hk) heq
    exact e.symm.injective (congrArg Prod.fst hp)
  have hright : Function.Injective right := by
    intro first second heq
    have hp := (radialSourceIndexedLeaf_injective code hwell k hk) heq
    apply e.symm.injective
    apply Prod.ext
    · exact hwell.1.1 (congrArg (fun p => p.1.1) hp)
    · exact congrArg (fun p => p.1.2) hp
  have hcross : ∀ first second, left first ≠ right second := by
    intro first second heq
    have hp := (radialSourceIndexedLeaf_injective code hwell k hk) heq
    have hb := congrArg Prod.snd hp
    cases hb
  have hside : (List.ofFn left ++ List.ofFn right).Nodup := by
    apply List.nodup_append'.mpr
    refine ⟨List.nodup_ofFn_ofInjective hleft,
      List.nodup_ofFn_ofInjective hright, ?_⟩
    intro dart hfirst hsecond
    obtain ⟨first, rfl⟩ := List.mem_ofFn.mp hfirst
    obtain ⟨second, heq⟩ := List.mem_ofFn.mp hsecond
    exact hcross first second heq.symm
  unfold MapCode.LeafPairsDisjoint
  apply (leafPairEndpoints_perm_sides _).nodup_iff.mpr
  simpa [radialIndexedLeafPairs, radialIndexedLeafPair,
    left, right, List.map_ofFn, Function.comp_def, e] using hside


private theorem mem_leafPairEndpoints_iff {n : ℕ}
    (pairs : List (Fin n × Fin n)) (dart : Fin n) :
    dart ∈ MapCode.leafPairEndpoints pairs ↔
      ∃ pair ∈ pairs, dart = pair.1 ∨ dart = pair.2 := by
  induction pairs with
  | nil => simp [MapCode.leafPairEndpoints]
  | cons pair rest ih =>
      simp only [MapCode.leafPairEndpoints, List.mem_cons, ih]
      constructor
      · intro h
        rcases h with h | h | h
        · exact ⟨pair, by simp, Or.inl h⟩
        · exact ⟨pair, by simp, Or.inr h⟩
        · obtain ⟨later, hlater, hside⟩ := h
          exact ⟨later, by simp [hlater], hside⟩
      · rintro ⟨later, hlater, hside⟩
        rcases hlater with rfl | hlater
        · rcases hside with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨later, hlater, hside⟩)

/-- Every listed endpoint is a rotation-fixed leaf of the repeated base. -/
theorem radialIndexedLeafPairs_fixed
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k) :
    ∀ dart ∈ MapCode.leafPairEndpoints
        (radialIndexedLeafPairs code hwell k hk),
      (repeatedRadialTileMapCode k hk code.edgeCount).rotation dart = dart := by
  intro dart hdart
  obtain ⟨pair, hpair, hside⟩ :=
    (mem_leafPairEndpoints_iff _ dart).mp hdart
  obtain ⟨number, hnumber⟩ := List.mem_ofFn.mp hpair
  subst pair
  rcases hside with hfirst | hsecond
  · subst dart
    exact radialSourceIndexedLeaf_fixed code hwell k hk _
  · subst dart
    exact radialSourceIndexedLeaf_fixed code hwell k hk _

/-- The list has one pair for each source dart and type. -/
@[simp] theorem radialIndexedLeafPairs_length
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k) :
    (radialIndexedLeafPairs code hwell k hk).length =
      code.dartCount * k := by
  simp [radialIndexedLeafPairs]


theorem radialLocalLeafDart_val (k : ℕ) (port : RadialBoundaryPort k) :
    (radialLocalLeafDart k port).val =
      RadialVertexDartCount k * 3 + port.1.val * k + port.2.val := by
  simp [radialLocalLeafDart, radialTileDartNumberEquiv,
    finSumFinEquiv, finProdFinEquiv]
  ac_rfl

theorem radialIndexedTilePortLeaf_val
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (port : RadialEdgeRepresentative code × RadialBoundaryPort k) :
    (radialIndexedTilePortLeaf code hwell k hk port).val =
      (radialRepresentativeNumbering code hwell port.1).val *
        RadialTileDartCount k +
      (RadialVertexDartCount k * 3 + port.2.1.val * k + port.2.2.val) := by
  rw [radialIndexedTilePortLeaf, radialRepeatedDart_val,
    radialLocalLeafDart_val]

end Undec.Core.Holant.Problem
