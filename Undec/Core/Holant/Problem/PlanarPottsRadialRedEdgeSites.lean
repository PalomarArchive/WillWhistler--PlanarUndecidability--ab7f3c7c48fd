module

public import Undec.Core.Holant.Problem.PlanarPottsRadialSourceConnectivity
public import Undec.Core.Holant.Problem.PlanarPottsDartExpansionCode
public import Undec.Core.Holant.Problem.PlanarPottsSeriesSubdivideAll

/-!
# Red edge sites in the compact radial map

The full radial tile uses modes zero and one for blue darts, mode two
for a red dart at a trivalent vertex, and a separate dart at each red
boundary leaf. This classifier is invariant under the physical edge
pairing. Source leaf joins change rotation only, so the same edge
classification applies to every tile of the compact joined map.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

/-- The physical red/blue classification of a typed tile dart. -/
def radialTileDartIsRed {k : ℕ} : RadialTileDart k → Bool
  | .inl (_, mode) => decide (mode.val = 2)
  | .inr _ => true

/-- Both darts of a tile edge have the same physical colour. -/
theorem radialTileDartIsRed_mate (k : ℕ) (hk : 0 < k)
    (dart : RadialTileDart k) :
    radialTileDartIsRed (radialTileDartMate k hk dart) =
      radialTileDartIsRed dart := by
  rcases dart with ⟨label, mode⟩ | port
  · fin_cases mode
    · simp [radialTileDartMate, radialTileDartIsRed]
    · simp [radialTileDartMate, radialTileDartIsRed]
    · rcases label with port | ⟨site, side⟩
      · simp [radialTileDartMate, radialTileDartIsRed]
      · cases side <;> simp [radialTileDartMate,
          radialTileDartIsRed]
  · simp [radialTileDartMate, radialTileDartIsRed]

/-- Red/blue classification on the public arithmetic dart numbers. -/
def radialTileNumericDartIsRed (k : ℕ)
    (dart : Fin (RadialTileDartCount k)) : Bool :=
  radialTileDartIsRed ((radialTileDartNumberEquiv k).symm dart)

/-- Pairing the arithmetic tile preserves the red/blue bit. -/
theorem radialTileNumericDartIsRed_pairing (k : ℕ) (hk : 0 < k)
    (dart : Fin (RadialTileDartCount k)) :
    radialTileNumericDartIsRed k
        ((radialTileArithmeticMapCode k hk).pairing dart) =
      radialTileNumericDartIsRed k dart := by
  obtain ⟨typed, rfl⟩ := (radialTileDartNumberEquiv k).surjective dart
  rw [radialTileArithmeticMapCode_pairing_encode]
  simpa only [radialTileNumericDartIsRed,
    Equiv.symm_apply_apply] using radialTileDartIsRed_mate k hk typed

/-- The smaller numbered dart of each red edge in one full tile. -/
def radialTileRedEdgeSites (k : ℕ) (hk : 0 < k) :
    List (Fin (RadialTileDartCount k)) :=
  (Potts.edgeRepresentatives (radialTileArithmeticMapCode k hk)).filter
    (radialTileNumericDartIsRed k)

/-- A selected red site is a representative of one physical edge. -/
theorem radialTileRedEdgeSites_mem_iff (k : ℕ) (hk : 0 < k)
    (dart : Fin (RadialTileDartCount k)) :
    dart ∈ radialTileRedEdgeSites k hk ↔
      dart < (radialTileArithmeticMapCode k hk).pairing dart ∧
        radialTileNumericDartIsRed k dart = true := by
  constructor
  · intro hsite
    obtain ⟨hrep, hred⟩ := List.mem_filter.mp hsite
    exact ⟨(Potts.mem_edgeRepresentatives_iff _ _).mp hrep, hred⟩
  · rintro ⟨hrep, hred⟩
    exact List.mem_filter.mpr
      ⟨(Potts.mem_edgeRepresentatives_iff _ _).mpr hrep, hred⟩

/-- Every selected edge has a red dart at its opposite endpoint. -/
theorem radialTileRedEdgeSites_partner_red (k : ℕ) (hk : 0 < k)
    (dart : Fin (RadialTileDartCount k))
    (hsite : dart ∈ radialTileRedEdgeSites k hk) :
    radialTileNumericDartIsRed k
      ((radialTileArithmeticMapCode k hk).pairing dart) = true := by
  rw [radialTileNumericDartIsRed_pairing]
  exact (radialTileRedEdgeSites_mem_iff k hk dart).mp hsite |>.2

/-- One boundary label or one internal split site per tile red edge. -/
abbrev RadialTileRedEdgeLabel (k : ℕ) :=
  RadialBoundaryPort k ⊕ RadialRedSite k

/-- Consecutive red-edge labels, with the boundary family first. -/
def radialTileRedEdgeLabelNumberEquiv (k : ℕ) :
    RadialTileRedEdgeLabel k ≃
      Fin (4 * k + RadialRedSiteDartCount k) :=
  (Equiv.sumCongr
    (finProdFinEquiv : RadialBoundaryPort k ≃ Fin (4 * k))
    (radialRedSiteNumberEquiv k)).trans finSumFinEquiv

/-- A red edge's boundary dart or side-zero internal dart. -/
def radialTileRedEdgeTypedSite {k : ℕ} :
    RadialTileRedEdgeLabel k → RadialTileDart k
  | .inl port => .inl (.inl port, 2)
  | .inr site => .inl (.inr (site, false), 2)

theorem radialTileRedEdgeTypedSite_injective (k : ℕ) :
    Function.Injective
      (radialTileRedEdgeTypedSite :
        RadialTileRedEdgeLabel k → RadialTileDart k) := by
  intro first second heq
  cases first <;> cases second <;>
    simp [radialTileRedEdgeTypedSite] at heq ⊢
  all_goals exact heq

/-- Numeric original dart chosen for one red edge. -/
def radialTileRedEdgeNumericSite (k : ℕ)
    (edge : RadialTileRedEdgeLabel k) :
    Fin (RadialTileDartCount k) :=
  radialTileDartNumberEquiv k (radialTileRedEdgeTypedSite edge)

theorem radialTileRedEdgeNumericSite_injective (k : ℕ) :
    Function.Injective (radialTileRedEdgeNumericSite k) :=
  (radialTileDartNumberEquiv k).injective.comp
    (radialTileRedEdgeTypedSite_injective k)

/-- Explicit order of the red edge sites in one tile. -/
def radialTileRedEdgeNumericSiteList (k : ℕ) :
    List (Fin (RadialTileDartCount k)) :=
  List.ofFn fun index : Fin (4 * k + RadialRedSiteDartCount k) =>
    radialTileRedEdgeNumericSite k
      ((radialTileRedEdgeLabelNumberEquiv k).symm index)

theorem radialTileRedEdgeNumericSiteList_nodup (k : ℕ) :
    (radialTileRedEdgeNumericSiteList k).Nodup := by
  unfold radialTileRedEdgeNumericSiteList
  apply List.nodup_ofFn.mpr
  exact (radialTileRedEdgeNumericSite_injective k).comp
    (radialTileRedEdgeLabelNumberEquiv k).symm.injective

theorem radialTileRedEdgeNumericSiteList_length
    (k : ℕ) (hk : 0 < k) :
    (radialTileRedEdgeNumericSiteList k).length =
      2 * k * (k + 1) := by
  simp [radialTileRedEdgeNumericSiteList,
    RadialRedSiteDartCount]
  have hsub : k - 1 + 1 = k := by omega
  nlinarith

theorem radialTileRedEdgeNumericSiteList_mem_iff (k : ℕ)
    (dart : Fin (RadialTileDartCount k)) :
    dart ∈ radialTileRedEdgeNumericSiteList k ↔
      ∃ edge : RadialTileRedEdgeLabel k,
        radialTileRedEdgeNumericSite k edge = dart := by
  simp only [radialTileRedEdgeNumericSiteList, List.mem_ofFn]
  constructor
  · rintro ⟨index, hindex⟩
    exact ⟨(radialTileRedEdgeLabelNumberEquiv k).symm index,
      hindex⟩
  · rintro ⟨edge, hedge⟩
    exact ⟨radialTileRedEdgeLabelNumberEquiv k edge,
      by simpa using hedge⟩

/-- Every explicit site and its mate are physically red. -/
theorem radialTileRedEdgeNumericSite_red (k : ℕ)
    (edge : RadialTileRedEdgeLabel k) :
    radialTileNumericDartIsRed k
      (radialTileRedEdgeNumericSite k edge) = true := by
  cases edge <;>
    simp [radialTileNumericDartIsRed,
      radialTileRedEdgeNumericSite,
      radialTileRedEdgeTypedSite, radialTileDartIsRed]

/-- A selected typed dart is never the mate of another selected site. -/
theorem radialTileRedEdgeTypedSite_mate_ne_site
    (k : ℕ) (hk : 0 < k)
    (first second : RadialTileRedEdgeLabel k) :
    radialTileDartMate k hk
        (radialTileRedEdgeTypedSite first) ≠
      radialTileRedEdgeTypedSite second := by
  cases first <;> cases second <;>
    simp [radialTileRedEdgeTypedSite, radialTileDartMate]

/-- Every red dart is a selected site or the mate of one. -/
theorem radialTileRedEdgeTypedSite_covers_red
    (k : ℕ) (hk : 0 < k) (dart : RadialTileDart k)
    (hred : radialTileDartIsRed dart = true) :
    ∃ edge : RadialTileRedEdgeLabel k,
      dart = radialTileRedEdgeTypedSite edge ∨
        dart = radialTileDartMate k hk
          (radialTileRedEdgeTypedSite edge) := by
  rcases dart with ⟨label, mode⟩ | port
  · fin_cases mode
    · simp [radialTileDartIsRed] at hred
    · simp [radialTileDartIsRed] at hred
    · rcases label with port | ⟨site, side⟩
      · exact ⟨.inl port, Or.inl rfl⟩
      · cases side
        · exact ⟨.inr site, Or.inl rfl⟩
        · refine ⟨.inr site, Or.inr ?_⟩
          simp [radialTileRedEdgeTypedSite, radialTileDartMate]
  · refine ⟨.inl port, Or.inr ?_⟩
    simp [radialTileRedEdgeTypedSite, radialTileDartMate]

/-- The arithmetic tile's selected red darts lie on distinct edges. -/
theorem radialTileRedEdgeNumericSite_pairing_ne
    (k : ℕ) (hk : 0 < k)
    (first second : RadialTileRedEdgeLabel k) :
    (radialTileArithmeticMapCode k hk).pairing
        (radialTileRedEdgeNumericSite k first) ≠
      radialTileRedEdgeNumericSite k second := by
  intro heq
  have hencode := radialTileArithmeticMapCode_pairing_encode
    k hk (radialTileRedEdgeTypedSite first)
  change (radialTileArithmeticMapCode k hk).pairing
      (radialTileDartNumberEquiv k
        (radialTileRedEdgeTypedSite first)) =
    radialTileDartNumberEquiv k
      (radialTileRedEdgeTypedSite second) at heq
  rw [hencode] at heq
  exact radialTileRedEdgeTypedSite_mate_ne_site k hk first second
    ((radialTileDartNumberEquiv k).injective heq)

/-- Every arithmetic red dart belongs to one selected red edge. -/
theorem radialTileRedEdgeNumericSite_covers_red
    (k : ℕ) (hk : 0 < k)
    (dart : Fin (RadialTileDartCount k))
    (hred : radialTileNumericDartIsRed k dart = true) :
    ∃ edge : RadialTileRedEdgeLabel k,
      dart = radialTileRedEdgeNumericSite k edge ∨
        dart = (radialTileArithmeticMapCode k hk).pairing
          (radialTileRedEdgeNumericSite k edge) := by
  obtain ⟨typed, rfl⟩ := (radialTileDartNumberEquiv k).surjective dart
  have htyped : radialTileDartIsRed typed = true := by
    simpa [radialTileNumericDartIsRed] using hred
  obtain ⟨edge, hsite | hmate⟩ :=
    radialTileRedEdgeTypedSite_covers_red k hk typed htyped
  · exact ⟨edge, Or.inl (congrArg (radialTileDartNumberEquiv k) hsite)⟩
  · refine ⟨edge, Or.inr ?_⟩
    rw [radialTileRedEdgeNumericSite,
      radialTileArithmeticMapCode_pairing_encode]
    exact congrArg (radialTileDartNumberEquiv k) hmate

/-- Numbered copy of one explicit red site in a repeated tile map. -/
def radialRepeatedRedEdgeNumericSite (k : ℕ) (hk : 0 < k)
    (count : ℕ) (tile : Fin count)
    (edge : RadialTileRedEdgeLabel k) :
    Fin (repeatedRadialTileMapCode k hk count).dartCount :=
  radialRepeatedDart k hk count tile
    (radialTileRedEdgeNumericSite k edge)

theorem radialRepeatedRedEdgeNumericSite_injective
    (k : ℕ) (hk : 0 < k) (count : ℕ) :
    Function.Injective
      (fun pair : Fin count × RadialTileRedEdgeLabel k =>
        radialRepeatedRedEdgeNumericSite k hk count pair.1 pair.2) := by
  intro first second heq
  have hpair :
      (first.1, radialTileRedEdgeNumericSite k first.2) =
        (second.1, radialTileRedEdgeNumericSite k second.2) :=
    radialRepeatedDart_injective k hk count
      (by simpa [radialRepeatedRedEdgeNumericSite] using heq)
  obtain ⟨htile, hedge⟩ := Prod.mk.inj hpair
  exact Prod.ext htile
    ((radialTileRedEdgeNumericSite_injective k) hedge)

/-- Arithmetic site lookup on a tile number and a red-edge number. -/
def radialRepeatedRedEdgeNumericSiteAt (k : ℕ) (hk : 0 < k)
    (count : ℕ) (tile : Fin count)
    (red : Fin (4 * k + RadialRedSiteDartCount k)) :
    Fin (repeatedRadialTileMapCode k hk count).dartCount :=
  radialRepeatedRedEdgeNumericSite k hk count tile
    ((radialTileRedEdgeLabelNumberEquiv k).symm red)

/-- Finite order: tiles in order, then their red edges. -/
def radialRepeatedRedEdgeNumericSiteList
    (k : ℕ) (hk : 0 < k) (count : ℕ) :
    List (Fin (repeatedRadialTileMapCode k hk count).dartCount) :=
  List.ofFn fun index :
      Fin (count * (4 * k + RadialRedSiteDartCount k)) =>
    let tileRed := (finProdFinEquiv :
      Fin count × Fin (4 * k + RadialRedSiteDartCount k) ≃
        Fin (count * (4 * k + RadialRedSiteDartCount k))).symm index
    radialRepeatedRedEdgeNumericSiteAt k hk count tileRed.1 tileRed.2

theorem radialRepeatedRedEdgeNumericSiteList_length
    (k : ℕ) (hk : 0 < k) (count : ℕ) :
    (radialRepeatedRedEdgeNumericSiteList k hk count).length =
      count * (2 * k * (k + 1)) := by
  have htile :
      4 * k + RadialRedSiteDartCount k =
        2 * k * (k + 1) := by
    dsimp [RadialRedSiteDartCount]
    have hsub : k - 1 + 1 = k := by omega
    nlinarith
  simpa only [radialRepeatedRedEdgeNumericSiteList,
    List.length_ofFn] using congrArg (count * ·) htile

theorem radialRepeatedRedEdgeNumericSiteList_nodup
    (k : ℕ) (hk : 0 < k) (count : ℕ) :
    (radialRepeatedRedEdgeNumericSiteList k hk count).Nodup := by
  unfold radialRepeatedRedEdgeNumericSiteList
  apply List.nodup_ofFn.mpr
  intro first second heq
  let e : Fin count × Fin (4 * k + RadialRedSiteDartCount k) ≃
      Fin (count * (4 * k + RadialRedSiteDartCount k)) :=
    finProdFinEquiv
  apply e.symm.injective
  have hpair :
      (e.symm first).1 = (e.symm second).1 ∧
        (radialTileRedEdgeLabelNumberEquiv k).symm
          (e.symm first).2 =
          (radialTileRedEdgeLabelNumberEquiv k).symm
            (e.symm second).2 := by
    change radialRepeatedRedEdgeNumericSite k hk count
        (e.symm first).1
        ((radialTileRedEdgeLabelNumberEquiv k).symm
          (e.symm first).2) =
      radialRepeatedRedEdgeNumericSite k hk count
        (e.symm second).1
        ((radialTileRedEdgeLabelNumberEquiv k).symm
          (e.symm second).2) at heq
    exact Prod.mk.inj
      (radialRepeatedRedEdgeNumericSite_injective
        k hk count heq)
  apply Prod.ext hpair.1
  exact (radialTileRedEdgeLabelNumberEquiv k).symm.injective hpair.2

theorem radialRepeatedRedEdgeNumericSiteList_mem_iff
    (k : ℕ) (hk : 0 < k) (count : ℕ)
    (dart : Fin (repeatedRadialTileMapCode k hk count).dartCount) :
    dart ∈ radialRepeatedRedEdgeNumericSiteList k hk count ↔
      ∃ tile : Fin count, ∃ edge : RadialTileRedEdgeLabel k,
        radialRepeatedRedEdgeNumericSite k hk count tile edge = dart := by
  simp only [radialRepeatedRedEdgeNumericSiteList, List.mem_ofFn]
  constructor
  · rintro ⟨index, hindex⟩
    let e : Fin count × Fin (4 * k + RadialRedSiteDartCount k) ≃
        Fin (count * (4 * k + RadialRedSiteDartCount k)) :=
      finProdFinEquiv
    exact ⟨(e.symm index).1,
      (radialTileRedEdgeLabelNumberEquiv k).symm (e.symm index).2,
      hindex⟩
  · rintro ⟨tile, edge, hedge⟩
    let e : Fin count × Fin (4 * k + RadialRedSiteDartCount k) ≃
        Fin (count * (4 * k + RadialRedSiteDartCount k)) :=
      finProdFinEquiv
    refine ⟨e (tile, radialTileRedEdgeLabelNumberEquiv k edge), ?_⟩
    simpa [e, radialRepeatedRedEdgeNumericSiteAt] using hedge

/-- Repeated tile placement commutes with the edge pairing. -/
theorem radialRepeatedDart_pairing
    (k : ℕ) (hk : 0 < k) (count : ℕ)
    (tile : Fin count) (dart : Fin (RadialTileDartCount k)) :
    (repeatedRadialTileMapCode k hk count).pairing
        (radialRepeatedDart k hk count tile dart) =
      radialRepeatedDart k hk count tile
        ((radialTileArithmeticMapCode k hk).pairing dart) := by
  induction count with
  | zero => exact Fin.elim0 tile
  | succ count ih =>
      by_cases hlt : tile.val < count
      · let oldTile : Fin count := ⟨tile.val, hlt⟩
        have hnumber (point : Fin (RadialTileDartCount k)) :
            radialRepeatedDart k hk (count + 1) tile point =
              finSumFinEquiv (Sum.inl
                (radialRepeatedDart k hk count oldTile point)) := by
          apply Fin.ext
          simp only [radialRepeatedDart_val,
            finSumFinEquiv_apply_left, Fin.val_castAdd]
          rfl
        change ((repeatedRadialTileMapCode k hk count).disjointSum
            (radialTileArithmeticMapCode k hk)).pairing
            (radialRepeatedDart k hk (count + 1) tile dart) =
          radialRepeatedDart k hk (count + 1) tile
            ((radialTileArithmeticMapCode k hk).pairing dart)
        rw [hnumber dart,
          hnumber ((radialTileArithmeticMapCode k hk).pairing dart),
          MapCode.disjointSum_pairing_left, ih oldTile]
      · have heq : tile.val = count := by omega
        have hnumber (point : Fin (RadialTileDartCount k)) :
            radialRepeatedDart k hk (count + 1) tile point =
              finSumFinEquiv (Sum.inr point) := by
          apply Fin.ext
          simp only [radialRepeatedDart_val,
            finSumFinEquiv_apply_right, Fin.val_natAdd,
            repeatedRadialTileMapCode_dartCount]
          simp [heq]
        change ((repeatedRadialTileMapCode k hk count).disjointSum
            (radialTileArithmeticMapCode k hk)).pairing
            (radialRepeatedDart k hk (count + 1) tile dart) =
          radialRepeatedDart k hk (count + 1) tile
            ((radialTileArithmeticMapCode k hk).pairing dart)
        rw [hnumber dart,
          hnumber ((radialTileArithmeticMapCode k hk).pairing dart)]
        exact MapCode.disjointSum_pairing_right
          (repeatedRadialTileMapCode k hk count)
          (radialTileArithmeticMapCode k hk) dart

/-- Explicit sites in distinct tiles or at distinct local red edges
cannot be opposite darts of the same repeated-map edge. -/
theorem radialRepeatedRedEdgeNumericSite_pairing_ne
    (k : ℕ) (hk : 0 < k) (count : ℕ)
    (firstTile secondTile : Fin count)
    (firstEdge secondEdge : RadialTileRedEdgeLabel k) :
    (repeatedRadialTileMapCode k hk count).pairing
        (radialRepeatedRedEdgeNumericSite
          k hk count firstTile firstEdge) ≠
      radialRepeatedRedEdgeNumericSite
        k hk count secondTile secondEdge := by
  intro heq
  change (repeatedRadialTileMapCode k hk count).pairing
      (radialRepeatedDart k hk count firstTile
        (radialTileRedEdgeNumericSite k firstEdge)) =
    radialRepeatedDart k hk count secondTile
      (radialTileRedEdgeNumericSite k secondEdge) at heq
  rw [radialRepeatedDart_pairing] at heq
  have hpair :
      (firstTile,
        (radialTileArithmeticMapCode k hk).pairing
          (radialTileRedEdgeNumericSite k firstEdge)) =
      (secondTile, radialTileRedEdgeNumericSite k secondEdge) :=
    radialRepeatedDart_injective k hk count heq
  exact radialTileRedEdgeNumericSite_pairing_ne
    k hk firstEdge secondEdge (congrArg Prod.snd hpair)

/-- Classify a dart in a numbered disjoint union of full radial tiles. -/
def radialRepeatedNumericDartIsRed (k : ℕ) (hk : 0 < k) :
    (count : ℕ) →
      Fin (repeatedRadialTileMapCode k hk count).dartCount → Bool
  | 0, dart => Fin.elim0 dart
  | count + 1, dart =>
      match finSumFinEquiv.symm dart with
      | .inl old => radialRepeatedNumericDartIsRed k hk count old
      | .inr new => radialTileNumericDartIsRed k new

@[simp] theorem radialRepeatedNumericDartIsRed_left
    (k : ℕ) (hk : 0 < k) (count : ℕ)
    (dart : Fin (repeatedRadialTileMapCode k hk count).dartCount) :
    radialRepeatedNumericDartIsRed k hk (count + 1)
        (finSumFinEquiv (Sum.inl dart)) =
      radialRepeatedNumericDartIsRed k hk count dart := by
  simp [radialRepeatedNumericDartIsRed]

@[simp] theorem radialRepeatedNumericDartIsRed_right
    (k : ℕ) (hk : 0 < k) (count : ℕ)
    (dart : Fin (RadialTileDartCount k)) :
    radialRepeatedNumericDartIsRed k hk (count + 1)
        (finSumFinEquiv (Sum.inr dart)) =
      radialTileNumericDartIsRed k dart := by
  simp [radialRepeatedNumericDartIsRed]

/-- Disjoint copies preserve the red/blue bit under edge pairing. -/
theorem radialRepeatedNumericDartIsRed_pairing
    (k : ℕ) (hk : 0 < k) (count : ℕ)
    (dart : Fin (repeatedRadialTileMapCode k hk count).dartCount) :
    radialRepeatedNumericDartIsRed k hk count
        ((repeatedRadialTileMapCode k hk count).pairing dart) =
      radialRepeatedNumericDartIsRed k hk count dart := by
  induction count with
  | zero => exact Fin.elim0 dart
  | succ count ih =>
      obtain ⟨point, rfl⟩ := finSumFinEquiv.surjective dart
      cases point with
      | inl old =>
          simp only [repeatedRadialTileMapCode,
            MapCode.disjointSum_pairing_left]
          simpa only [radialRepeatedNumericDartIsRed_left] using ih old
      | inr new =>
          simp only [repeatedRadialTileMapCode,
            MapCode.disjointSum_pairing_right]
          calc
            radialRepeatedNumericDartIsRed k hk (count + 1)
                (finSumFinEquiv
                  (Sum.inr ((radialTileArithmeticMapCode k hk).pairing new))) =
                radialTileNumericDartIsRed k
                  ((radialTileArithmeticMapCode k hk).pairing new) :=
              radialRepeatedNumericDartIsRed_right k hk count _
            _ = radialTileNumericDartIsRed k new :=
              radialTileNumericDartIsRed_pairing k hk new
            _ = radialRepeatedNumericDartIsRed k hk (count + 1)
                  (finSumFinEquiv (Sum.inr new)) :=
              (radialRepeatedNumericDartIsRed_right k hk count new).symm

/-- The recursive classifier reads the same local bit in every block. -/
theorem radialRepeatedNumericDartIsRed_repeatedDart
    (k : ℕ) (hk : 0 < k) (count : ℕ)
    (tile : Fin count) (dart : Fin (RadialTileDartCount k)) :
    radialRepeatedNumericDartIsRed k hk count
      (radialRepeatedDart k hk count tile dart) =
        radialTileNumericDartIsRed k dart := by
  induction count with
  | zero => exact Fin.elim0 tile
  | succ count ih =>
      by_cases hlt : tile.val < count
      · let oldTile : Fin count := ⟨tile.val, hlt⟩
        have hnumber :
            radialRepeatedDart k hk (count + 1) tile dart =
              finSumFinEquiv (Sum.inl
                (radialRepeatedDart k hk count oldTile dart)) := by
          apply Fin.ext
          simp only [radialRepeatedDart_val,
            finSumFinEquiv_apply_left, Fin.val_castAdd]
          rfl
        rw [hnumber, radialRepeatedNumericDartIsRed_left]
        exact ih oldTile
      · have heq : tile.val = count := by omega
        have hnumber :
            radialRepeatedDart k hk (count + 1) tile dart =
              finSumFinEquiv (Sum.inr dart) := by
          apply Fin.ext
          simp only [radialRepeatedDart_val,
            finSumFinEquiv_apply_right, Fin.val_natAdd,
            repeatedRadialTileMapCode_dartCount]
          simp [heq]
        rw [hnumber]
        exact radialRepeatedNumericDartIsRed_right k hk count dart

/-- Every explicit repeated-tile site is red. -/
theorem radialRepeatedRedEdgeNumericSite_red
    (k : ℕ) (hk : 0 < k) (count : ℕ)
    (tile : Fin count) (edge : RadialTileRedEdgeLabel k) :
    radialRepeatedNumericDartIsRed k hk count
      (radialRepeatedRedEdgeNumericSite k hk count tile edge) = true := by
  rw [radialRepeatedRedEdgeNumericSite,
    radialRepeatedNumericDartIsRed_repeatedDart]
  exact radialTileRedEdgeNumericSite_red k edge

/-- Every red dart of the repeated map is covered by one of the
explicit sites or its paired dart. -/
theorem radialRepeatedRedEdgeNumericSite_covers_red
    (k : ℕ) (hk : 0 < k) (count : ℕ)
    (dart : Fin (repeatedRadialTileMapCode k hk count).dartCount)
    (hred : radialRepeatedNumericDartIsRed k hk count dart = true) :
    ∃ tile : Fin count, ∃ edge : RadialTileRedEdgeLabel k,
      dart = radialRepeatedRedEdgeNumericSite
        k hk count tile edge ∨
      dart = (repeatedRadialTileMapCode k hk count).pairing
        (radialRepeatedRedEdgeNumericSite k hk count tile edge) := by
  obtain ⟨tile, point, rfl⟩ :=
    radialRepeatedDart_surjective k hk count dart
  rw [radialRepeatedNumericDartIsRed_repeatedDart] at hred
  obtain ⟨edge, hsite | hmate⟩ :=
    radialTileRedEdgeNumericSite_covers_red k hk point hred
  · exact ⟨tile, edge, Or.inl
      (congrArg (radialRepeatedDart k hk count tile) hsite)⟩
  · refine ⟨tile, edge, Or.inr ?_⟩
    rw [radialRepeatedRedEdgeNumericSite,
      radialRepeatedDart_pairing]
    exact congrArg (radialRepeatedDart k hk count tile) hmate

/-- The compact source join keeps the same red/blue edge classifier. -/
def radialSourceJoinedDartIsRed
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (dart : Fin (radialSourceJoinedMap code hwell k hk).dartCount) : Bool :=
  radialRepeatedNumericDartIsRed k hk code.edgeCount dart

/-- Gluing source leaves changes no edge colour. -/
theorem radialSourceJoinedDartIsRed_pairing
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (dart : Fin (radialSourceJoinedMap code hwell k hk).dartCount) :
    radialSourceJoinedDartIsRed code hwell k hk
        ((radialSourceJoinedMap code hwell k hk).pairing dart) =
      radialSourceJoinedDartIsRed code hwell k hk dart := by
  change radialRepeatedNumericDartIsRed k hk code.edgeCount
      ((radialSourceJoinedMap code hwell k hk).pairing dart) =
    radialRepeatedNumericDartIsRed k hk code.edgeCount dart
  rw [radialSourceJoinedMap_pairing code hwell k hk dart]
  exact radialRepeatedNumericDartIsRed_pairing
    k hk code.edgeCount dart

/-- Smaller numbered representatives of precisely the compact map's
red edge occurrences. -/
noncomputable def radialSourceJoinedRedEdgeSites
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k) :
    List (Fin (radialSourceJoinedMap code hwell k hk).dartCount) :=
  (Potts.edgeRepresentatives
    (radialSourceJoinedMap code hwell k hk)).filter
      (radialSourceJoinedDartIsRed code hwell k hk)

theorem radialSourceJoinedRedEdgeSites_mem_iff
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (dart : Fin (radialSourceJoinedMap code hwell k hk).dartCount) :
    dart ∈ radialSourceJoinedRedEdgeSites code hwell k hk ↔
      dart < (radialSourceJoinedMap code hwell k hk).pairing dart ∧
        radialSourceJoinedDartIsRed code hwell k hk dart = true := by
  constructor
  · intro hsite
    obtain ⟨hrep, hred⟩ := List.mem_filter.mp hsite
    exact ⟨(Potts.mem_edgeRepresentatives_iff _ _).mp hrep, hred⟩
  · rintro ⟨hrep, hred⟩
    exact List.mem_filter.mpr
      ⟨(Potts.mem_edgeRepresentatives_iff _ _).mpr hrep, hred⟩

theorem radialSourceJoinedRedEdgeSites_nodup
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k) :
    (radialSourceJoinedRedEdgeSites code hwell k hk).Nodup := by
  exact (Potts.edgeRepresentatives_nodup _).filter _

/-- Explicit one-dart-per-red-edge inventory in the compact source
join. It uses the numbered tile blocks, independently of the source
rotation's leaf matching. -/
noncomputable def radialSourceJoinedExplicitRedEdgeSites
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k) :
    List (Fin (radialSourceJoinedMap code hwell k hk).dartCount) :=
  radialRepeatedRedEdgeNumericSiteList k hk code.edgeCount

theorem radialSourceJoinedExplicitRedEdgeSites_length
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k) :
    (radialSourceJoinedExplicitRedEdgeSites code hwell k hk).length =
      code.edgeCount * (2 * k * (k + 1)) :=
  radialRepeatedRedEdgeNumericSiteList_length k hk code.edgeCount

theorem radialSourceJoinedExplicitRedEdgeSites_nodup
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k) :
    (radialSourceJoinedExplicitRedEdgeSites code hwell k hk).Nodup :=
  radialRepeatedRedEdgeNumericSiteList_nodup k hk code.edgeCount

theorem radialSourceJoinedExplicitRedEdgeSites_mem_red
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (dart : Fin (radialSourceJoinedMap code hwell k hk).dartCount)
    (hsite : dart ∈ radialSourceJoinedExplicitRedEdgeSites
      code hwell k hk) :
    radialSourceJoinedDartIsRed code hwell k hk dart = true := by
  obtain ⟨tile, edge, hnumber⟩ :=
    (radialRepeatedRedEdgeNumericSiteList_mem_iff
      k hk code.edgeCount dart).mp hsite
  rw [← hnumber]
  exact radialRepeatedRedEdgeNumericSite_red
    k hk code.edgeCount tile edge

/-- The joined map has at most one explicit site on each red edge. -/
theorem radialSourceJoinedExplicitRedEdgeSites_pairing_ne
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (first second :
      Fin (radialSourceJoinedMap code hwell k hk).dartCount)
    (hfirst : first ∈ radialSourceJoinedExplicitRedEdgeSites
      code hwell k hk)
    (hsecond : second ∈ radialSourceJoinedExplicitRedEdgeSites
      code hwell k hk) :
    (radialSourceJoinedMap code hwell k hk).pairing first ≠ second := by
  obtain ⟨firstTile, firstEdge, rfl⟩ :=
    (radialRepeatedRedEdgeNumericSiteList_mem_iff
      k hk code.edgeCount first).mp hfirst
  obtain ⟨secondTile, secondEdge, rfl⟩ :=
    (radialRepeatedRedEdgeNumericSiteList_mem_iff
      k hk code.edgeCount second).mp hsecond
  intro heq
  have hpair := radialSourceJoinedMap_pairing code hwell k hk
    (radialRepeatedRedEdgeNumericSite
      k hk code.edgeCount firstTile firstEdge)
  rw [hpair] at heq
  exact radialRepeatedRedEdgeNumericSite_pairing_ne
    k hk code.edgeCount firstTile secondTile firstEdge secondEdge heq

/-- Every joined-map red edge contains one of the explicit selected
sites. The selected site may be either dart of that edge. -/
theorem radialSourceJoinedExplicitRedEdgeSites_covers_red
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (dart : Fin (radialSourceJoinedMap code hwell k hk).dartCount)
    (hred : radialSourceJoinedDartIsRed code hwell k hk dart = true) :
    ∃ site ∈ radialSourceJoinedExplicitRedEdgeSites code hwell k hk,
      dart = site ∨
        dart = (radialSourceJoinedMap code hwell k hk).pairing site := by
  have hbase : radialRepeatedNumericDartIsRed
      k hk code.edgeCount dart = true := hred
  obtain ⟨tile, edge, hsite | hmate⟩ :=
    radialRepeatedRedEdgeNumericSite_covers_red
      k hk code.edgeCount dart hbase
  · refine ⟨radialRepeatedRedEdgeNumericSite
      k hk code.edgeCount tile edge, ?_, Or.inl hsite⟩
    exact (radialRepeatedRedEdgeNumericSiteList_mem_iff
      k hk code.edgeCount _).mpr ⟨tile, edge, rfl⟩
  · refine ⟨radialRepeatedRedEdgeNumericSite
      k hk code.edgeCount tile edge, ?_, Or.inr ?_⟩
    · exact (radialRepeatedRedEdgeNumericSiteList_mem_iff
        k hk code.edgeCount _).mpr ⟨tile, edge, rfl⟩
    · rw [radialSourceJoinedMap_pairing]
      exact hmate

/-- Append `extra` two-dart vertices along each original red edge.
Each source site remains an original numeric dart throughout the run. -/
noncomputable def radialSourceJoinedRedSubdivisionSites
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k) (extra : ℕ) :
    List (Fin (radialSourceJoinedMap code hwell k hk).dartCount) :=
  (radialSourceJoinedExplicitRedEdgeSites code hwell k hk).flatMap
    (List.replicate extra)

theorem radialSourceJoinedRedSubdivisionSites_length
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k) (extra : ℕ) :
    (radialSourceJoinedRedSubdivisionSites code hwell k hk extra).length =
      code.edgeCount * (2 * k * (k + 1)) * extra := by
  simp [radialSourceJoinedRedSubdivisionSites,
    radialSourceJoinedExplicitRedEdgeSites_length]

/-- Every scheduled original dart belongs to a red edge. -/
theorem radialSourceJoinedRedSubdivisionSites_mem_red
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k) (extra : ℕ)
    (dart : Fin (radialSourceJoinedMap code hwell k hk).dartCount)
    (hsite : dart ∈ radialSourceJoinedRedSubdivisionSites
      code hwell k hk extra) :
    radialSourceJoinedDartIsRed code hwell k hk dart = true := by
  simp only [radialSourceJoinedRedSubdivisionSites,
    List.mem_flatMap] at hsite
  obtain ⟨representative, hrep, hblock⟩ := hsite
  have hsame : dart = representative := List.eq_of_mem_replicate hblock
  subst dart
  exact radialSourceJoinedExplicitRedEdgeSites_mem_red
    code hwell k hk representative hrep

/-- A scheduled red subdivision touches neither dart of a blue edge. -/
theorem radialSourceJoinedRedSubdivisionSites_avoid_blue
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k) (extra : ℕ)
    (blue : Fin (radialSourceJoinedMap code hwell k hk).dartCount)
    (hblue : radialSourceJoinedDartIsRed code hwell k hk blue = false)
    (site : Fin (radialSourceJoinedMap code hwell k hk).dartCount)
    (hsite : site ∈ radialSourceJoinedRedSubdivisionSites
      code hwell k hk extra) :
    site ≠ blue ∧
      site ≠ (radialSourceJoinedMap code hwell k hk).pairing blue := by
  have hred := radialSourceJoinedRedSubdivisionSites_mem_red
    code hwell k hk extra site hsite
  constructor
  · intro heq
    subst site
    simp [hblue] at hred
  · intro heq
    rw [heq, radialSourceJoinedDartIsRed_pairing,
      hblue] at hred
    cases hred

/-- Selective series subdivision of the compact radial map, certified
plane whenever the compact source join is certified plane. -/
noncomputable def radialSourceJoinedRedSubdivisionState
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (hplane : (radialSourceJoinedMap code hwell k hk).IsPlane)
    (extra : ℕ) :
    OriginalSeriesState (radialSourceJoinedMap code hwell k hk).dartCount :=
  OriginalSeriesState.run
    (radialSourceJoinedRedSubdivisionSites code hwell k hk extra)
    (OriginalSeriesState.initial ⟨radialSourceJoinedMap code hwell k hk,
      hplane⟩)

noncomputable def radialSourceJoinedRedSubdivisionInput
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (hplane : (radialSourceJoinedMap code hwell k hk).IsPlane)
    (extra : ℕ) : PlanarPottsInput :=
  (radialSourceJoinedRedSubdivisionState code hwell k hk hplane extra).input

theorem radialSourceJoinedRedSubdivision_edgeCount
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (hplane : (radialSourceJoinedMap code hwell k hk).IsPlane)
    (extra : ℕ) :
    (radialSourceJoinedRedSubdivisionInput code hwell k hk hplane extra).val.edgeCount =
      (radialSourceJoinedMap code hwell k hk).edgeCount +
        code.edgeCount * (2 * k * (k + 1)) * extra := by
  unfold radialSourceJoinedRedSubdivisionInput
    radialSourceJoinedRedSubdivisionState
  rw [OriginalSeriesState.run_edgeCount,
    radialSourceJoinedRedSubdivisionSites_length]
  rfl

theorem radialSourceJoinedRedSubdivision_vertexCount
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (hplane : (radialSourceJoinedMap code hwell k hk).IsPlane)
    (extra : ℕ) :
    (radialSourceJoinedRedSubdivisionInput code hwell k hk hplane extra).val.vertexCount =
      (radialSourceJoinedMap code hwell k hk).vertexCount +
        code.edgeCount * (2 * k * (k + 1)) * extra := by
  unfold radialSourceJoinedRedSubdivisionInput
    radialSourceJoinedRedSubdivisionState
  rw [OriginalSeriesState.run_vertexCount,
    radialSourceJoinedRedSubdivisionSites_length]
  rfl

theorem radialSourceJoinedRedSubdivision_dartCount
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (hplane : (radialSourceJoinedMap code hwell k hk).IsPlane)
    (extra : ℕ) :
    (radialSourceJoinedRedSubdivisionInput code hwell k hk hplane extra).val.dartCount =
      (radialSourceJoinedMap code hwell k hk).dartCount +
        2 * (code.edgeCount * (2 * k * (k + 1))) * extra := by
  unfold radialSourceJoinedRedSubdivisionInput
    radialSourceJoinedRedSubdivisionState
  rw [OriginalSeriesState.run_dartCount,
    radialSourceJoinedRedSubdivisionSites_length]
  change (radialSourceJoinedMap code hwell k hk).dartCount +
      2 * ((code.edgeCount * (2 * k * (k + 1))) * extra) =
    (radialSourceJoinedMap code hwell k hk).dartCount +
      2 * (code.edgeCount * (2 * k * (k + 1))) * extra
  ring

end Undec.Core.Holant.Problem
