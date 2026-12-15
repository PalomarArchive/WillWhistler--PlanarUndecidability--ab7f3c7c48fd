module

public import Undec.Core.Holant.Problem.PlanarPottsRadialChosenLeafSubdivision
public import Undec.Core.Holant.Problem.PlanarPottsRadialChosenRedPhysicalEdge
public import Undec.Core.Holant.Problem.PlanarPottsRadialE5RedPathBlocks

/-!
# Classifying compact radial darts by selected-graph vertices

The compact joined map has two types of vertices: trivalent tile
slots and two-valent source-rotation leaf joins.  We first decode the
numeric dart as a numbered tile and a typed local dart, then assign
the appropriate vertex.  The classifier is independent of which blue
phase is selected.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open scoped Classical

noncomputable def radialJoinedTypedDartEquiv
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k) :
    (Fin code.edgeCount × RadialTileDart k) ≃
      Fin (radialSourceJoinedMap code hwell k hk).dartCount := by
  apply Equiv.ofBijective
    (fun pair => radialRepeatedDart k hk code.edgeCount pair.1
      (radialTileDartNumberEquiv k pair.2))
  constructor
  · intro first second heq
    have hp : (first.1, radialTileDartNumberEquiv k first.2) =
        (second.1, radialTileDartNumberEquiv k second.2) := by
      apply radialRepeatedDart_injective k hk code.edgeCount
      exact heq
    apply Prod.ext
    · exact congrArg (fun pair : Fin code.edgeCount ×
        Fin (RadialTileDartCount k) => pair.1) hp
    · apply (radialTileDartNumberEquiv k).injective
      exact congrArg (fun pair : Fin code.edgeCount ×
        Fin (RadialTileDartCount k) => pair.2) hp
  · intro dart
    obtain ⟨tile, point, hlocal⟩ :=
      radialRepeatedDart_surjective k hk code.edgeCount dart
    refine ⟨(tile, (radialTileDartNumberEquiv k).symm point), ?_⟩
    simpa using hlocal

@[simp] theorem radialJoinedTypedDartEquiv_apply
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (tile : Fin code.edgeCount) (dart : RadialTileDart k) :
    radialJoinedTypedDartEquiv code hwell k hk (tile, dart) =
      radialRepeatedDart k hk code.edgeCount tile
        (radialTileDartNumberEquiv k dart) := rfl

/-- The source-rotation join containing a physical boundary port.
Left ports are indexed by their own source dart; right ports are
indexed by the predecessor source dart. -/
noncomputable def radialChosenLeafSiteOfPort
    (code : MapCode) (hwell : code.WellFormed) (k : ℕ)
    (port : RadialChosenGlobalPort code k) :
    RadialChosenLeafSite code k :=
  let indexed := (radialIndexedTilePortEquiv code hwell k).symm port
  if indexed.2 then
    ((code.rotationPermutation hwell).symm indexed.1.1, indexed.1.2)
  else indexed.1

theorem radialChosenLeafSiteOfPort_left
    (code : MapCode) (hwell : code.WellFormed) (k : ℕ)
    (site : RadialChosenLeafSite code k) :
    radialChosenLeafSiteOfPort code hwell k
      (radialChosenLeafLeftPort code hwell k site) = site := by
  simp [radialChosenLeafSiteOfPort, radialChosenLeafLeftPort]

theorem radialChosenLeafSiteOfPort_right
    (code : MapCode) (hwell : code.WellFormed) (k : ℕ)
    (site : RadialChosenLeafSite code k) :
    radialChosenLeafSiteOfPort code hwell k
      (radialChosenLeafRightPort code hwell k site) = site := by
  simp only [radialChosenLeafSiteOfPort, radialChosenLeafRightPort,
    Equiv.symm_apply_apply]
  change (((code.rotationPermutation hwell).symm
    (code.rotationPermutation hwell site.1), site.2)) = site
  rw [(code.rotationPermutation hwell).symm_apply_apply]

noncomputable def radialChosenCompactDartClass
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (dart : Fin (radialSourceJoinedMap code hwell k hk).dartCount) :
    RadialChosenLeafVertex code k :=
  let decoded := (radialJoinedTypedDartEquiv code hwell k hk).symm dart
  let tile := (radialRepresentativeNumbering code hwell).symm decoded.1
  match decoded.2 with
  | .inl (label, _) => .inl (tile, radialTileVertexLabelSlot hk label)
  | .inr port =>
      .inr (radialChosenLeafSiteOfPort code hwell k (tile, port))

theorem radialChosenCompactDartClass_main
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (tile : Fin code.edgeCount)
    (label : RadialTileVertexLabel k) (mode : Fin 3) :
    radialChosenCompactDartClass code hwell k hk
      (radialJoinedMainDart code hwell k hk tile label mode) =
        .inl ((radialRepresentativeNumbering code hwell).symm tile,
          radialTileVertexLabelSlot hk label) := by
  unfold radialChosenCompactDartClass radialJoinedMainDart
  rw [← radialJoinedTypedDartEquiv_apply,
    Equiv.symm_apply_apply]

theorem radialChosenCompactDartClass_blueSlot
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (tile : Fin code.edgeCount)
    (slot : RadialTileSlot k) (mode : Fin 3) :
    radialChosenCompactDartClass code hwell k hk
      (radialJoinedBlueSlotDart code hwell k hk tile slot mode) =
        .inl ((radialRepresentativeNumbering code hwell).symm tile,
          slot) := by
  rw [radialJoinedBlueSlotDart,
    radialChosenCompactDartClass_main]
  apply congrArg Sum.inl
  apply Prod.ext
  · rfl
  · exact (radialTileVertexLabelEquiv k hk).apply_symm_apply slot

theorem radialChosenCompactDartClass_leaf
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (port : RadialChosenGlobalPort code k) :
    radialChosenCompactDartClass code hwell k hk
      (radialIndexedTilePortLeaf code hwell k hk port) =
        .inr (radialChosenLeafSiteOfPort code hwell k port) := by
  unfold radialChosenCompactDartClass
    radialIndexedTilePortLeaf radialLocalLeafDart
  rw [← radialJoinedTypedDartEquiv_apply,
    Equiv.symm_apply_apply]
  simp

theorem radialChosenCompactDartClass_surjective
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k) :
    Function.Surjective
      (radialChosenCompactDartClass code hwell k hk) := by
  intro vertex
  cases vertex with
  | inl point =>
      let tile := radialRepresentativeNumbering code hwell point.1
      let label := (radialTileVertexLabelEquiv k hk).symm point.2
      refine ⟨radialJoinedMainDart code hwell k hk tile label 0, ?_⟩
      rw [radialChosenCompactDartClass_main]
      apply congrArg Sum.inl
      apply Prod.ext
      · exact (radialRepresentativeNumbering code hwell).symm_apply_apply point.1
      · exact (radialTileVertexLabelEquiv k hk).apply_symm_apply point.2
  | inr site =>
      refine ⟨radialIndexedTilePortLeaf code hwell k hk
        (radialChosenLeafLeftPort code hwell k site), ?_⟩
      rw [radialChosenCompactDartClass_leaf,
        radialChosenLeafSiteOfPort_left]

theorem radialChosenLeafSiteOfPort_pairing
    (code : MapCode) (hwell : code.WellFormed) (k : ℕ)
    (port : RadialChosenGlobalPort code k) :
    radialChosenLeafSiteOfPort code hwell k
      (radialIndexedTilePortPairing code hwell k port) =
        radialChosenLeafSiteOfPort code hwell k port := by
  obtain ⟨site, hleft | hright⟩ :=
    radialChosenLeafPort_cases code hwell k port
  · rw [hleft, radialChosenLeafPortPairing_left,
      radialChosenLeafSiteOfPort_right,
      radialChosenLeafSiteOfPort_left]
  · rw [hright, radialChosenLeafPortPairing_right,
      radialChosenLeafSiteOfPort_left,
      radialChosenLeafSiteOfPort_right]

theorem radialSourceJoinedMap_rotation_leafPort
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (port : RadialChosenGlobalPort code k) :
    (radialSourceJoinedMap code hwell k hk).rotation
      (radialIndexedTilePortLeaf code hwell k hk port) =
        radialIndexedTilePortLeaf code hwell k hk
          (radialIndexedTilePortPairing code hwell k port) := by
  obtain ⟨site, hleft | hright⟩ :=
    radialChosenLeafPort_cases code hwell k port
  · rw [hleft, radialChosenLeafPortPairing_left]
    exact (radialSourceJoinedMap_rotation_pair code hwell k hk site).1
  · rw [hright, radialChosenLeafPortPairing_right]
    exact (radialSourceJoinedMap_rotation_pair code hwell k hk site).2

/-- The numeric joined-map rotation preserves the typed selected
vertex classifier. Main-vertex three-cycles stay at one slot, while
the two joined boundary leaves stay at one leaf-site vertex. -/
theorem radialChosenCompactDartClass_rotation
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (dart : Fin (radialSourceJoinedMap code hwell k hk).dartCount) :
    radialChosenCompactDartClass code hwell k hk
      ((radialSourceJoinedMap code hwell k hk).rotation dart) =
        radialChosenCompactDartClass code hwell k hk dart := by
  let decode := radialJoinedTypedDartEquiv code hwell k hk
  let typed := decode.symm dart
  have hencode : decode typed = dart := decode.apply_symm_apply dart
  rcases typed with ⟨tile, typedDart⟩
  cases typedDart with
  | inl pair =>
      rcases pair with ⟨label, mode⟩
      have hdart : dart = radialJoinedMainDart code hwell k hk
          tile label mode := by
        exact hencode.symm
      rw [hdart]
      rw [radialSourceJoinedMap_rotation_main,
        radialChosenCompactDartClass_main,
        radialChosenCompactDartClass_main]
  | inr localPort =>
      let port : RadialChosenGlobalPort code k :=
        ((radialRepresentativeNumbering code hwell).symm tile,
          localPort)
      have hdart : dart =
          radialIndexedTilePortLeaf code hwell k hk port := by
        simpa [decode, port, radialIndexedTilePortLeaf,
          radialLocalLeafDart] using hencode.symm
      rw [hdart]
      rw [radialSourceJoinedMap_rotation_leafPort,
        radialChosenCompactDartClass_leaf,
        radialChosenCompactDartClass_leaf,
        radialChosenLeafSiteOfPort_pairing]

theorem radialChosenLeafVertex_card
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k) :
    Nat.card (RadialChosenLeafVertex code k) =
      (radialSourceJoinedMap code hwell k hk).vertexCount := by
  classical
  letI : Fintype (RadialEdgeRepresentative code) :=
    Fintype.ofEquiv (Fin code.edgeCount)
      (radialRepresentativeNumbering code hwell).symm
  have htile : Fintype.card (RadialEdgeRepresentative code) =
      code.edgeCount := by
    simpa using Fintype.card_congr
      (radialRepresentativeNumbering code hwell)
  have hslot : Fintype.card (RadialTileSlot k) = 4 * k * k := by
    simp [RadialTileSlot, RadialBandSlot, Fintype.card_prod]
    ring
  have hdart := MapCode.dartCount_eq_two_mul_edgeCount code hwell
  have hvertex := radialSourceJoinedMap_vertexCount_exact
    code hwell k hk
  rw [Nat.card_eq_fintype_card]
  simp only [RadialChosenLeafVertex, RadialChosenGlobalSlot,
    RadialChosenLeafSite, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, htile, hslot]
  rw [hvertex, hdart]
  ring

theorem radialChosenCompactDartClass_sameCycle
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (first second : Fin (radialSourceJoinedMap code hwell k hk).dartCount)
    (hsame : ((radialSourceJoinedMap code hwell k hk).rotationPermutation
      (radialSourceJoinedMap_wellFormed code hwell k hk)).SameCycle
        first second) :
    radialChosenCompactDartClass code hwell k hk first =
      radialChosenCompactDartClass code hwell k hk second := by
  let rotation := (radialSourceJoinedMap code hwell k hk).rotationPermutation
    (radialSourceJoinedMap_wellFormed code hwell k hk)
  have hcongr : ∀ a b,
      Relation.EqvGen (Permutation.OrbitStep rotation) a b →
      radialChosenCompactDartClass code hwell k hk a =
        radialChosenCompactDartClass code hwell k hk b := by
    intro a b hwalk
    induction hwalk with
    | rel a b hstep =>
        have hrotation :
            (radialSourceJoinedMap code hwell k hk).rotation a = b :=
          hstep
        exact (hrotation ▸ radialChosenCompactDartClass_rotation
          code hwell k hk a).symm
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact hcongr first second
    ((Permutation.eqvGen_orbitStep_iff_sameCycle
      rotation first second).mpr hsame)

noncomputable def radialChosenCompactOrbitClass
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k) :
    Permutation.OrbitQuotient
      ((radialSourceJoinedMap code hwell k hk).rotationPermutation
        (radialSourceJoinedMap_wellFormed code hwell k hk)) →
      RadialChosenLeafVertex code k :=
  Quotient.lift (radialChosenCompactDartClass code hwell k hk)
    (by
      intro first second hsame
      exact radialChosenCompactDartClass_sameCycle
        code hwell k hk first second hsame)

theorem radialChosenCompactOrbitClass_surjective
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k) :
    Function.Surjective (radialChosenCompactOrbitClass code hwell k hk) := by
  intro vertex
  obtain ⟨dart, hclass⟩ :=
    radialChosenCompactDartClass_surjective code hwell k hk vertex
  exact ⟨⟦dart⟧, hclass⟩

/-- The explicit classifier realizes all rotation orbits exactly.
Surjectivity and the compact map's vertex count rule out any hidden
duplicate orbit inside a typed slot or a joined leaf site. -/
noncomputable def radialChosenCompactOrbitEquiv
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k) :
    Permutation.OrbitQuotient
      ((radialSourceJoinedMap code hwell k hk).rotationPermutation
        (radialSourceJoinedMap_wellFormed code hwell k hk)) ≃
      RadialChosenLeafVertex code k := by
  classical
  let rotation := (radialSourceJoinedMap code hwell k hk).rotationPermutation
    (radialSourceJoinedMap_wellFormed code hwell k hk)
  letI : Fintype (Permutation.OrbitQuotient rotation) := Fintype.ofFinite _
  letI : Fintype (RadialEdgeRepresentative code) :=
    Fintype.ofEquiv (Fin code.edgeCount)
      (radialRepresentativeNumbering code hwell).symm
  letI : Fintype (RadialChosenLeafVertex code k) := inferInstance
  have hcard : Fintype.card (Permutation.OrbitQuotient rotation) =
      Fintype.card (RadialChosenLeafVertex code k) := by
    rw [← Nat.card_eq_fintype_card,
      Permutation.card_orbitQuotient,
      ← (radialSourceJoinedMap code hwell k hk).vertexCount_eq_orbitCount
        (radialSourceJoinedMap_wellFormed code hwell k hk),
      ← radialChosenLeafVertex_card code hwell k hk]
    exact Nat.card_eq_fintype_card
  apply Equiv.ofBijective (radialChosenCompactOrbitClass code hwell k hk)
  exact (Fintype.bijective_iff_surjective_and_card _).2
    ⟨radialChosenCompactOrbitClass_surjective code hwell k hk, hcard⟩

theorem radialChosenCompactDartClass_fibre_sameCycle
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (first second : Fin (radialSourceJoinedMap code hwell k hk).dartCount)
    (heq : radialChosenCompactDartClass code hwell k hk first =
      radialChosenCompactDartClass code hwell k hk second) :
    ((radialSourceJoinedMap code hwell k hk).rotationPermutation
      (radialSourceJoinedMap_wellFormed code hwell k hk)).SameCycle
        first second := by
  have hquot :
      (⟦first⟧ : Permutation.OrbitQuotient
        ((radialSourceJoinedMap code hwell k hk).rotationPermutation
          (radialSourceJoinedMap_wellFormed code hwell k hk))) = ⟦second⟧ := by
    apply (radialChosenCompactOrbitEquiv code hwell k hk).injective
    exact heq
  exact Quotient.exact hquot

end Undec.Core.Holant.Problem
