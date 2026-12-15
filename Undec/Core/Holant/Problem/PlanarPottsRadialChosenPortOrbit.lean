module

public import Undec.Core.Holant.Problem.PlanarPottsRadialChosenGlobalGluing
public import Undec.Core.Holant.Problem.PlanarPottsPartialBoundaryMatching

/-!
# Source-orbit interpretation of the selected radial port graph

An edge-tile phase is indexed by the canonical smaller dart of its
source edge. The vertical phase selects that edge in the partial
source pairing; the horizontal phase fixes both of its darts.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open Undec.Core.Holant.Source.Permutation
open scoped Classical

def radialChosenRepresentativeDarts
    (code : MapCode)
    (verticalTiles : Finset (RadialEdgeRepresentative code)) :
    Finset (Fin code.dartCount) :=
  verticalTiles.image Subtype.val

theorem radialChosenRepresentativeDarts_mem
    (code : MapCode)
    (verticalTiles : Finset (RadialEdgeRepresentative code))
    (representative : RadialEdgeRepresentative code) :
    representative.val ∈
      radialChosenRepresentativeDarts code verticalTiles ↔
    representative ∈ verticalTiles := by
  constructor
  · intro hmem
    obtain ⟨other, hother, heq⟩ := Finset.mem_image.mp hmem
    have hsame : other = representative := Subtype.ext heq
    exact hsame ▸ hother
  · intro hmem
    exact Finset.mem_image.mpr ⟨representative, hmem, rfl⟩

theorem radialChosenRepresentativeDarts_pair_image_disjoint
    (code : MapCode) (hwell : code.WellFormed)
    (verticalTiles : Finset (RadialEdgeRepresentative code))
    (representative : RadialEdgeRepresentative code) :
    representative.val ∉
      (radialChosenRepresentativeDarts code verticalTiles).image
        code.pairing := by
  intro hmem
  obtain ⟨other, hother, heq⟩ := Finset.mem_image.mp hmem
  obtain ⟨otherRep, _, hval⟩ := Finset.mem_image.mp hother
  rw [← hval] at heq
  have hback : code.pairing representative.val = otherRep.val := by
    rw [← heq, hwell.2.1]
  have hfirst : representative.val < otherRep.val := by
    simpa only [hback] using representative.property
  have hsecond : otherRep.val < representative.val := by
    simpa only [heq] using otherRep.property
  exact (lt_asymm hfirst hsecond)

theorem radialChosenSelectedDarts_representative_mem
    (code : MapCode) (hwell : code.WellFormed)
    (verticalTiles : Finset (RadialEdgeRepresentative code))
    (representative : RadialEdgeRepresentative code) :
    representative.val ∈ planarPottsSelectedDarts code
        (radialChosenRepresentativeDarts code verticalTiles) ↔
      representative ∈ verticalTiles := by
  simp only [planarPottsSelectedDarts, Finset.mem_union]
  rw [radialChosenRepresentativeDarts_mem]
  simp [radialChosenRepresentativeDarts_pair_image_disjoint
    code hwell verticalTiles representative]

theorem radialChosenSelectedDarts_paired_mem
    (code : MapCode) (hwell : code.WellFormed)
    (verticalTiles : Finset (RadialEdgeRepresentative code))
    (representative : RadialEdgeRepresentative code) :
    code.pairing representative.val ∈ planarPottsSelectedDarts code
        (radialChosenRepresentativeDarts code verticalTiles) ↔
      representative ∈ verticalTiles := by
  rw [planarPottsSelectedDarts_pair_stable code hwell]
  exact radialChosenSelectedDarts_representative_mem
    code hwell verticalTiles representative

theorem radialChosenPartialPairing_representative
    (code : MapCode) (hwell : code.WellFormed)
    (verticalTiles : Finset (RadialEdgeRepresentative code))
    (representative : RadialEdgeRepresentative code) :
    planarPottsPartialPairing code hwell
        (radialChosenRepresentativeDarts code verticalTiles)
        representative.val =
      if representative ∈ verticalTiles then
        code.pairing representative.val
      else representative.val := by
  change (if representative.val ∈ planarPottsSelectedDarts code
      (radialChosenRepresentativeDarts code verticalTiles) then
        code.pairing representative.val else representative.val) = _
  by_cases hselected : representative ∈ verticalTiles
  · have hmem := (radialChosenSelectedDarts_representative_mem
      code hwell verticalTiles representative).mpr hselected
    simp [hselected, hmem]
  · have hmem := (radialChosenSelectedDarts_representative_mem
      code hwell verticalTiles representative).not.mpr hselected
    simp [hselected, hmem]

theorem radialChosenPartialPairing_paired
    (code : MapCode) (hwell : code.WellFormed)
    (verticalTiles : Finset (RadialEdgeRepresentative code))
    (representative : RadialEdgeRepresentative code) :
    planarPottsPartialPairing code hwell
        (radialChosenRepresentativeDarts code verticalTiles)
        (code.pairing representative.val) =
      if representative ∈ verticalTiles then
        representative.val
      else code.pairing representative.val := by
  change (if code.pairing representative.val ∈
      planarPottsSelectedDarts code
        (radialChosenRepresentativeDarts code verticalTiles) then
        code.pairing (code.pairing representative.val)
      else code.pairing representative.val) = _
  by_cases hselected : representative ∈ verticalTiles
  · have hmem := (radialChosenSelectedDarts_paired_mem
      code hwell verticalTiles representative).mpr hselected
    simp [hselected, hmem]
    exact hwell.2.1 representative.val
  · have hmem := (radialChosenSelectedDarts_paired_mem
      code hwell verticalTiles representative).not.mpr hselected
    simp [hselected, hmem]

def radialIndexedPortSumEquiv (code : MapCode) (k : ℕ) :
    RadialIndexedPort code k ≃
      ((Fin code.dartCount × Fin k) ⊕
        (Fin code.dartCount × Fin k)) where
  toFun port := if port.2 then .inr port.1 else .inl port.1
  invFun point := match point with
    | .inl site => (site, false)
    | .inr site => (site, true)
  left_inv := by
    rintro ⟨site, side⟩
    cases side <;> rfl
  right_inv := by
    rintro (site | site) <;> rfl

noncomputable def radialChosenGlobalPortSumEquiv
    (code : MapCode) (hwell : code.WellFormed) (k : ℕ) :
    RadialChosenGlobalPort code k ≃
      ((Fin code.dartCount × Fin k) ⊕
        (Fin code.dartCount × Fin k)) :=
  (radialIndexedTilePortEquiv code hwell k).symm.trans
    (radialIndexedPortSumEquiv code k)

/-- Source-rotation joins become the red cross matching on the two
copies of source-dart/type ports. -/
theorem radialChosenGlobalPortSumEquiv_external
    (code : MapCode) (hwell : code.WellFormed) (k : ℕ)
    (port : RadialChosenGlobalPort code k) :
    radialChosenGlobalPortSumEquiv code hwell k
        (radialIndexedTilePortPairing code hwell k port) =
      (TwoCrossMatching.system
        (prodIdentity (β := Fin k)
          (code.rotationPermutation hwell))
        (1 : Equiv.Perm (Fin code.dartCount × Fin k))).right
          (radialChosenGlobalPortSumEquiv code hwell k port) := by
  obtain ⟨indexed, rfl⟩ :=
    (radialIndexedTilePortEquiv code hwell k).surjective port
  rcases indexed with ⟨⟨dart, index⟩, side⟩
  cases side
  · have hmate : radialIndexedPortPairing code hwell k
        ((dart, index), false) = ((code.rotation dart, index), true) := by
      change radialIndexedPortMate code hwell k
        ((dart, index), false) = _
      exact radialIndexedPortMate_left code hwell k dart index
    simpa [radialChosenGlobalPortSumEquiv,
      radialIndexedTilePortPairing, radialIndexedPortSumEquiv,
      TwoCrossMatching.system, prodIdentity] using
      congrArg (radialIndexedPortSumEquiv code k) hmate
  · have hmate : radialIndexedPortPairing code hwell k
        ((dart, index), true) =
          (((code.rotationPermutation hwell).symm dart, index), false) := by
      change radialIndexedPortMate code hwell k
        ((dart, index), true) = _
      rfl
    have hidx : ((1 : Equiv.Perm (Fin k)).symm index) = index := rfl
    simpa [radialChosenGlobalPortSumEquiv,
      radialIndexedTilePortPairing, radialIndexedPortSumEquiv,
      TwoCrossMatching.system, prodIdentity, hidx] using
      congrArg (radialIndexedPortSumEquiv code k) hmate

@[simp] theorem radialChosenGlobalPortSumEquiv_tl
    (code : MapCode) (hwell : code.WellFormed) (k : ℕ)
    (representative : RadialEdgeRepresentative code) (index : Fin k) :
    radialChosenGlobalPortSumEquiv code hwell k
        (representative, ((2 : Fin 4), index)) =
      .inl (representative.val, index) := by
  have hback : (radialIndexedTilePortEquiv code hwell k).symm
      (representative, ((2 : Fin 4), index)) =
        ((representative.val, index), false) := by
    calc
      _ = (radialIndexedTilePortEquiv code hwell k).symm
          (radialIndexedTilePortEquiv code hwell k
            ((representative.val, index), false)) :=
        congrArg _
          (radialIndexedTilePortEquiv_tl
            code hwell k representative index).symm
      _ = _ := (radialIndexedTilePortEquiv code hwell k).symm_apply_apply _
  simp [radialChosenGlobalPortSumEquiv, radialIndexedPortSumEquiv, hback]

@[simp] theorem radialChosenGlobalPortSumEquiv_rt
    (code : MapCode) (hwell : code.WellFormed) (k : ℕ)
    (representative : RadialEdgeRepresentative code) (index : Fin k) :
    radialChosenGlobalPortSumEquiv code hwell k
        (representative, ((1 : Fin 4), index)) =
      .inr (representative.val, index) := by
  have hback : (radialIndexedTilePortEquiv code hwell k).symm
      (representative, ((1 : Fin 4), index)) =
        ((representative.val, index), true) := by
    calc
      _ = (radialIndexedTilePortEquiv code hwell k).symm
          (radialIndexedTilePortEquiv code hwell k
            ((representative.val, index), true)) :=
        congrArg _
          (radialIndexedTilePortEquiv_rt
            code hwell k representative index).symm
      _ = _ := (radialIndexedTilePortEquiv code hwell k).symm_apply_apply _
  simp [radialChosenGlobalPortSumEquiv, radialIndexedPortSumEquiv, hback]

@[simp] theorem radialChosenGlobalPortSumEquiv_hr
    (code : MapCode) (hwell : code.WellFormed) (k : ℕ)
    (representative : RadialEdgeRepresentative code) (index : Fin k) :
    radialChosenGlobalPortSumEquiv code hwell k
        (representative, ((0 : Fin 4), index)) =
      .inl (code.pairing representative.val, index) := by
  have hback : (radialIndexedTilePortEquiv code hwell k).symm
      (representative, ((0 : Fin 4), index)) =
        ((code.pairing representative.val, index), false) := by
    calc
      _ = (radialIndexedTilePortEquiv code hwell k).symm
          (radialIndexedTilePortEquiv code hwell k
            ((code.pairing representative.val, index), false)) :=
        congrArg _
          (radialIndexedTilePortEquiv_hr
            code hwell k representative index).symm
      _ = _ := (radialIndexedTilePortEquiv code hwell k).symm_apply_apply _
  simp [radialChosenGlobalPortSumEquiv, radialIndexedPortSumEquiv, hback]

@[simp] theorem radialChosenGlobalPortSumEquiv_lh
    (code : MapCode) (hwell : code.WellFormed) (k : ℕ)
    (representative : RadialEdgeRepresentative code) (index : Fin k) :
    radialChosenGlobalPortSumEquiv code hwell k
        (representative, ((3 : Fin 4), index)) =
      .inr (code.pairing representative.val, index) := by
  have hback : (radialIndexedTilePortEquiv code hwell k).symm
      (representative, ((3 : Fin 4), index)) =
        ((code.pairing representative.val, index), true) := by
    calc
      _ = (radialIndexedTilePortEquiv code hwell k).symm
          (radialIndexedTilePortEquiv code hwell k
            ((code.pairing representative.val, index), true)) :=
        congrArg _
          (radialIndexedTilePortEquiv_lh
            code hwell k representative index).symm
      _ = _ := (radialIndexedTilePortEquiv code hwell k).symm_apply_apply _
  simp [radialChosenGlobalPortSumEquiv, radialIndexedPortSumEquiv, hback]

private theorem radialChosenPartialPairing_symm_apply
    (code : MapCode) (hwell : code.WellFormed)
    (selected : Finset (Fin code.dartCount))
    (dart : Fin code.dartCount) :
    (planarPottsPartialPairing code hwell selected).symm dart =
      planarPottsPartialPairing code hwell selected dart := by
  rfl

/-- The tile's vertical/horizontal boundary pairing is the cross
matching of the source partial edge involution. -/
theorem radialChosenGlobalPortSumEquiv_local
    (code : MapCode) (hwell : code.WellFormed) (k : ℕ)
    (verticalTiles : Finset (RadialEdgeRepresentative code))
    (port : RadialChosenGlobalPort code k) :
    radialChosenGlobalPortSumEquiv code hwell k
        (radialChosenGlobalLocalMate code k
          (fun tile => decide (tile ∈ verticalTiles)) port) =
      (TwoCrossMatching.system
        (1 : Equiv.Perm (Fin code.dartCount × Fin k))
        (prodIdentity (β := Fin k)
          (planarPottsPartialPairing code hwell
            (radialChosenRepresentativeDarts code verticalTiles)))).left
          (radialChosenGlobalPortSumEquiv code hwell k port) := by
  rcases port with ⟨representative, ⟨side, index⟩⟩
  by_cases hselected : representative ∈ verticalTiles
  · fin_cases side <;>
      simp [radialChosenGlobalLocalMate, hselected,
        radialK1PortSideMate, Equiv.Perm.mul_apply,
        Equiv.swap_apply_def, TwoCrossMatching.system,
        prodIdentity, radialChosenPartialPairing_symm_apply,
        radialChosenPartialPairing_representative,
        radialChosenPartialPairing_paired] <;> rfl
  · fin_cases side <;>
      simp [radialChosenGlobalLocalMate, hselected,
        radialK1PortSideMate, Equiv.Perm.mul_apply,
        Equiv.swap_apply_def, TwoCrossMatching.system,
        prodIdentity, radialChosenPartialPairing_symm_apply,
        radialChosenPartialPairing_representative,
        radialChosenPartialPairing_paired] <;> rfl

theorem radialChosenGlobalPortStep_equiv
    (code : MapCode) (hwell : code.WellFormed) (k : ℕ)
    (verticalTiles : Finset (RadialEdgeRepresentative code))
    (first second : RadialChosenGlobalPort code k) :
    radialChosenGlobalPortStep code hwell k
        (fun tile => decide (tile ∈ verticalTiles)) first second ↔
      (TwoCrossMatching.system
        (prodIdentity (β := Fin k)
          (code.rotationPermutation hwell))
        (prodIdentity (β := Fin k)
          (planarPottsPartialPairing code hwell
            (radialChosenRepresentativeDarts code verticalTiles)))).Step
          (radialChosenGlobalPortSumEquiv code hwell k first)
          (radialChosenGlobalPortSumEquiv code hwell k second) := by
  let equiv := radialChosenGlobalPortSumEquiv code hwell k
  let system := TwoCrossMatching.system
    (prodIdentity (β := Fin k) (code.rotationPermutation hwell))
    (prodIdentity (β := Fin k)
      (planarPottsPartialPairing code hwell
        (radialChosenRepresentativeDarts code verticalTiles)))
  have hlocal (port : RadialChosenGlobalPort code k) :
      equiv (radialChosenGlobalLocalMate code k
        (fun tile => decide (tile ∈ verticalTiles)) port) =
      system.left (equiv port) := by
    exact radialChosenGlobalPortSumEquiv_local
      code hwell k verticalTiles port
  have hexternal (port : RadialChosenGlobalPort code k) :
      equiv (radialIndexedTilePortPairing code hwell k port) =
      system.right (equiv port) := by
    exact radialChosenGlobalPortSumEquiv_external
      code hwell k port
  constructor
  · rintro (hstep | hstep)
    · left
      change system.left (equiv first) = equiv second
      rw [← hlocal, hstep]
    · right
      change system.right (equiv first) = equiv second
      rw [← hexternal, hstep]
  · rintro (hstep | hstep)
    · left
      apply equiv.injective
      rw [hlocal]
      exact hstep.symm
    · right
      apply equiv.injective
      rw [hexternal]
      exact hstep.symm

noncomputable def radialChosenGlobalPortComponentEquiv
    (code : MapCode) (hwell : code.WellFormed) (k : ℕ)
    (verticalTiles : Finset (RadialEdgeRepresentative code)) :
    FiniteRelation.ClosureQuotient
      (radialChosenGlobalPortStep code hwell k
        (fun tile => decide (tile ∈ verticalTiles))) ≃
    (TwoCrossMatching.system
      (prodIdentity (β := Fin k)
        (code.rotationPermutation hwell))
      (prodIdentity (β := Fin k)
        (planarPottsPartialPairing code hwell
          (radialChosenRepresentativeDarts code verticalTiles)))).ComponentQuotient :=
  FiniteRelation.closureQuotientEquivOfEquiv
    (radialChosenGlobalPortStep code hwell k
      (fun tile => decide (tile ∈ verticalTiles)))
    (TwoCrossMatching.system
      (prodIdentity (β := Fin k)
        (code.rotationPermutation hwell))
      (prodIdentity (β := Fin k)
        (planarPottsPartialPairing code hwell
          (radialChosenRepresentativeDarts code verticalTiles)))).Step
    (radialChosenGlobalPortSumEquiv code hwell k)
    (radialChosenGlobalPortStep_equiv code hwell k verticalTiles)

theorem radialChosenGlobalPortComponentCount
    (input : PlanarPottsInput) (k : ℕ)
    (verticalTiles : Finset (RadialEdgeRepresentative input.val)) :
    Nat.card (FiniteRelation.ClosureQuotient
      (radialChosenGlobalPortStep input.val input.property.1 k
        (fun tile => decide (tile ∈ verticalTiles)))) =
      k * orbitCount
        (input.val.rotationPermutation input.property.1 *
          planarPottsPartialPairing input.val input.property.1
            (radialChosenRepresentativeDarts input.val verticalTiles)) := by
  let selected := radialChosenRepresentativeDarts input.val verticalTiles
  have hquot := Nat.card_congr
    (radialChosenGlobalPortComponentEquiv
      input.val input.property.1 k verticalTiles)
  have hcount := planarPottsSelectedPortSystem_componentCount
    input selected k
  exact hquot.trans hcount

theorem radialChosenGlobalSlotComponentCount
    (input : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (verticalTiles : Finset (RadialEdgeRepresentative input.val)) :
    Nat.card (FiniteRelation.ClosureQuotient
      (radialChosenGlobalSlotStep input.val input.property.1 k hk
        (fun tile => decide (tile ∈ verticalTiles)))) =
      k * orbitCount
        (input.val.rotationPermutation input.property.1 *
          planarPottsPartialPairing input.val input.property.1
            (radialChosenRepresentativeDarts input.val verticalTiles)) := by
  rw [radialChosenGlobalComponentCount_eq_port]
  exact radialChosenGlobalPortComponentCount input k verticalTiles

/-- Exact Euler/rank count for the abstract physical selected-slot
graph, with no simplicity, loop, or bridge restriction. -/
theorem radialChosenGlobalSlotComponentCount_rank
    (input : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (verticalTiles : Finset (RadialEdgeRepresentative input.val)) :
    (Nat.card (FiniteRelation.ClosureQuotient
      (radialChosenGlobalSlotStep input.val input.property.1 k hk
        (fun tile => decide (tile ∈ verticalTiles)))) : ℤ) =
      (k : ℤ) *
        ((input.val.vertexCount : ℤ) -
          2 * (planarPottsSubsetGraphicRank input
            (radialChosenRepresentativeDarts input.val verticalTiles) : ℤ) +
          ((radialChosenRepresentativeDarts input.val verticalTiles).card : ℤ)) := by
  let selected := radialChosenRepresentativeDarts input.val verticalTiles
  have hselected : selected ⊆
      planarPottsEdgeRepresentatives input.val := by
    intro dart hmem
    obtain ⟨representative, _, rfl⟩ := Finset.mem_image.mp hmem
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, representative.property⟩
  have hcount := radialChosenGlobalSlotComponentCount
    input k hk verticalTiles
  have hrank := planarPottsPartialBoundaryOrbitCount_rank
    input selected hselected
  have hcountInt :
      (Nat.card (FiniteRelation.ClosureQuotient
        (radialChosenGlobalSlotStep input.val input.property.1 k hk
          (fun tile => decide (tile ∈ verticalTiles)))) : ℤ) =
        (k : ℤ) *
          (orbitCount
            (input.val.rotationPermutation input.property.1 *
              planarPottsPartialPairing input.val input.property.1 selected) : ℤ) := by
    exact_mod_cast hcount
  rw [hcountInt, hrank]

end Undec.Core.Holant.Problem
