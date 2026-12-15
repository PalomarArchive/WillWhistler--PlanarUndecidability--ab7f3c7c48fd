module

public import Undec.Core.Holant.Source.MapEulerSurgery
public import Undec.Core.Holant.Source.MapEulerBound
public import Undec.Core.Holant.Source.PermutationIndexedContractionProtectedRotation

/-!
# Number a finite planar contraction as a MapCode

The vertex and edge permutations are transported through a common dart
numbering. The edge-count identity turns zero Euler measure of the
permutation system into planarity of that map.
-/

@[expose] public section

noncomputable section
namespace Undec.Core.Holant.Source.FiniteContractionState

open Undec.Core.Holant.Source.Permutation

variable (state : FiniteContractionState)

def numbering : state.carrier ≃ Fin (@Fintype.card state.carrier state.finite) :=
  @Fintype.equivFin state.carrier state.finite

def numberedMap : MapCode where
  dartCount := @Fintype.card state.carrier state.finite
  rotation := state.numbering.permCongr state.system.left
  pairing := state.numbering.permCongr state.system.right

theorem numberedMap_rotation (d : state.carrier) :
    state.numberedMap.rotation (state.numbering d) = state.numbering (state.system.left d) := by
  change state.numbering (state.system.left (state.numbering.symm (state.numbering d))) = _
  rw [Equiv.symm_apply_apply]

theorem numberedMap_pairing (d : state.carrier) :
    state.numberedMap.pairing (state.numbering d) = state.numbering (state.system.right d) := by
  change state.numbering (state.system.right (state.numbering.symm (state.numbering d))) = _
  rw [Equiv.symm_apply_apply]

theorem numberedMap_wellFormed (involutive : Function.Involutive state.system.right)
    (free : ∀ d, state.system.right d ≠ d) : state.numberedMap.WellFormed := by
  refine ⟨(state.numbering.permCongr state.system.left).bijective,?_,?_⟩
  · intro d
    obtain ⟨old,rfl⟩ := state.numbering.surjective d
    rw [state.numberedMap_pairing,state.numberedMap_pairing,involutive]
  · intro d fixed
    obtain ⟨old,rfl⟩ := state.numbering.surjective d
    rw [state.numberedMap_pairing] at fixed
    exact free old (state.numbering.injective fixed)

theorem numberedMap_edgeCount
    (twice : @Fintype.card state.carrier state.finite = 2 * state.edgeCount) :
    state.numberedMap.edgeCount = state.edgeCount := by
  change @Fintype.card state.carrier state.finite / 2 = _
  rw [twice,Nat.mul_comm 2,Nat.mul_div_cancel _ (by decide : 0 < 2)]

theorem numberedMap_isPlanar (involutive : Function.Involutive state.system.right)
    (free : ∀ d, state.system.right d ≠ d)
    (twice : @Fintype.card state.carrier state.finite = 2 * state.edgeCount)
    (euler : state.eulerMeasure = 0) : state.numberedMap.IsPlanar := by
  let map := state.numberedMap
  let well := state.numberedMap_wellFormed involutive free
  let iso : state.system.Isomorphism (map.componentPermutationSystem well) :=
    ⟨state.numbering,fun d => (state.numberedMap_rotation d).symm,fun d => (state.numberedMap_pairing d).symm⟩
  apply (map.isPlanar_iff_componentEulerMeasure_eq_zero well).mpr
  let := state.finite
  let := state.decEq
  rw [map.componentEulerMeasure_eq_eulerPotential_add_edgeCount well,← iso.eulerPotential_eq,
      show map.edgeCount = state.edgeCount from state.numberedMap_edgeCount twice]
  exact euler

end Undec.Core.Holant.Source.FiniteContractionState

namespace Undec.Core.Holant.Source.IndexedContractionPrefix

open Undec.Core.Holant.Source.Permutation

variable {I V : Type*} {before : FiniteContractionState}
  {data : IndexedContractionData before I V} {processed : Finset I}
  (stage : IndexedContractionPrefix before data processed)

/-- Map each numbered survivor back to its original dart. -/
def numberedSurvivor : Fin stage.state.numberedMap.dartCount ↪ before.carrier :=
  (stage.state.numbering.symm.trans stage.origin).toEmbedding.trans (Function.Embedding.subtype _)

theorem numberedSurvivor_pairing (d : Fin stage.state.numberedMap.dartCount) :
    stage.numberedSurvivor (stage.state.numberedMap.pairing d) =
      before.system.right (stage.numberedSurvivor d) := by
  obtain ⟨old,rfl⟩ := stage.state.numbering.surjective d
  rw [stage.state.numberedMap_pairing]
  change (stage.origin (stage.state.numbering.symm (stage.state.numbering (stage.state.system.right old)))).val =
    before.system.right (stage.origin (stage.state.numbering.symm (stage.state.numbering old))).val
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  exact stage.rightCommutes old

theorem numberedSurvivor_rotation_of_protected
    [Fintype I] [DecidableEq I] (sector : IndexedContractionProtectedSector before data)
    (preserves : stage.PreservesProtectedRotation sector) (d : Fin stage.state.numberedMap.dartCount)
    (inside : sector.contains (stage.numberedSurvivor d)) :
    stage.numberedSurvivor (stage.state.numberedMap.rotation d) =
      before.system.left (stage.numberedSurvivor d) := by
  obtain ⟨old,rfl⟩ := stage.state.numbering.surjective d
  rw [stage.state.numberedMap_rotation]
  change (stage.origin (stage.state.numbering.symm (stage.state.numbering (stage.state.system.left old)))).val =
    before.system.left (stage.origin (stage.state.numbering.symm (stage.state.numbering old))).val
  change sector.contains (stage.origin (stage.state.numbering.symm (stage.state.numbering old))).val at inside
  rw [Equiv.symm_apply_apply] at inside
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  exact preserves old inside

/-- The numbering omits exactly the two darts of each contracted edge. -/
theorem numberedSurvivor_range (d : before.carrier) :
    d ∈ Set.range stage.numberedSurvivor ↔ ∀ i ∈ processed, d ≠ data.start i ∧ d ≠ data.finish i := by
  constructor
  · rintro ⟨point,rfl⟩ i mem
    have survivor := (stage.origin (stage.state.numbering.symm point)).property
    exact ⟨fun same => survivor ⟨i,mem,Or.inl same⟩,fun same => survivor ⟨i,mem,Or.inr same⟩⟩
  · intro kept
    let entry : RemainingEdgeDart data.start data.finish processed :=
      ⟨d,by
        rintro ⟨i,mem,atStart | atFinish⟩
        · exact (kept i mem).1 atStart
        · exact (kept i mem).2 atFinish⟩
    refine ⟨stage.state.numbering (stage.origin.symm entry),?_⟩
    change (stage.origin (stage.state.numbering.symm (stage.state.numbering (stage.origin.symm entry)))).val = d
    rw [Equiv.symm_apply_apply]
    exact congrArg Subtype.val (stage.origin.apply_symm_apply entry)

/-- The numbered vertex classes are exactly those generated by the
selected contractions on the original labels. -/
theorem numberedMap_sameCycle (well : stage.state.numberedMap.WellFormed)
    (d e : Fin stage.state.numberedMap.dartCount) :
    (stage.state.numberedMap.rotationPermutation well).SameCycle d e ↔
      Relation.EqvGen (ProcessedIndexedEdgeStep processed data.child data.parent)
        (data.label (stage.numberedSurvivor d)) (data.label (stage.numberedSurvivor e)) := by
  obtain ⟨d,rfl⟩ := stage.state.numbering.surjective d
  obtain ⟨e,rfl⟩ := stage.state.numbering.surjective e
  have commute (p : stage.state.carrier) :
      stage.state.numbering (stage.state.system.left p) =
        (stage.state.numberedMap.rotationPermutation well) (stage.state.numbering p) :=
    (stage.state.numberedMap_rotation p).symm
  refine ((sameCycle_congr stage.state.numbering commute d e).symm).trans ?_
  change stage.state.system.left.SameCycle d e ↔
    Relation.EqvGen (ProcessedIndexedEdgeStep processed data.child data.parent)
      (data.label (stage.origin (stage.state.numbering.symm (stage.state.numbering d))).val)
      (data.label (stage.origin (stage.state.numbering.symm (stage.state.numbering e))).val)
  simpa only [Equiv.symm_apply_apply] using stage.classes d e

section ProtectedRow

variable [Fintype I] [DecidableEq I] {J : Type*}

/-- A row disjoint from every contracted edge survives at the same
ordered positions in the numbered result. -/
theorem runAll_numberedProtectedRow
    (ports : J ↪ before.carrier) (turn : Equiv.Perm J)
    (rotation : ∀ j, before.system.left (ports j) = ports (turn j))
    (awayStart : ∀ i j, ports j ≠ data.start i) (awayFinish : ∀ i j, ports j ≠ data.finish i) :
    let result := runAll before data
    ∃ lifted : J ↪ Fin result.state.numberedMap.dartCount,
      (∀ j, result.numberedSurvivor (lifted j) = ports j) ∧
        ∀ j, result.state.numberedMap.rotation (lifted j) = lifted (turn j) := by
  let result := runAll before data
  let sector : IndexedContractionProtectedSector before data := {
    contains := fun d => ∃ j, ports j = d
    closed := fun _ ⟨j,eq⟩ => ⟨turn j,(rotation j).symm.trans (congrArg before.system.left eq)⟩
    start_disjoint := fun i ⟨j,eq⟩ => awayStart i j eq
    finish_disjoint := fun i ⟨j,eq⟩ => awayFinish i j eq }
  have keep (j : J) : ports j ∈ Set.range result.numberedSurvivor :=
    (result.numberedSurvivor_range _).mpr (fun i _ => ⟨awayStart i j,awayFinish i j⟩)
  let lifted : J ↪ Fin result.state.numberedMap.dartCount := {
    toFun := fun j => Classical.choose (keep j)
    inj' := fun a b equal => ports.injective
      ((Classical.choose_spec (keep a)).symm.trans
        ((congrArg result.numberedSurvivor equal).trans (Classical.choose_spec (keep b)))) }
  have read (j : J) : result.numberedSurvivor (lifted j) = ports j := Classical.choose_spec (keep j)
  refine ⟨lifted,read,fun j => result.numberedSurvivor.injective ?_⟩
  exact (result.numberedSurvivor_rotation_of_protected sector
    (runAll_preservesProtectedRotation sector) (lifted j) ⟨j,(read j).symm⟩).trans
      ((congrArg before.system.left (read j)).trans ((rotation j).trans (read (turn j)).symm))

end ProtectedRow

end Undec.Core.Holant.Source.IndexedContractionPrefix
