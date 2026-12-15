module

public import Undec.Core.Holant.Source.MapNumberedContraction
public import Undec.Core.Holant.Source.PermutationNonloopEdgeSurvivorSuccessor

/-! Edge operations on finite rotation systems. -/

@[expose] public section

namespace Undec.Core.Holant.Source.MapCode

open Permutation

noncomputable section

variable (code : MapCode) (hwell : code.WellFormed)
variable (dart : Fin code.dartCount)

/-- The darts outside the edge containing the displayed dart. -/
abbrev EdgeSurvivor : Type := PairSurvivor dart (code.pairing dart)

include hwell in
theorem ne_partner : dart ≠ code.pairing dart :=
  (hwell.2.2 dart).symm

include hwell in
private theorem card_edgeSurvivor :
    Fintype.card (code.EdgeSurvivor dart) = code.dartCount - 2 := by
  let e : code.EdgeSurvivor dart ≃
      {p : Fin code.dartCount // ¬(p = dart ∨ p = code.pairing dart)} :=
    Equiv.subtypeEquivRight (fun _ => not_or.symm)
  rw [Fintype.card_congr e, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq_or_eq_of_ne (code.ne_partner hwell dart), Fintype.card_fin]

include hwell dart in
private theorem edgeCount_positive : 0 < code.edgeCount := by
  obtain ⟨k, hk⟩ := code.dartCount_even hwell
  have hd := dart.isLt
  unfold MapCode.edgeCount
  omega

/-- The map's permutations and edge count, with its original dart numbering. -/
def contractionState : FiniteContractionState where
  carrier := Fin code.dartCount
  finite := inferInstance
  decEq := inferInstance
  system := code.componentPermutationSystem hwell
  edgeCount := code.edgeCount

/-- The contraction state after splicing the endpoint cycles. -/
def contractedState : FiniteContractionState :=
  (code.contractionState hwell).contractNonloopEdgeState
    dart (code.pairing dart) (code.ne_partner hwell dart)

/-- Splice the two endpoint rotations and remove the paired darts. The
componentwise Euler measure is preserved when the endpoint cycles are distinct. -/
def contractEdge : MapCode := (code.contractedState hwell dart).numberedMap

/-- The numbering of the contracted map identifies its darts with the
survivors of the original pairing. -/
def contractEdgeSurvivors : Fin (code.contractEdge hwell dart).dartCount ≃
    code.EdgeSurvivor dart :=
  (code.contractedState hwell dart).numbering.symm

/-- Read a contracted map's numbered dart as its original dart. -/
def contractEdgeDart : Fin (code.contractEdge hwell dart).dartCount ↪ Fin code.dartCount :=
  (code.contractEdgeSurvivors hwell dart).toEmbedding.trans (Function.Embedding.subtype _)

theorem mem_range_contractEdgeDart (d : Fin code.dartCount) :
    d ∈ Set.range (code.contractEdgeDart hwell dart) ↔
      d ≠ dart ∧ d ≠ code.pairing dart := by
  constructor
  · rintro ⟨x, rfl⟩
    exact (code.contractEdgeSurvivors hwell dart x).prop
  · intro hd
    refine ⟨(code.contractEdgeSurvivors hwell dart).symm ⟨d, hd⟩, ?_⟩
    exact congrArg Subtype.val ((code.contractEdgeSurvivors hwell dart).apply_symm_apply ⟨d, hd⟩)

@[simp] theorem contractEdge_dartCount :
    (code.contractEdge hwell dart).dartCount = code.dartCount - 2 :=
  code.card_edgeSurvivor hwell dart

theorem contractEdge_edgeCount_add_one :
    (code.contractEdge hwell dart).edgeCount + 1 = code.edgeCount := by
  have hp := code.edgeCount_positive hwell dart
  rw [MapCode.edgeCount, code.contractEdge_dartCount hwell dart]
  unfold MapCode.edgeCount at hp ⊢
  omega

theorem contractEdge_wellFormed : (code.contractEdge hwell dart).WellFormed := by
  let p := code.pairingPermutation hwell
  have hi : Function.Involutive p := hwell.2.1
  have hf : ∀ d, p d ≠ d := hwell.2.2
  apply (code.contractedState hwell dart).numberedMap_wellFormed
  · exact erasePair_paired_involutive p dart (p dart)
      (code.ne_partner hwell dart) rfl hi
  · exact erasePair_paired_fixedPointFree p dart (p dart)
      (code.ne_partner hwell dart) rfl hi hf

theorem contractEdge_pairing (d : Fin (code.contractEdge hwell dart).dartCount) :
    code.contractEdgeDart hwell dart ((code.contractEdge hwell dart).pairing d) =
      code.pairing (code.contractEdgeDart hwell dart d) := by
  let state := code.contractedState hwell dart
  obtain ⟨x, rfl⟩ := state.numbering.surjective d
  change (state.numbering.symm (state.numberedMap.pairing (state.numbering x))).val =
    code.pairing (state.numbering.symm (state.numbering x)).val
  rw [state.numberedMap_pairing, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact erasePair_paired_apply_val (code.pairingPermutation hwell) dart
    (code.pairing dart) (code.ne_partner hwell dart) rfl hwell.2.1 x

theorem contractEdge_rotation (d : Fin (code.contractEdge hwell dart).dartCount) :
    code.contractEdgeSurvivors hwell dart ((code.contractEdge hwell dart).rotation d) =
      contractNonloopRotation (code.rotationPermutation hwell) dart (code.pairing dart)
        (code.ne_partner hwell dart) (code.contractEdgeSurvivors hwell dart d) := by
  let state := code.contractedState hwell dart
  obtain ⟨x, rfl⟩ := state.numbering.surjective d
  change state.numbering.symm (state.numberedMap.rotation (state.numbering x)) =
    state.system.left (state.numbering.symm (state.numbering x))
  rw [state.numberedMap_rotation, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

theorem contractEdge_rotation_of_successor_survives
    (d : Fin (code.contractEdge hwell dart).dartCount)
    (hfirst : code.rotation (code.contractEdgeDart hwell dart d) ≠ dart)
    (hsecond : code.rotation (code.contractEdgeDart hwell dart d) ≠ code.pairing dart) :
    code.contractEdgeDart hwell dart ((code.contractEdge hwell dart).rotation d) =
      code.rotation (code.contractEdgeDart hwell dart d) := by
  let state := code.contractedState hwell dart
  obtain ⟨x, rfl⟩ := state.numbering.surjective d
  change code.rotation (state.numbering.symm (state.numbering x)).val ≠ dart at hfirst
  change code.rotation (state.numbering.symm (state.numbering x)).val ≠ code.pairing dart at hsecond
  change (state.numbering.symm (state.numberedMap.rotation (state.numbering x))).val =
    code.rotation (state.numbering.symm (state.numbering x)).val
  rw [Equiv.symm_apply_apply] at hfirst hsecond
  rw [state.numberedMap_rotation, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact (code.componentPermutationSystem hwell).contractNonloopEdge_left_apply_val_of_successor_survives
    dart (code.pairing dart) (code.ne_partner hwell dart) x hfirst hsecond

theorem contractEdge_componentEulerMeasure
    (hnonloop : ¬(code.rotationPermutation hwell).SameCycle dart (code.pairing dart)) :
    (code.contractEdge hwell dart).componentEulerMeasure = code.componentEulerMeasure := by
  let state := code.contractedState hwell dart
  let result := code.contractEdge hwell dart
  have hresult := code.contractEdge_wellFormed hwell dart
  let iso : state.system.Isomorphism (result.componentPermutationSystem hresult) :=
    ⟨state.numbering, fun p => (state.numberedMap_rotation p).symm,
      fun p => (state.numberedMap_pairing p).symm⟩
  have hedge : result.edgeCount = state.edgeCount := by
    have h : result.edgeCount + 1 = code.edgeCount := code.contractEdge_edgeCount_add_one hwell dart
    change result.edgeCount = code.edgeCount - 1
    omega
  have heuler := (code.contractionState hwell).contractsTo_contractNonloopEdgeState dart
    (code.pairing dart) (code.ne_partner hwell dart) rfl hwell.2.1 hnonloop
    (code.edgeCount_positive hwell dart)
  let := state.finite
  let := state.decEq
  rw [result.componentEulerMeasure_eq_eulerPotential_add_edgeCount hresult, ← iso.eulerPotential_eq,
    hedge, code.componentEulerMeasure_eq_eulerPotential_add_edgeCount hwell]
  exact (FiniteContractionState.eulerMeasure_eq_of_contractsTo heuler).symm

/-- Contraction of an edge between distinct vertex cycles preserves and
reflects componentwise planarity, including a disappearing component. -/
theorem contractEdge_isPlanar_iff
    (hnonloop : ¬(code.rotationPermutation hwell).SameCycle dart (code.pairing dart)) :
    (code.contractEdge hwell dart).IsPlanar ↔ code.IsPlanar := by
  rw [(code.contractEdge hwell dart).isPlanar_iff_componentEulerMeasure_eq_zero
    (code.contractEdge_wellFormed hwell dart),
    code.contractEdge_componentEulerMeasure hwell dart hnonloop,
    code.isPlanar_iff_componentEulerMeasure_eq_zero hwell]

/-- The state after deleting the paired darts from their vertex cycles. -/
def deletedState : FiniteContractionState where
  carrier := code.EdgeSurvivor dart
  finite := inferInstance
  decEq := inferInstance
  system := (code.componentPermutationSystem hwell).erasePairedEdge dart
    (code.pairing dart) (code.ne_partner hwell dart)
  edgeCount := code.edgeCount - 1

/-- Remove both darts of an edge, bypassing them in their old vertex cycles. -/
def deleteEdge : MapCode := (code.deletedState hwell dart).numberedMap

/-- The numbering of the deleted map identifies its darts with the original survivors. -/
def deleteEdgeSurvivors : Fin (code.deleteEdge hwell dart).dartCount ≃
    code.EdgeSurvivor dart :=
  (code.deletedState hwell dart).numbering.symm

/-- Read a numbered dart after deletion as its original dart. -/
def deleteEdgeDart : Fin (code.deleteEdge hwell dart).dartCount ↪ Fin code.dartCount :=
  (code.deleteEdgeSurvivors hwell dart).toEmbedding.trans (Function.Embedding.subtype _)

theorem mem_range_deleteEdgeDart (d : Fin code.dartCount) :
    d ∈ Set.range (code.deleteEdgeDart hwell dart) ↔
      d ≠ dart ∧ d ≠ code.pairing dart := by
  constructor
  · rintro ⟨x, rfl⟩
    exact (code.deleteEdgeSurvivors hwell dart x).prop
  · intro hd
    refine ⟨(code.deleteEdgeSurvivors hwell dart).symm ⟨d, hd⟩, ?_⟩
    exact congrArg Subtype.val ((code.deleteEdgeSurvivors hwell dart).apply_symm_apply ⟨d, hd⟩)

@[simp] theorem deleteEdge_dartCount :
    (code.deleteEdge hwell dart).dartCount = code.dartCount - 2 :=
  code.card_edgeSurvivor hwell dart

theorem deleteEdge_edgeCount_add_one :
    (code.deleteEdge hwell dart).edgeCount + 1 = code.edgeCount := by
  have hp := code.edgeCount_positive hwell dart
  rw [MapCode.edgeCount, code.deleteEdge_dartCount hwell dart]
  unfold MapCode.edgeCount at hp ⊢
  omega

theorem deleteEdge_wellFormed : (code.deleteEdge hwell dart).WellFormed := by
  let p := code.pairingPermutation hwell
  have hi : Function.Involutive p := hwell.2.1
  have hf : ∀ d, p d ≠ d := hwell.2.2
  apply (code.deletedState hwell dart).numberedMap_wellFormed
  · exact erasePair_paired_involutive p dart (p dart)
      (code.ne_partner hwell dart) rfl hi
  · exact erasePair_paired_fixedPointFree p dart (p dart)
      (code.ne_partner hwell dart) rfl hi hf

theorem deleteEdge_pairing (d : Fin (code.deleteEdge hwell dart).dartCount) :
    code.deleteEdgeDart hwell dart ((code.deleteEdge hwell dart).pairing d) =
      code.pairing (code.deleteEdgeDart hwell dart d) := by
  let state := code.deletedState hwell dart
  obtain ⟨x, rfl⟩ := state.numbering.surjective d
  change (state.numbering.symm (state.numberedMap.pairing (state.numbering x))).val =
    code.pairing (state.numbering.symm (state.numbering x)).val
  rw [state.numberedMap_pairing, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact erasePair_paired_apply_val (code.pairingPermutation hwell) dart
    (code.pairing dart) (code.ne_partner hwell dart) rfl hwell.2.1 x

theorem deleteEdge_rotation (d : Fin (code.deleteEdge hwell dart).dartCount) :
    code.deleteEdgeSurvivors hwell dart ((code.deleteEdge hwell dart).rotation d) =
      erasePair (code.rotationPermutation hwell) dart (code.pairing dart)
        (code.ne_partner hwell dart) (code.deleteEdgeSurvivors hwell dart d) := by
  let state := code.deletedState hwell dart
  obtain ⟨x, rfl⟩ := state.numbering.surjective d
  change state.numbering.symm (state.numberedMap.rotation (state.numbering x)) =
    state.system.left (state.numbering.symm (state.numbering x))
  rw [state.numberedMap_rotation, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

theorem deleteEdge_rotation_of_successor_survives
    (d : Fin (code.deleteEdge hwell dart).dartCount)
    (hfirst : code.rotation (code.deleteEdgeDart hwell dart d) ≠ dart)
    (hsecond : code.rotation (code.deleteEdgeDart hwell dart d) ≠ code.pairing dart) :
    code.deleteEdgeDart hwell dart ((code.deleteEdge hwell dart).rotation d) =
      code.rotation (code.deleteEdgeDart hwell dart d) := by
  let state := code.deletedState hwell dart
  obtain ⟨x, rfl⟩ := state.numbering.surjective d
  change code.rotation (state.numbering.symm (state.numbering x)).val ≠ dart at hfirst
  change code.rotation (state.numbering.symm (state.numbering x)).val ≠ code.pairing dart at hsecond
  change (state.numbering.symm (state.numberedMap.rotation (state.numbering x))).val =
    code.rotation (state.numbering.symm (state.numbering x)).val
  rw [Equiv.symm_apply_apply] at hfirst hsecond
  rw [state.numberedMap_rotation, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact congrArg Subtype.val (erasePair_apply_of_image_ne (code.rotationPermutation hwell)
    dart (code.pairing dart) (code.ne_partner hwell dart) x hfirst hsecond)

private theorem erasePair_apply_val_of_adjacent
    {α : Type*} [DecidableEq α] (r : Equiv.Perm α)
    {a b : α} (hab : a ≠ b) (adjacent : r a = b)
    (x : PairSurvivor a b) (hnext : r x.val = a) :
    (erasePair r a b hab x).val = r b := by
  have hskip : erasePoint r a (pairSurvivorAfterFirst x) = secondAfterFirst hab := by
    apply Subtype.ext
    rw [erasePoint_apply_val]
    change (if r x.val = a then r a else r x.val) = b
    simp [hnext, adjacent]
  have hstay : r b ≠ a := fun heq => x.prop.2 (r.injective (hnext.trans heq.symm))
  rw [erasePair_apply_val, hskip, ite_eq_left rfl, erasePoint_apply_val]
  exact ite_eq_right hstay

/-- When the old successor is the first dart of an adjacent edge pair,
deletion skips the two deleted darts together. -/
theorem deleteEdge_rotation_of_adjacent
    (hadj : code.rotation dart = code.pairing dart)
    (d : Fin (code.deleteEdge hwell dart).dartCount)
    (hnext : code.rotation (code.deleteEdgeDart hwell dart d) = dart) :
    code.deleteEdgeDart hwell dart ((code.deleteEdge hwell dart).rotation d) =
      code.rotation (code.pairing dart) := by
  let state := code.deletedState hwell dart
  obtain ⟨x, rfl⟩ := state.numbering.surjective d
  change code.rotation (state.numbering.symm (state.numbering x)).val = dart at hnext
  change (state.numbering.symm (state.numberedMap.rotation (state.numbering x))).val =
    code.rotation (code.pairing dart)
  rw [Equiv.symm_apply_apply] at hnext
  rw [state.numberedMap_rotation, Equiv.symm_apply_apply]
  exact erasePair_apply_val_of_adjacent (code.rotationPermutation hwell)
    (code.ne_partner hwell dart) hadj x hnext

private theorem erasePair_mul_of_adjacent
    {α : Type*} [DecidableEq α] (rotation pairing : Equiv.Perm α)
    {a b : α} (hab : a ≠ b) (hpair : pairing a = b)
    (hinv : Function.Involutive pairing) (hadj : rotation a = b) :
    erasePair rotation a b hab * erasePair pairing a b hab =
      erasePair (rotation * pairing) a b hab := by
  ext x
  let y := erasePair pairing a b hab x
  have hy : y.val = pairing x.val :=
    erasePair_paired_apply_val pairing a b hab hpair hinv x
  have hyb : rotation y.val ≠ b := fun heq =>
    y.prop.1 (rotation.injective (heq.trans hadj.symm))
  change (erasePair rotation a b hab y).val =
    (erasePair (rotation * pairing) a b hab x).val
  by_cases hya : rotation y.val = a
  · rw [erasePair_apply_val_of_adjacent rotation hab hadj y hya]
    have hfirst : (rotation * pairing) x.val = a := by
      simpa only [Equiv.Perm.mul_apply, ← hy] using hya
    have hsecond : (rotation * pairing) a ≠ b := by
      simp only [Equiv.Perm.mul_apply, hpair]
      exact fun heq => hab (rotation.injective (hadj.trans heq.symm))
    rw [PermutationSystem.erasePair_apply_val_of_image_first _ a b hab x hfirst hsecond]
    simp [Equiv.Perm.mul_apply, hpair]
  · rw [erasePair_apply_of_image_ne rotation a b hab y hya hyb,
      erasePair_apply_of_image_ne (rotation * pairing) a b hab x]
    · simp only [Equiv.Perm.mul_apply, hy]
    · simpa only [Equiv.Perm.mul_apply, ← hy] using hya
    · simpa only [Equiv.Perm.mul_apply, ← hy] using hyb

private theorem orbitCount_erasePair_adjacent_rotation
    {α : Type*} [Fintype α] [DecidableEq α] (r : Equiv.Perm α)
    {a b : α} (hab : a ≠ b) (hadj : r a = b) (hrest : r b ≠ a) :
    orbitCount (erasePair r a b hab) = orbitCount r := by
  have ha : r a ≠ a := hadj ▸ hab.symm
  have hb : erasePoint r a (secondAfterFirst hab) ≠ secondAfterFirst hab := by
    intro heq
    have hval := congrArg Subtype.val heq
    rw [erasePoint_apply_val] at hval
    change (if r b = a then r a else r b) = b at hval
    rw [ite_eq_right hrest] at hval
    exact hab (r.injective (hadj.trans hval.symm))
  simpa [erasedOrbitLoss, ha, hb] using orbitCount_erasePair_add_losses r a b hab

private theorem orbitCount_erasePair_adjacent_face
    {α : Type*} [Fintype α] [DecidableEq α] (r p : Equiv.Perm α)
    {a b : α} (hab : a ≠ b) (hpair : p a = b) (hinv : Function.Involutive p)
    (hadj : r a = b) (hrest : r b ≠ a) :
    orbitCount (erasePair (r * p) a b hab) + 1 = orbitCount (r * p) := by
  have ha : (r * p) a ≠ a := by
    simpa only [Equiv.Perm.mul_apply, hpair] using hrest
  have hback : p b = a := hpair ▸ hinv a
  have hb : (r * p) b = b := by
    simp [Equiv.Perm.mul_apply, hback, hadj]
  have hb' : erasePoint (r * p) a (secondAfterFirst hab) = secondAfterFirst hab := by
    apply Subtype.ext
    rw [erasePoint_apply_val]
    change (if (r * p) b = a then (r * p) a else (r * p) b) = b
    simp [hb, hab.symm]
  simpa only [erasedOrbitLoss, ha, hb', ↓reduceIte, add_zero] using
    orbitCount_erasePair_add_losses (r * p) a b hab

private theorem eulerPotential_eraseAdjacentEdge
    {α : Type*} [Fintype α] [DecidableEq α] (s : PermutationSystem α)
    {a b : α} (hab : a ≠ b) (hpair : s.right a = b) (hinv : Function.Involutive s.right)
    (hadj : s.left a = b) (hrest : s.left b ≠ a) :
    (s.erasePairedEdge a b hab).eulerPotential = s.eulerPotential + 1 := by
  let c : PairSurvivor a b :=
    ⟨s.left b, hrest, fun h => hab (s.left.injective (hadj.trans h.symm))⟩
  have hb : s.left.SameCycle b c.val := (Equiv.Perm.SameCycle.refl s.left b).apply_right
  have ha : s.left.SameCycle a c.val :=
    (hadj ▸ (Equiv.Perm.SameCycle.refl s.left a).apply_right).trans hb
  have hc := s.componentCount_erasePairedEdge a b hab hpair hinv c ha hb
  have hv := orbitCount_erasePair_adjacent_rotation s.left hab hadj hrest
  have hf := orbitCount_erasePair_adjacent_face s.left s.right hab hpair hinv hadj hrest
  unfold PermutationSystem.eulerPotential
  rw [hc]
  change 2 * (s.componentCount : ℤ) - orbitCount (erasePair s.left a b hab) -
    orbitCount (erasePair s.left a b hab * erasePair s.right a b hab) =
      2 * (s.componentCount : ℤ) - orbitCount s.left - orbitCount (s.left * s.right) + 1
  rw [hv, erasePair_mul_of_adjacent _ _ hab hpair hinv hadj]
  omega

/-- Deleting an adjacent loop whose vertex retains a dart leaves the componentwise
Euler measure unchanged. -/
theorem deleteEdge_componentEulerMeasure_of_adjacent
    (hadj : code.rotation dart = code.pairing dart)
    (hrest : code.rotation (code.pairing dart) ≠ dart) :
    (code.deleteEdge hwell dart).componentEulerMeasure = code.componentEulerMeasure := by
  let state := code.deletedState hwell dart
  let result := code.deleteEdge hwell dart
  have hresult := code.deleteEdge_wellFormed hwell dart
  let iso : state.system.Isomorphism (result.componentPermutationSystem hresult) :=
    ⟨state.numbering, fun p => (state.numberedMap_rotation p).symm,
      fun p => (state.numberedMap_pairing p).symm⟩
  let := state.finite
  let := state.decEq
  have heuler : state.system.eulerPotential = (code.componentPermutationSystem hwell).eulerPotential + 1 :=
    eulerPotential_eraseAdjacentEdge (code.componentPermutationSystem hwell)
      (code.ne_partner hwell dart) rfl hwell.2.1 hadj hrest
  have hedge : result.edgeCount + 1 = code.edgeCount := code.deleteEdge_edgeCount_add_one hwell dart
  rw [result.componentEulerMeasure_eq_eulerPotential_add_edgeCount hresult,
    ← iso.eulerPotential_eq, heuler, code.componentEulerMeasure_eq_eulerPotential_add_edgeCount hwell]
  omega

/-- An adjacent loop can be deleted in either direction of the planarity test
when its vertex still has at least one dart. -/
theorem deleteEdge_isPlanar_iff_of_adjacent
    (hadj : code.rotation dart = code.pairing dart)
    (hrest : code.rotation (code.pairing dart) ≠ dart) :
    (code.deleteEdge hwell dart).IsPlanar ↔ code.IsPlanar := by
  rw [(code.deleteEdge hwell dart).isPlanar_iff_componentEulerMeasure_eq_zero
    (code.deleteEdge_wellFormed hwell dart),
    code.deleteEdge_componentEulerMeasure_of_adjacent hwell dart hadj hrest,
    code.isPlanar_iff_componentEulerMeasure_eq_zero hwell]

private def isolatedLoopSystem : PermutationSystem Bool where
  left := Equiv.swap false true
  right := Equiv.swap false true

private theorem isolatedLoopSystem_eulerPotential : isolatedLoopSystem.eulerPotential = -1 := by
  have hcomponent : isolatedLoopSystem.componentCount = 1 := by
    have hcon (x y : Bool) : isolatedLoopSystem.Connected x y := by
      cases x <;> cases y
      · exact Relation.EqvGen.refl _
      · exact isolatedLoopSystem.connected_of_right_sameCycle ⟨1, by decide⟩
      · exact isolatedLoopSystem.connected_of_right_sameCycle ⟨1, by decide⟩
      · exact Relation.EqvGen.refl _
    unfold PermutationSystem.componentCount
    apply Nat.card_eq_one_iff_unique.mpr
    refine ⟨⟨?_⟩, ⟨Quotient.mk _ false⟩⟩
    intro x y
    exact Quotient.inductionOn₂ x y (fun a b => Quotient.sound (hcon a b))
  have hseparate : ¬ (1 : Equiv.Perm Bool).SameCycle false true := fun h =>
    Bool.noConfusion (sameCycle_eq_of_fixed h (by simp))
  have hswap : orbitCount (Equiv.swap false true) = 1 := by
    simpa [orbitCount_one] using orbitCount_swap_mul_of_not_sameCycle hseparate
  rw [PermutationSystem.eulerPotential, hcomponent]
  change 2 * (1 : ℤ) - (orbitCount (Equiv.swap false true) : ℤ) -
    (orbitCount (Equiv.swap false true * Equiv.swap false true) : ℤ) = -1
  simp [hswap, orbitCount_one]

private def isolatedLoopSumIsomorphism
    {α : Type*} [DecidableEq α] (s : PermutationSystem α)
    {a b : α} (hab : a ≠ b) (hpair : s.right a = b) (hinv : Function.Involutive s.right)
    (hadj : s.left a = b) (hback : s.left b = a) :
    (isolatedLoopSystem.sum (s.erasePairedEdge a b hab)).Isomorphism s where
  pointEquiv := PermutationSystem.isolatedPairSumEquiv a b hab
  left_commutes := by
    rintro (d | d)
    · cases d
      · simpa [isolatedLoopSystem, PermutationSystem.sum,
          PermutationSystem.isolatedPairSumEquiv] using hadj.symm
      · simpa [isolatedLoopSystem, PermutationSystem.sum,
          PermutationSystem.isolatedPairSumEquiv] using hback.symm
    · have ha : s.left d.val ≠ a := fun h => d.prop.2 (s.left.injective (h.trans hback.symm))
      have hb : s.left d.val ≠ b := fun h => d.prop.1 (s.left.injective (h.trans hadj.symm))
      exact congrArg Subtype.val (erasePair_apply_of_image_ne s.left a b hab d ha hb)
  right_commutes := by
    rintro (d | d)
    · cases d
      · simpa [isolatedLoopSystem, PermutationSystem.sum,
          PermutationSystem.isolatedPairSumEquiv] using hpair.symm
      · have hback' : s.right b = a := hpair ▸ hinv a
        simpa [isolatedLoopSystem, PermutationSystem.sum,
          PermutationSystem.isolatedPairSumEquiv] using hback'.symm
    · exact erasePair_paired_apply_val s.right a b hab hpair hinv d

/-- Deleting any adjacent loop preserves the componentwise planar Euler
equation. A vertex with just that loop disappears as an active component. -/
theorem deleteEdge_isPlanar_iff_adjacent
    (hadj : code.rotation dart = code.pairing dart) :
    (code.deleteEdge hwell dart).IsPlanar ↔ code.IsPlanar := by
  by_cases hrest : code.rotation (code.pairing dart) ≠ dart
  · exact code.deleteEdge_isPlanar_iff_of_adjacent hwell dart hadj hrest
  let state := code.deletedState hwell dart
  let result := code.deleteEdge hwell dart
  have hresult := code.deleteEdge_wellFormed hwell dart
  let iso : state.system.Isomorphism (result.componentPermutationSystem hresult) :=
    ⟨state.numbering, fun p => (state.numberedMap_rotation p).symm,
      fun p => (state.numberedMap_pairing p).symm⟩
  let := state.finite
  let := state.decEq
  have h1 := (isolatedLoopSumIsomorphism (code.componentPermutationSystem hwell)
    (code.ne_partner hwell dart) rfl hwell.2.1 hadj (not_not.mp hrest)).eulerPotential_eq
  rw [PermutationSystem.eulerPotential_sum, isolatedLoopSystem_eulerPotential] at h1
  have hedge := code.deleteEdge_edgeCount_add_one hwell dart
  change result.edgeCount + 1 = code.edgeCount at hedge
  rw [result.isPlanar_iff_componentEulerMeasure_eq_zero hresult,
    code.isPlanar_iff_componentEulerMeasure_eq_zero hwell,
    result.componentEulerMeasure_eq_eulerPotential_add_edgeCount hresult,
    code.componentEulerMeasure_eq_eulerPotential_add_edgeCount hwell, ← iso.eulerPotential_eq]
  change -1 + state.system.eulerPotential = _ at h1
  omega

/-- All darts of a one-vertex map belong to the same rotation orbit. -/
theorem rotation_sameCycle_of_vertexCount_eq_one
    (hvertex : code.vertexCount = 1) (a b : Fin code.dartCount) :
    (code.rotationPermutation hwell).SameCycle a b := by
  have hc : Nat.card (OrbitQuotient (code.rotationPermutation hwell)) = 1 := by
    rw [card_orbitQuotient, ← code.vertexCount_eq_orbitCount hwell, hvertex]
  have : Subsingleton (OrbitQuotient (code.rotationPermutation hwell)) :=
    (Nat.card_eq_one_iff_unique.mp hc).1
  exact Quotient.exact (Subsingleton.elim
    (⟦a⟧ : OrbitQuotient (code.rotationPermutation hwell)) ⟦b⟧)

include hwell in
theorem componentCount_of_vertexCount_eq_one (hvertex : code.vertexCount = 1) :
    code.componentCount = 1 := by
  let system := code.componentPermutationSystem hwell
  have hcycles : Nat.card (OrbitQuotient system.left) = 1 := by
    rw [card_orbitQuotient]
    exact (code.vertexCount_eq_orbitCount hwell).symm.trans hvertex
  obtain ⟨x⟩ := (Nat.card_eq_one_iff_unique.mp hcycles).2
  obtain ⟨d, _⟩ := Quotient.exists_rep x
  rw [← code.componentPermutationSystem_componentCount hwell]
  change Nat.card system.ComponentQuotient = 1
  apply Nat.card_eq_one_iff_unique.mpr
  refine ⟨⟨?_⟩, ⟨Quotient.mk _ d⟩⟩
  intro a b
  refine Quotient.inductionOn₂ a b fun p q => Quotient.sound ?_
  exact system.connected_of_left_sameCycle (code.rotation_sameCycle_of_vertexCount_eq_one
    hwell hvertex p q)

private theorem twice_orbitCount_le_card_of_no_fixed
    {α : Type*} [Fintype α] [DecidableEq α]
    (p : Equiv.Perm α) (hfixed : ∀ d, p d ≠ d) :
    2 * orbitCount p ≤ Fintype.card α := by
  have hempty : IsEmpty {d // p d = d} := ⟨fun d => hfixed d.val d.prop⟩
  rw [orbitCount, Fintype.card_eq_zero_iff.mpr hempty, add_zero]
  have hlower := Multiset.card_nsmul_le_sum
    (s := p.cycleType) (a := 2) (fun _ h => Equiv.Perm.two_le_of_mem_cycleType h)
  rw [nsmul_eq_mul, mul_comm] at hlower
  exact hlower.trans p.sum_cycleType_le

/-- If every edge of a nonempty plane rotation system is a loop, some edge
has adjacent reverse darts. Each component contributes one vertex and one
more face than it has edges. -/
theorem exists_adjacent_pair_of_planar_of_all_loops
    (hplane : code.IsPlanar) (dart : Fin code.dartCount)
    (hloop : ∀ d, (code.rotationPermutation hplane.1).SameCycle d (code.pairing d)) :
    ∃ d, code.rotation d = code.pairing d := by
  let r := code.rotationPermutation hplane.1
  let s := code.componentPermutationSystem hplane.1
  have hconnected (a b : Fin code.dartCount) : s.Connected a b ↔ r.SameCycle a b := by
    refine ⟨fun h => ?_, s.connected_of_left_sameCycle⟩
    induction h with
    | rel x y hstep =>
        rcases hstep with hl | hr
        · exact hl ▸ (Equiv.Perm.SameCycle.refl r x).apply_right
        · exact hr ▸ hloop x
    | refl x => exact Equiv.Perm.SameCycle.refl r x
    | symm _ _ _ h => exact h.symm
    | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
  have hcounts : code.componentCount = code.vertexCount := by
    rw [← code.componentPermutationSystem_componentCount hplane.1,
      code.vertexCount_eq_orbitCount hplane.1, ← card_orbitQuotient]
    exact Nat.card_congr (Quotient.congrRight hconnected)
  have hpositive : 0 < code.vertexCount := by
    rw [code.vertexCount_eq_orbitCount hplane.1, ← card_orbitQuotient]
    let _ : Nonempty (OrbitQuotient r) := ⟨⟦dart⟧⟩
    exact Nat.card_pos
  by_contra! hno
  have hface : ∀ x, code.facePermutation hplane.1 x ≠ x := by
    intro x hx
    apply hno (code.pairing x)
    change code.rotation (code.pairing x) = x at hx
    rw [hplane.1.2.1]
    exact hx
  have hcount := twice_orbitCount_le_card_of_no_fixed
    (code.facePermutation hplane.1) hface
  rw [← code.faceCount_eq_orbitCount hplane.1, Fintype.card_fin] at hcount
  have heuler := hplane.2
  simp [MapCode.eulerCharacteristic, hcounts, MapCode.edgeCount] at heuler
  obtain ⟨k, hk⟩ := code.dartCount_even hplane.1
  omega

/-- A plane one-vertex map contains an edge with consecutive reverse darts.
Such a pair gives a singleton face. -/
theorem exists_adjacent_pair_of_planar_bouquet
    (hplane : code.IsPlanar) (hvertex : code.vertexCount = 1) :
    ∃ d, code.rotation d = code.pairing d := by
  by_contra! hno
  have hface : ∀ x, code.facePermutation hplane.1 x ≠ x := by
    intro x hx
    apply hno (code.pairing x)
    change code.rotation (code.pairing x) = x at hx
    rw [hplane.1.2.1]
    exact hx
  have hcount := twice_orbitCount_le_card_of_no_fixed
    (code.facePermutation hplane.1) hface
  rw [← code.faceCount_eq_orbitCount hplane.1, Fintype.card_fin] at hcount
  have heuler := hplane.2
  have hcomponents := code.componentCount_of_vertexCount_eq_one hplane.1 hvertex
  have hparity := code.dartCount_even hplane.1
  simp [MapCode.eulerCharacteristic, hvertex, hcomponents, MapCode.edgeCount] at heuler
  obtain ⟨k, hk⟩ := hparity
  omega

include hwell in
private theorem isPlanar_of_no_darts (hzero : code.dartCount = 0) :
    code.IsPlanar := by
  refine ⟨hwell, ?_⟩
  simp [MapCode.eulerCharacteristic, MapCode.componentCount, MapCode.vertexCount,
    MapCode.faceCount, MapCode.edgeCount, MapCode.countOrbits, hzero]

/-- Remove adjacent reverse darts from a plane one-vertex map. Deleting the
last edge yields the empty map rather than an extra isolated vertex. -/
theorem deleteEdge_isPlanar_of_adjacent_bouquet
    (hplane : code.IsPlanar) (hvertex : code.vertexCount = 1)
    (hadj : code.rotation dart = code.pairing dart) :
    (code.deleteEdge hplane.1 dart).IsPlanar := by
  let p := code.rotationPermutation hplane.1
  let b := code.pairing dart
  by_cases hlast : p b = dart
  · have hall : ∀ n : ℕ, (p ^ n) dart = dart ∨ (p ^ n) dart = b := by
      intro n
      induction n with
      | zero => left; rfl
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        rcases ih with ha | hb
        · exact Or.inr ((congrArg p ha).trans hadj)
        · exact Or.inl ((congrArg p hb).trans hlast)
    have hempty : IsEmpty (code.EdgeSurvivor dart) := by
      refine ⟨fun x => ?_⟩
      obtain ⟨n, hn⟩ := (code.rotation_sameCycle_of_vertexCount_eq_one
        hplane.1 hvertex dart x.val).exists_nat_pow_eq
      rcases hall n with ha | hb
      · exact x.prop.1 (hn.symm.trans ha)
      · exact x.prop.2 (hn.symm.trans hb)
    apply isPlanar_of_no_darts _ (code.deleteEdge_wellFormed hplane.1 dart)
    change Fintype.card (code.EdgeSurvivor dart) = 0
    exact Fintype.card_eq_zero_iff.mpr hempty
  · exact (code.deleteEdge_isPlanar_iff_of_adjacent hplane.1 dart hadj hlast).mpr hplane

end

end Undec.Core.Holant.Source.MapCode
