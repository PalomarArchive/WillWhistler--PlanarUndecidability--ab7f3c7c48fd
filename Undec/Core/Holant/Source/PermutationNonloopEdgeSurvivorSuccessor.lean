module

public import Undec.Core.Holant.Source.PermutationNonloopEdgeIsolated

/-!
# Unchanged successor at a retained dart

Contracting a non-loop edge only changes the successor of surviving
darts whose old successor is one of the two deleted darts. This
pointwise fact is useful for context rows while contracting a marked
train; the new high row needs a separate cyclic splice calculation.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.PermutationSystem

open Permutation

variable {α : Type*} [DecidableEq α]

/-- A survivor pointing to the second deleted dart bypasses it to
that dart's successor, provided the successor is not the first
deleted dart. -/
theorem erasePair_apply_val_of_image_second
    (permutation : Equiv.Perm α)
    (first second : α) (hdistinct : first ≠ second)
    (point : PairSurvivor first second)
    (himage : permutation point.val = second)
    (hnext : permutation second ≠ first) :
    (erasePair permutation first second hdistinct point).val =
      permutation second := by
  rw [erasePair_apply_val]
  have hfirstStage :
      erasePoint permutation first (pairSurvivorAfterFirst point) =
        secondAfterFirst hdistinct := by
    apply Subtype.ext
    rw [erasePoint_apply_val]
    change (if permutation point.val = first then permutation first
      else permutation point.val) = second
    rw [himage]
    simp [hdistinct.symm]
  rw [hfirstStage, ite_eq_left rfl, erasePoint_apply_val]
  change (if permutation second = first then permutation first
    else permutation second) = permutation second
  simp [hnext]

/-- The corresponding bypass of the first deleted dart. -/
theorem erasePair_apply_val_of_image_first
    (permutation : Equiv.Perm α)
    (first second : α) (hdistinct : first ≠ second)
    (point : PairSurvivor first second)
    (himage : permutation point.val = first)
    (hnext : permutation first ≠ second) :
    (erasePair permutation first second hdistinct point).val =
      permutation first := by
  rw [erasePair_apply_val]
  have hfirstStage :
      erasePoint permutation first (pairSurvivorAfterFirst point) =
        ⟨permutation first, by
          intro h
          exact point.prop.1
            (permutation.injective (himage.trans h.symm))⟩ := by
    apply Subtype.ext
    rw [erasePoint_apply_val]
    change (if permutation point.val = first then permutation first
      else permutation point.val) = permutation first
    simp [himage]
  rw [hfirstStage]
  have hne :
      (⟨permutation first, by
        intro h
        exact point.prop.1
          (permutation.injective (himage.trans h.symm))⟩ :
        {value : α // value ≠ first}) ≠
        secondAfterFirst hdistinct := by
    intro h
    exact hnext (congrArg Subtype.val h)
  rw [ite_eq_right hne]

theorem contractNonloopEdge_left_apply_val_of_successor_survives
    (system : PermutationSystem α)
    (first second : α) (hdistinct : first ≠ second)
    (point : PairSurvivor first second)
    (hnextFirst : system.left point.val ≠ first)
    (hnextSecond : system.left point.val ≠ second) :
    ((system.contractNonloopEdge first second hdistinct).left point).val =
      system.left point.val := by
  let joined := system.swapLeft (system.left first) (system.left second)
  have hfirstImage : system.left point.val ≠ system.left first := by
    intro h
    exact point.prop.1 (system.left.injective h)
  have hsecondImage : system.left point.val ≠ system.left second := by
    intro h
    exact point.prop.2 (system.left.injective h)
  have hjoined : joined.left point.val = system.left point.val := by
    simp [joined, swapLeft, Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne hfirstImage hsecondImage]
  change (erasePair joined.left first second hdistinct point).val = _
  have hjoinedFirst : joined.left point.val ≠ first := by
    rw [hjoined]
    exact hnextFirst
  have hjoinedSecond : joined.left point.val ≠ second := by
    rw [hjoined]
    exact hnextSecond
  rw [erasePair_apply_of_image_ne joined.left first second hdistinct
    point hjoinedFirst hjoinedSecond]
  exact hjoined

/-- If an old successor is the second deleted dart, the contracted
successor crosses that edge to the first dart's old successor. -/
theorem contractNonloopEdge_left_apply_val_of_successor_second
    (system : PermutationSystem α)
    (first second : α) (hdistinct : first ≠ second)
    (point : PairSurvivor first second)
    (hnext : system.left point.val = second)
    (hfirstNext : system.left first ≠ first) :
    ((system.contractNonloopEdge first second hdistinct).left point).val =
      system.left first := by
  let joined := system.swapLeft (system.left first) (system.left second)
  have hfirstImage : system.left point.val ≠ system.left first := by
    intro h
    exact point.prop.1 (system.left.injective h)
  have hsecondImage : system.left point.val ≠ system.left second := by
    intro h
    exact point.prop.2 (system.left.injective h)
  have hjoinedPoint : joined.left point.val = second := by
    have hswap := Equiv.swap_apply_of_ne_of_ne
      (hnext ▸ hfirstImage) (hnext ▸ hsecondImage)
    simpa [joined, swapLeft, Equiv.Perm.mul_apply, hnext]
      using hswap
  have hjoinedFirst : joined.left second = system.left first := by
    simp [joined, swapLeft, Equiv.Perm.mul_apply]
  change (erasePair joined.left first second hdistinct point).val = _
  rw [erasePair_apply_val_of_image_second joined.left first second
    hdistinct point hjoinedPoint]
  · exact hjoinedFirst
  · rw [hjoinedFirst]
    exact hfirstNext

/-- The symmetric bypass when the old successor is the first
deleted dart. -/
theorem contractNonloopEdge_left_apply_val_of_successor_first
    (system : PermutationSystem α)
    (first second : α) (hdistinct : first ≠ second)
    (point : PairSurvivor first second)
    (hnext : system.left point.val = first)
    (hsecondNext : system.left second ≠ second) :
    ((system.contractNonloopEdge first second hdistinct).left point).val =
      system.left second := by
  let joined := system.swapLeft (system.left first) (system.left second)
  have hfirstImage : system.left point.val ≠ system.left first := by
    intro h
    exact point.prop.1 (system.left.injective h)
  have hsecondImage : system.left point.val ≠ system.left second := by
    intro h
    exact point.prop.2 (system.left.injective h)
  have hjoinedPoint : joined.left point.val = first := by
    have hswap := Equiv.swap_apply_of_ne_of_ne
      (hnext ▸ hfirstImage) (hnext ▸ hsecondImage)
    simpa [joined, swapLeft, Equiv.Perm.mul_apply, hnext]
      using hswap
  have hjoinedSecond : joined.left first = system.left second := by
    simp [joined, swapLeft, Equiv.Perm.mul_apply]
  change (erasePair joined.left first second hdistinct point).val = _
  rw [erasePair_apply_val_of_image_first joined.left first second
    hdistinct point hjoinedPoint]
  · exact hjoinedSecond
  · rw [hjoinedSecond]
    exact hsecondNext

end Undec.Core.Holant.Source.PermutationSystem
