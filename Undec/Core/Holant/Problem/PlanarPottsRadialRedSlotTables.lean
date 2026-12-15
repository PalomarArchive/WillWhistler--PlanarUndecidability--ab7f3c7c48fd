module

public import Undec.Core.Holant.Problem.PlanarPottsRadialReturnSlotTransport

/-!
# Red insertion sides and mates on radial slot indices

Each interior red edge pairs two explicit band slots. At a horizontal
site the edge is on side zero. At a vertical site it is on side one
except in the last position. Boundary ports are fixed red mates on
side one.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

theorem radialTileSlotRedSide_boundary
    (k : ℕ) (hk : 0 < k) (port : RadialBoundaryPort k) :
    radialTileSlotRedSide k hk
      (radialBoundaryPortSlot hk port) = true := by
  simpa [radialTileVertexLabelSlot, radialTileRedSide] using
    radialTileSlotRedSide_label k hk (.inl port)

theorem radialTileSlotRedSide_verticalNE
    (k : ℕ) (hk : 0 < k)
    (a : Fin (k - 1)) (b : Fin k) :
    radialTileSlotRedSide k hk
        (radialRedSiteNortheastSlot
          (Sum.inl (a, b) : RadialRedSite k)) =
      decide (b.val < k - 1) := by
  simpa [radialTileVertexLabelSlot, radialTileRedSide] using
    radialTileSlotRedSide_label k hk
      (.inr (Sum.inl (a, b), false))

theorem radialTileSlotRedSide_verticalSW
    (k : ℕ) (hk : 0 < k)
    (a : Fin (k - 1)) (b : Fin k) :
    radialTileSlotRedSide k hk
        (radialRedSiteSouthwestSlot
          (Sum.inl (a, b) : RadialRedSite k)) =
      decide (b.val < k - 1) := by
  simpa [radialTileVertexLabelSlot, radialTileRedSide] using
    radialTileSlotRedSide_label k hk
      (.inr (Sum.inl (a, b), true))

theorem radialTileSlotRedSide_horizontalNE
    (k : ℕ) (hk : 0 < k)
    (a : Fin k) (b : Fin (k - 1)) :
    radialTileSlotRedSide k hk
        (radialRedSiteNortheastSlot
          (Sum.inr (a, b) : RadialRedSite k)) = false := by
  simpa [radialTileVertexLabelSlot, radialTileRedSide] using
    radialTileSlotRedSide_label k hk
      (.inr (Sum.inr (a, b), false))

theorem radialTileSlotRedSide_horizontalSW
    (k : ℕ) (hk : 0 < k)
    (a : Fin k) (b : Fin (k - 1)) :
    radialTileSlotRedSide k hk
        (radialRedSiteSouthwestSlot
          (Sum.inr (a, b) : RadialRedSite k)) = false := by
  simpa [radialTileVertexLabelSlot, radialTileRedSide] using
    radialTileSlotRedSide_label k hk
      (.inr (Sum.inr (a, b), true))

theorem radialTileSlotRedSide_rowZero_firstBand
    (k : ℕ) (hk : 0 < k) (b : Fin k) :
    radialTileSlotRedSide k hk (⟨0, hk⟩, (0, b)) = true := by
  simpa [radialBoundaryPortSlot] using
    radialTileSlotRedSide_boundary k hk
      ((2, b) : RadialBoundaryPort k)

theorem radialTileRedMate_rowZero_firstBand
    (k : ℕ) (hk : 0 < k) (b : Fin k) :
    radialTileRedMate k hk (⟨0, hk⟩, (0, b)) =
      (⟨0, hk⟩, (0, b)) := by
  simpa [radialBoundaryPortSlot] using
    radialTileRedMate_boundary k hk
      ((2, b) : RadialBoundaryPort k)

theorem radialTileSlotRedSide_rowZero_laterBand
    (k : ℕ) (hk : 0 < k)
    (a : Fin (k - 1)) (b : Fin k) :
    radialTileSlotRedSide k hk
        (⟨a.val + 1, by have := a.isLt; omega⟩, (0, b)) =
      decide (b.val < k - 1) := by
  simpa [radialRedSiteNortheastSlot] using
    radialTileSlotRedSide_verticalNE k hk a b

theorem radialTileRedMate_rowZero_laterBand
    (k : ℕ) (hk : 0 < k)
    (a : Fin (k - 1)) (b : Fin k) :
    radialTileRedMate k hk
        (⟨a.val + 1, by have := a.isLt; omega⟩, (0, b)) =
      (⟨a.val, by have := a.isLt; omega⟩, (1, b)) := by
  simpa [radialRedSiteNortheastSlot,
    radialRedSiteSouthwestSlot] using
    radialTileRedMate_northeast k hk
      (Sum.inl (a, b) : RadialRedSite k)

theorem radialTileSlotRedSide_rowOne_nonfinalBand
    (k : ℕ) (hk : 0 < k)
    (a : Fin (k - 1)) (b : Fin k) :
    radialTileSlotRedSide k hk
        (⟨a.val, by have := a.isLt; omega⟩, (1, b)) =
      decide (b.val < k - 1) := by
  simpa [radialRedSiteSouthwestSlot] using
    radialTileSlotRedSide_verticalSW k hk a b

theorem radialTileRedMate_rowOne_nonfinalBand
    (k : ℕ) (hk : 0 < k)
    (a : Fin (k - 1)) (b : Fin k) :
    radialTileRedMate k hk
        (⟨a.val, by have := a.isLt; omega⟩, (1, b)) =
      (⟨a.val + 1, by have := a.isLt; omega⟩, (0, b)) := by
  simpa [radialRedSiteSouthwestSlot,
    radialRedSiteNortheastSlot] using
    radialTileRedMate_southwest k hk
      (Sum.inl (a, b) : RadialRedSite k)

theorem radialTileSlotRedSide_rowTwo_zero
    (k : ℕ) (hk : 0 < k) (a : Fin k) :
    radialTileSlotRedSide k hk (a, (2, ⟨0, hk⟩)) = true := by
  simpa [radialBoundaryPortSlot] using
    radialTileSlotRedSide_boundary k hk
      ((1, a) : RadialBoundaryPort k)

theorem radialTileRedMate_rowTwo_zero
    (k : ℕ) (hk : 0 < k) (a : Fin k) :
    radialTileRedMate k hk (a, (2, ⟨0, hk⟩)) =
      (a, (2, ⟨0, hk⟩)) := by
  simpa [radialBoundaryPortSlot] using
    radialTileRedMate_boundary k hk
      ((1, a) : RadialBoundaryPort k)

theorem radialTileSlotRedSide_rowTwo_positive
    (k : ℕ) (hk : 0 < k)
    (a : Fin k) (b : Fin (k - 1)) :
    radialTileSlotRedSide k hk
        (a, (2, ⟨b.val + 1, by have := b.isLt; omega⟩)) =
      false := by
  simpa [radialRedSiteSouthwestSlot] using
    radialTileSlotRedSide_horizontalSW k hk a b

theorem radialTileRedMate_rowTwo_positive
    (k : ℕ) (hk : 0 < k)
    (a : Fin k) (b : Fin (k - 1)) :
    radialTileRedMate k hk
        (a, (2, ⟨b.val + 1, by have := b.isLt; omega⟩)) =
      (a, (3, ⟨b.val + 1, by have := b.isLt; omega⟩)) := by
  simpa [radialRedSiteSouthwestSlot,
    radialRedSiteNortheastSlot] using
    radialTileRedMate_southwest k hk
      (Sum.inr (a, b) : RadialRedSite k)

theorem radialTileSlotRedSide_rowThree_positive
    (k : ℕ) (hk : 0 < k)
    (a : Fin k) (b : Fin (k - 1)) :
    radialTileSlotRedSide k hk
        (a, (3, ⟨b.val + 1, by have := b.isLt; omega⟩)) =
      false := by
  simpa [radialRedSiteNortheastSlot] using
    radialTileSlotRedSide_horizontalNE k hk a b

theorem radialTileRedMate_rowThree_positive
    (k : ℕ) (hk : 0 < k)
    (a : Fin k) (b : Fin (k - 1)) :
    radialTileRedMate k hk
        (a, (3, ⟨b.val + 1, by have := b.isLt; omega⟩)) =
      (a, (2, ⟨b.val + 1, by have := b.isLt; omega⟩)) := by
  simpa [radialRedSiteNortheastSlot,
    radialRedSiteSouthwestSlot] using
    radialTileRedMate_northeast k hk
      (Sum.inr (a, b) : RadialRedSite k)

theorem radialBoundaryPortSlot_rowOne_finalBand
    (k : ℕ) (hk : 0 < k) (b : Fin k) :
    radialBoundaryPortSlot hk
        ((0, ⟨k - b.val - 1, by have := b.isLt; omega⟩) :
          RadialBoundaryPort k) =
      (⟨k - 1, by omega⟩, (1, b)) := by
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · rfl
    · apply Fin.ext
      simp [radialBoundaryPortSlot]
      omega

theorem radialTileSlotRedSide_rowOne_finalBand
    (k : ℕ) (hk : 0 < k) (b : Fin k) :
    radialTileSlotRedSide k hk
        (⟨k - 1, by omega⟩, (1, b)) = true := by
  rw [← radialBoundaryPortSlot_rowOne_finalBand k hk b]
  exact radialTileSlotRedSide_boundary k hk _

theorem radialTileRedMate_rowOne_finalBand
    (k : ℕ) (hk : 0 < k) (b : Fin k) :
    radialTileRedMate k hk
        (⟨k - 1, by omega⟩, (1, b)) =
      (⟨k - 1, by omega⟩, (1, b)) := by
  rw [← radialBoundaryPortSlot_rowOne_finalBand k hk b]
  exact radialTileRedMate_boundary k hk _

theorem radialBoundaryPortSlot_rowThree_zero
    (k : ℕ) (hk : 0 < k) (a : Fin k) :
    radialBoundaryPortSlot hk
        ((3, ⟨k - a.val - 1, by have := a.isLt; omega⟩) :
          RadialBoundaryPort k) =
      (a, (3, ⟨0, hk⟩)) := by
  apply Prod.ext
  · apply Fin.ext
    simp [radialBoundaryPortSlot]
    omega
  · rfl

theorem radialTileSlotRedSide_rowThree_zero
    (k : ℕ) (hk : 0 < k) (a : Fin k) :
    radialTileSlotRedSide k hk
        (a, (3, ⟨0, hk⟩)) = true := by
  rw [← radialBoundaryPortSlot_rowThree_zero k hk a]
  exact radialTileSlotRedSide_boundary k hk _

theorem radialTileRedMate_rowThree_zero
    (k : ℕ) (hk : 0 < k) (a : Fin k) :
    radialTileRedMate k hk
        (a, (3, ⟨0, hk⟩)) =
      (a, (3, ⟨0, hk⟩)) := by
  rw [← radialBoundaryPortSlot_rowThree_zero k hk a]
  exact radialTileRedMate_boundary k hk _

end Undec.Core.Holant.Problem
