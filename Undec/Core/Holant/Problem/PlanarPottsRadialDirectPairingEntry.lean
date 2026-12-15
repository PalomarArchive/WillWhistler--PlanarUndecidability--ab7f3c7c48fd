module

public import Undec.Core.Holant.Problem.PlanarPottsRadialDirectVertexSlot
public import Undec.Core.Holant.Problem.PlanarPottsRadialRedLeafEntryCorrect
public import Mathlib.Tactic

/-!
# Direct numbered pairing entry for the complete radial tile

Blue darts use the direct vertex/slot conversion and blue permutation
tables. Red and leaf darts use the arithmetic red/leaf table. The
combined function is total on natural inputs and agrees with the
certified full-tile pairing on its valid dart range.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

/-- Complete numeric pairing entry of the full radial tile. -/
def radialPairingEntryNumber (k dart : ℕ) : ℕ :=
  let vertex := dart / 3
  let mode := dart % 3
  if vertex < 4 * k * k ∧ mode < 2 then
    let slot := radialVertexToSlotNumber k vertex
    let target :=
      if mode = 0 then radialBlueSlotNextNumber k slot
      else radialBlueSlotPrevNumber k slot
    3 * radialSlotToVertexNumber k target +
      (if mode = 0 then 1 else 0)
  else
    radialRedLeafEntryNumber k dart

private theorem vertexCount_eq_four_sq
    (k : ℕ) (hk : 0 < k) :
    RadialVertexDartCount k = 4 * k * k := by
  dsimp [RadialVertexDartCount, RadialRedSiteDartCount]
  have hsub : k - 1 + 1 = k := by omega
  nlinarith

private theorem dartNumber_main (k : ℕ)
    (label : RadialTileVertexLabel k) (mode : Fin 3) :
    (radialTileDartNumberEquiv k (.inl (label, mode))).val =
      3 * (radialTileVertexNumberEquiv k label).val + mode.val := by
  simp [radialTileDartNumberEquiv, finProdFinEquiv,
    finSumFinEquiv]
  ring

private theorem dartNumber_leaf (k : ℕ)
    (port : RadialBoundaryPort k) :
    (radialTileDartNumberEquiv k (.inr port)).val =
      3 * RadialVertexDartCount k +
        (finProdFinEquiv port).val := by
  simp [radialTileDartNumberEquiv, finProdFinEquiv,
    finSumFinEquiv]
  ring

private theorem nextLabel_slot
    (k : ℕ) (hk : 0 < k)
    (label : RadialTileVertexLabel k) :
    radialTileVertexLabelSlot hk
      (radialTileComputableBlueNextLabel k hk label) =
    radialTileFinalPerm k hk
      (radialTileVertexLabelSlot hk label) := by
  change (radialTileComputableVertexSlotEquiv k hk)
      (radialTileComputableBlueNextLabel k hk label) = _
  simp [radialTileComputableBlueNextLabel]
  rfl

private theorem prevLabel_slot
    (k : ℕ) (hk : 0 < k)
    (label : RadialTileVertexLabel k) :
    radialTileVertexLabelSlot hk
      ((radialTileComputableBlueNextLabel k hk).symm label) =
    (radialTileFinalPerm k hk).symm
      (radialTileVertexLabelSlot hk label) := by
  change (radialTileComputableVertexSlotEquiv k hk)
      ((radialTileComputableBlueNextLabel k hk).symm label) = _
  simp [radialTileComputableBlueNextLabel]
  rfl

/-- Blue successor on a numbered vertex is the certified typed
successor transported through the direct arithmetic slot maps. -/
theorem radialBlueNextVertexNumber_typed
    (k : ℕ) (hk : 0 < k)
    (label : RadialTileVertexLabel k) :
    radialSlotToVertexNumber k
      (radialBlueSlotNextNumber k
        (radialVertexToSlotNumber k
          (radialTileVertexNumberEquiv k label).val)) =
      (radialTileVertexNumberEquiv k
        (radialTileComputableBlueNextLabel k hk label)).val := by
  rw [radialVertexToSlotNumber_typed k hk label,
    radialBlueSlotNextNumber_typed k hk
      (radialTileVertexLabelSlot hk label),
    radialTileDirectBlueNext_eq_finalPerm k hk]
  rw [← nextLabel_slot k hk label]
  exact radialSlotToVertexNumber_typed k hk
    (radialTileComputableBlueNextLabel k hk label)

/-- Blue predecessor on a numbered vertex is the certified typed
inverse successor. -/
theorem radialBluePrevVertexNumber_typed
    (k : ℕ) (hk : 0 < k)
    (label : RadialTileVertexLabel k) :
    radialSlotToVertexNumber k
      (radialBlueSlotPrevNumber k
        (radialVertexToSlotNumber k
          (radialTileVertexNumberEquiv k label).val)) =
      (radialTileVertexNumberEquiv k
        ((radialTileComputableBlueNextLabel k hk).symm label)).val := by
  rw [radialVertexToSlotNumber_typed k hk label,
    radialBlueSlotPrevNumber_typed k hk
      (radialTileVertexLabelSlot hk label),
    radialTileDirectBluePrev_eq_finalPerm_symm k hk]
  rw [← prevLabel_slot k hk label]
  exact radialSlotToVertexNumber_typed k hk
    ((radialTileComputableBlueNextLabel k hk).symm label)

private theorem radialPairingEntryNumber_blueZero
    (k : ℕ) (hk : 0 < k)
    (label : RadialTileVertexLabel k) :
    radialPairingEntryNumber k
        (radialTileDartNumberEquiv k
          (.inl (label, 0))).val =
      (radialTileDartNumberEquiv k
        (.inl (radialTileComputableBlueNextLabel k hk label, 1))).val := by
  rw [dartNumber_main, dartNumber_main]
  have hvertex :
      (radialTileVertexNumberEquiv k label).val < 4 * k * k := by
    rw [← vertexCount_eq_four_sq k hk]
    exact (radialTileVertexNumberEquiv k label).isLt
  simp [radialPairingEntryNumber,
    show (3 * (radialTileVertexNumberEquiv k label).val) / 3 =
      (radialTileVertexNumberEquiv k label).val by omega,
    show (3 * (radialTileVertexNumberEquiv k label).val) % 3 = 0 by omega,
    hvertex, radialBlueNextVertexNumber_typed k hk label]

private theorem radialPairingEntryNumber_blueOne
    (k : ℕ) (hk : 0 < k)
    (label : RadialTileVertexLabel k) :
    radialPairingEntryNumber k
        (radialTileDartNumberEquiv k
          (.inl (label, 1))).val =
      (radialTileDartNumberEquiv k
        (.inl ((radialTileComputableBlueNextLabel k hk).symm label, 0))).val := by
  rw [dartNumber_main, dartNumber_main]
  have hvertex :
      (radialTileVertexNumberEquiv k label).val < 4 * k * k := by
    rw [← vertexCount_eq_four_sq k hk]
    exact (radialTileVertexNumberEquiv k label).isLt
  simp [radialPairingEntryNumber,
    show (3 * (radialTileVertexNumberEquiv k label).val + 1) / 3 =
      (radialTileVertexNumberEquiv k label).val by omega,
    show (3 * (radialTileVertexNumberEquiv k label).val + 1) % 3 = 1 by omega,
    hvertex, radialBluePrevVertexNumber_typed k hk label]

/-- The direct complete pairing entry agrees with the certified
arithmetic plane tile at every valid dart number. -/
theorem radialPairingEntryNumber_mapCode
    (k : ℕ) (hk : 0 < k)
    (dart : Fin (RadialTileDartCount k)) :
    radialPairingEntryNumber k dart.val =
      ((radialTileArithmeticMapCode k hk).pairing dart).val := by
  obtain ⟨typed, rfl⟩ :=
    (radialTileDartNumberEquiv k).surjective dart
  rcases typed with ⟨label, mode⟩ | port
  · fin_cases mode
    · simpa [radialTileArithmeticMapCode_pairing_encode,
        radialTileDartMate,
        radialTileComputableBlueNextLabel_eq] using
          radialPairingEntryNumber_blueZero k hk label
    · simpa [radialTileArithmeticMapCode_pairing_encode,
        radialTileDartMate,
        radialTileComputableBlueNextLabel_eq] using
          radialPairingEntryNumber_blueOne k hk label
    · have hred :
          radialPairingEntryNumber k
              (radialTileDartNumberEquiv k (.inl (label, 2))).val =
            radialRedLeafEntryNumber k
              (radialTileDartNumberEquiv k (.inl (label, 2))).val := by
        rw [dartNumber_main]
        have hdiv :
            (3 * (radialTileVertexNumberEquiv k label).val + 2) / 3 =
              (radialTileVertexNumberEquiv k label).val := by omega
        have hmod :
            (3 * (radialTileVertexNumberEquiv k label).val + 2) % 3 = 2 := by
          omega
        simp [radialPairingEntryNumber, hdiv, hmod]
      rcases label with boundary | ⟨site, side⟩
      · simpa [radialRedLeafEntryProgram_run] using
          hred.trans (radialRedLeafEntryProgram_boundary k hk boundary)
      · simpa [radialRedLeafEntryProgram_run] using
          hred.trans (radialRedLeafEntryProgram_internal k hk site side)
  · have hleaf :
        radialPairingEntryNumber k
            (radialTileDartNumberEquiv k (.inr port)).val =
          radialRedLeafEntryNumber k
            (radialTileDartNumberEquiv k (.inr port)).val := by
      rw [dartNumber_leaf, vertexCount_eq_four_sq k hk]
      have hnot :
          ¬((3 * (4 * k * k) + (finProdFinEquiv port).val) / 3 <
            4 * k * k) := by omega
      simp only [radialPairingEntryNumber, hnot, false_and, ite_false]
    simpa [radialRedLeafEntryProgram_run] using
      hleaf.trans (radialRedLeafEntryProgram_leaf k hk port)

/-- A pairing entry on the tile's valid dart range stays in that
range. -/
theorem radialPairingEntryNumber_lt
    (k : ℕ) (hk : 0 < k)
    (dart : Fin (RadialTileDartCount k)) :
    radialPairingEntryNumber k dart.val < RadialTileDartCount k := by
  rw [radialPairingEntryNumber_mapCode k hk dart]
  exact ((radialTileArithmeticMapCode k hk).pairing dart).isLt

end Undec.Core.Holant.Problem
