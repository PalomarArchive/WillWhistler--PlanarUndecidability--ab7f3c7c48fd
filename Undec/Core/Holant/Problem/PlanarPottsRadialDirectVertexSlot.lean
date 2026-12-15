module

public import Undec.Core.Holant.Problem.PlanarPottsRadialDirectBlueSlot
public import Undec.Core.Holant.Problem.PlanarPottsRadialArithmeticMapCode
public import Mathlib.Tactic

/-!
# Direct arithmetic vertex and slot numbers for the radial tile

The arithmetic full-tile map numbers boundary ports first, then the two
ends of each horizontal and vertical red site. These formulas convert
that number to the three-coordinate blue slot number and back.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

/-- Direct conversion from a numbered blue vertex to its numbered blue
slot. The formula is defined on all naturals; its certified use is for
vertices of the full tile. -/
def radialVertexToSlotNumber (k vertex : ℕ) : ℕ :=
  if vertex < 4 * k then
    let side := vertex / k
    let index := vertex % k
    if side = 0 then
      radialBlueSlotNumber k (k - 1) 1 (k - 1 - index)
    else if side = 1 then
      radialBlueSlotNumber k index 2 0
    else if side = 2 then
      radialBlueSlotNumber k 0 0 index
    else
      radialBlueSlotNumber k (k - 1 - index) 3 0
  else
    let site := (vertex - 4 * k) / 2
    let half := (vertex - 4 * k) % 2
    if site < (k - 1) * k then
      let first := site / k
      let second := site % k
      if half = 0 then
        radialBlueSlotNumber k (first + 1) 0 second
      else
        radialBlueSlotNumber k first 1 second
    else
      let vertical := site - (k - 1) * k
      let first := vertical / (k - 1)
      let second := vertical % (k - 1)
      if half = 0 then
        radialBlueSlotNumber k first 3 (second + 1)
      else
        radialBlueSlotNumber k first 2 (second + 1)

/-- Direct conversion from a numbered blue slot to its numbered blue
vertex. -/
def radialSlotToVertexNumber (k slot : ℕ) : ℕ :=
  let band := slot / (4 * k)
  let within := slot % (4 * k)
  let row := within / k
  let position := within % k
  let horizontal := (k - 1) * k
  if row = 0 then
    if band = 0 then 2 * k + position
    else 4 * k + 2 * ((band - 1) * k + position)
  else if row = 1 then
    if band + 1 = k then k - 1 - position
    else 4 * k + 2 * (band * k + position) + 1
  else if row = 2 then
    if position = 0 then k + band
    else 4 * k + 2 * (horizontal + band * (k - 1) +
      position - 1) + 1
  else
    if position = 0 then 3 * k + k - 1 - band
    else 4 * k + 2 * (horizontal + band * (k - 1) +
      position - 1)

private theorem vertexNumber_boundary (k : ℕ)
    (port : RadialBoundaryPort k) :
    (radialTileVertexNumberEquiv k (.inl port)).val =
      k * port.1.val + port.2.val := by
  simp [radialTileVertexNumberEquiv, finProdFinEquiv,
    finSumFinEquiv]
  omega

private theorem vertexNumber_horizontal (k : ℕ)
    (first : Fin (k - 1)) (second : Fin k) (half : Bool) :
    (radialTileVertexNumberEquiv k
      (.inr (.inl (first, second), half))).val =
      4 * k + 2 * (first.val * k + second.val) + half.toNat := by
  cases half <;>
    simp [radialTileVertexNumberEquiv, radialRedSiteNumberEquiv,
      finProdFinEquiv, finSumFinEquiv, finTwoEquiv] <;>
    ring

private theorem vertexNumber_vertical (k : ℕ)
    (first : Fin k) (second : Fin (k - 1)) (half : Bool) :
    (radialTileVertexNumberEquiv k
      (.inr (.inr (first, second), half))).val =
      4 * k + 2 * ((k - 1) * k + first.val * (k - 1) +
        second.val) + half.toNat := by
  cases half <;>
    simp [radialTileVertexNumberEquiv, radialRedSiteNumberEquiv,
      finProdFinEquiv, finSumFinEquiv, finTwoEquiv] <;>
    ring

private theorem quotient_remainder_of_mul_add
    (block quotient remainder : ℕ)
    (hblock : 0 < block) (hremainder : remainder < block) :
    (block * quotient + remainder) / block = quotient ∧
      (block * quotient + remainder) % block = remainder := by
  constructor
  · rw [Nat.mul_add_div hblock]
    simp [Nat.div_eq_of_lt hremainder]
  · rw [Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt hremainder

/-- The direct vertex-to-slot table agrees with the typed vertex
classifier at every blue vertex of the full tile. -/
theorem radialVertexToSlotNumber_typed
    (k : ℕ) (hk : 0 < k) (label : RadialTileVertexLabel k) :
    radialVertexToSlotNumber k
        (radialTileVertexNumberEquiv k label).val =
      (radialTileSlotIndexEquiv k
        (radialTileVertexLabelSlot hk label)).val := by
  rcases label with ⟨side, index⟩ | ⟨site, half⟩
  · rw [vertexNumber_boundary]
    have hdecode := quotient_remainder_of_mul_add
      k side.val index.val hk index.isLt
    have hside : side.val ≤ 3 := by omega
    have hsideMul : k * side.val ≤ 3 * k := by
      simpa [Nat.mul_comm] using Nat.mul_le_mul_left k hside
    have hboundary : k * side.val + index.val < 4 * k := by
      omega
    unfold radialVertexToSlotNumber
    rw [ite_eq_left hboundary]
    dsimp only
    rw [hdecode.1, hdecode.2]
    fin_cases side <;>
      simp [radialTileVertexLabelSlot, radialBoundaryPortSlot,
        radialTileSlotIndexEquiv_val, radialBlueSlotNumber] <;>
      omega
  · rcases site with ⟨first, second⟩ | ⟨first, second⟩
    · rw [vertexNumber_horizontal]
      let siteNumber := first.val * k + second.val
      have hsite : siteNumber < (k - 1) * k := by
        simpa [siteNumber, finProdFinEquiv,
          Nat.mul_comm, Nat.add_comm] using
          (finProdFinEquiv (first, second)).isLt
      have hhalf : half.toNat < 2 := by cases half <;> decide
      have hhalfDecode := quotient_remainder_of_mul_add
        2 siteNumber half.toNat (by omega) hhalf
      have hsiteDecode := quotient_remainder_of_mul_add
        k first.val second.val hk second.isLt
      simp only [Nat.mul_comm k first.val] at hsiteDecode
      have hnotBoundary :
          ¬(4 * k + 2 * siteNumber + half.toNat < 4 * k) := by
        omega
      have hsub :
          4 * k + 2 * siteNumber + half.toNat - 4 * k =
            2 * siteNumber + half.toNat := by omega
      unfold radialVertexToSlotNumber
      rw [ite_eq_right hnotBoundary]
      dsimp only
      rw [hsub, hhalfDecode.1, hhalfDecode.2,
        ite_eq_left hsite]
      dsimp [siteNumber]
      rw [hsiteDecode.1, hsiteDecode.2]
      cases half <;>
        simp [radialTileVertexLabelSlot,
          radialRedSiteNortheastSlot, radialRedSiteSouthwestSlot,
          radialTileSlotIndexEquiv_val, radialBlueSlotNumber]
    · rw [vertexNumber_vertical]
      let verticalNumber := first.val * (k - 1) + second.val
      let siteNumber :=
        (k - 1) * k + first.val * (k - 1) + second.val
      have hpositive : 0 < k - 1 := by
        have := second.isLt
        omega
      have hhalf : half.toNat < 2 := by cases half <;> decide
      have hhalfDecode := quotient_remainder_of_mul_add
        2 siteNumber half.toNat (by omega) hhalf
      have hverticalDecode := quotient_remainder_of_mul_add
        (k - 1) first.val second.val hpositive second.isLt
      simp only [Nat.mul_comm (k - 1) first.val] at hverticalDecode
      have hnotBoundary :
          ¬(4 * k + 2 * siteNumber + half.toNat < 4 * k) := by
        omega
      have hsub :
          4 * k + 2 * siteNumber + half.toNat - 4 * k =
            2 * siteNumber + half.toNat := by omega
      have hnotHorizontal : ¬siteNumber < (k - 1) * k := by
        dsimp [siteNumber]
        omega
      have hverticalSub :
          siteNumber - (k - 1) * k = verticalNumber := by
        dsimp [siteNumber]
        omega
      unfold radialVertexToSlotNumber
      rw [ite_eq_right hnotBoundary]
      dsimp only
      rw [hsub, hhalfDecode.1, hhalfDecode.2,
        ite_eq_right hnotHorizontal]
      rw [hverticalSub]
      dsimp [verticalNumber]
      rw [hverticalDecode.1, hverticalDecode.2]
      cases half <;>
        simp [radialTileVertexLabelSlot,
          radialRedSiteNortheastSlot, radialRedSiteSouthwestSlot,
          radialTileSlotIndexEquiv_val, radialBlueSlotNumber]

/-- The direct slot-to-vertex table agrees with the typed classifier
at every blue vertex of the full tile. -/
theorem radialSlotToVertexNumber_typed
    (k : ℕ) (hk : 0 < k) (label : RadialTileVertexLabel k) :
    radialSlotToVertexNumber k
        (radialTileSlotIndexEquiv k
          (radialTileVertexLabelSlot hk label)).val =
      (radialTileVertexNumberEquiv k label).val := by
  let slot := radialTileVertexLabelSlot hk label
  obtain ⟨hband, hrow, hposition⟩ :=
    radialTileSlotIndexEquiv_decode k hk slot
  change radialSlotToVertexNumber k
    (radialTileSlotIndexEquiv k slot).val = _
  unfold radialSlotToVertexNumber
  dsimp only
  rw [hband, hrow, hposition]
  rcases label with ⟨side, index⟩ | ⟨site, half⟩
  · rw [vertexNumber_boundary]
    fin_cases side <;>
      simp [slot, radialTileVertexLabelSlot,
        radialBoundaryPortSlot,
        show k - 1 + 1 = k by omega] <;>
      omega
  · rcases site with ⟨first, second⟩ | ⟨first, second⟩
    · rw [vertexNumber_horizontal]
      have hnonfinal : first.val + 1 < k := by
        have := first.isLt
        omega
      cases half <;>
        simp [slot, radialTileVertexLabelSlot,
          radialRedSiteNortheastSlot, radialRedSiteSouthwestSlot,
          show first.val + 1 ≠ k by omega]
    · rw [vertexNumber_vertical]
      cases half <;>
        simp [slot, radialTileVertexLabelSlot,
          radialRedSiteNortheastSlot, radialRedSiteSouthwestSlot]

/-- A valid arithmetic vertex number converts to a valid blue-slot
number, and conversely. -/
theorem radialVertexToSlotNumber_lt
    (k : ℕ) (hk : 0 < k)
    (vertex : Fin (RadialVertexDartCount k)) :
    radialVertexToSlotNumber k vertex.val < k * (4 * k) := by
  obtain ⟨label, rfl⟩ :=
    (radialTileVertexNumberEquiv k).surjective vertex
  rw [radialVertexToSlotNumber_typed k hk label]
  exact (radialTileSlotIndexEquiv k
    (radialTileVertexLabelSlot hk label)).isLt

theorem radialSlotToVertexNumber_lt
    (k : ℕ) (hk : 0 < k)
    (slot : Fin (k * (4 * k))) :
    radialSlotToVertexNumber k slot.val <
      RadialVertexDartCount k := by
  obtain ⟨typed, rfl⟩ :=
    (radialTileSlotIndexEquiv k).surjective slot
  let label := (radialTileVertexLabelEquiv k hk).symm typed
  have hlabel : radialTileVertexLabelSlot hk label = typed := by
    change (radialTileVertexLabelEquiv k hk) label = typed
    exact (radialTileVertexLabelEquiv k hk).apply_symm_apply typed
  rw [← hlabel, radialSlotToVertexNumber_typed k hk label]
  exact (radialTileVertexNumberEquiv k label).isLt

/-- The two arithmetic converters are inverse on valid vertex numbers. -/
theorem radialSlotToVertex_toSlot_number
    (k : ℕ) (hk : 0 < k)
    (vertex : Fin (RadialVertexDartCount k)) :
    radialSlotToVertexNumber k
      (radialVertexToSlotNumber k vertex.val) = vertex.val := by
  obtain ⟨label, rfl⟩ :=
    (radialTileVertexNumberEquiv k).surjective vertex
  rw [radialVertexToSlotNumber_typed k hk label,
    radialSlotToVertexNumber_typed k hk label]

/-- They are inverse on valid blue-slot numbers as well. -/
theorem radialVertexToSlot_toVertex_number
    (k : ℕ) (hk : 0 < k)
    (slot : Fin (k * (4 * k))) :
    radialVertexToSlotNumber k
      (radialSlotToVertexNumber k slot.val) = slot.val := by
  obtain ⟨typed, rfl⟩ :=
    (radialTileSlotIndexEquiv k).surjective slot
  let label := (radialTileVertexLabelEquiv k hk).symm typed
  have hlabel : radialTileVertexLabelSlot hk label = typed := by
    change (radialTileVertexLabelEquiv k hk) label = typed
    exact (radialTileVertexLabelEquiv k hk).apply_symm_apply typed
  calc
    radialVertexToSlotNumber k
        (radialSlotToVertexNumber k
          (radialTileSlotIndexEquiv k typed).val) =
      radialVertexToSlotNumber k
        (radialTileVertexNumberEquiv k label).val := by
          rw [← hlabel, radialSlotToVertexNumber_typed k hk label]
    _ = (radialTileSlotIndexEquiv k
          (radialTileVertexLabelSlot hk label)).val :=
      radialVertexToSlotNumber_typed k hk label
    _ = (radialTileSlotIndexEquiv k typed).val := by
      rw [hlabel]

/-- A computable numeric equivalence between full-tile blue vertices
and blue-cycle slots. -/
def radialVertexSlotNumberEquiv
    (k : ℕ) (hk : 0 < k) :
    Fin (RadialVertexDartCount k) ≃ Fin (k * (4 * k)) where
  toFun vertex :=
    ⟨radialVertexToSlotNumber k vertex.val,
      radialVertexToSlotNumber_lt k hk vertex⟩
  invFun slot :=
    ⟨radialSlotToVertexNumber k slot.val,
      radialSlotToVertexNumber_lt k hk slot⟩
  left_inv vertex := Fin.ext
    (radialSlotToVertex_toSlot_number k hk vertex)
  right_inv slot := Fin.ext
    (radialVertexToSlot_toVertex_number k hk slot)

/-- The direct numeric equivalence is the transported typed slot
classifier. -/
theorem radialVertexSlotNumberEquiv_eq_typed
    (k : ℕ) (hk : 0 < k) :
    radialVertexSlotNumberEquiv k hk =
      ((radialTileVertexNumberEquiv k).symm.trans
        (radialTileVertexLabelEquiv k hk)).trans
        (radialTileSlotIndexEquiv k) := by
  apply Equiv.ext
  intro vertex
  obtain ⟨label, rfl⟩ :=
    (radialTileVertexNumberEquiv k).surjective vertex
  apply Fin.ext
  simpa [radialVertexSlotNumberEquiv,
    radialTileVertexLabelEquiv] using
    radialVertexToSlotNumber_typed k hk label

end Undec.Core.Holant.Problem
