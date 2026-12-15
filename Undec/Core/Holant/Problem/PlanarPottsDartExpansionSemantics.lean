module

public import Undec.Core.Holant.Problem.PlanarPottsDartExpansionIncidence
public import Undec.Core.Holant.Core.UnitIncidenceColouring

/-!
# Semantics of the fixed-palette dart expansion

The trivalent left rows choose one spin per dart. Binary equality rows
enforce rotation invariance; paired-edge interaction rows impose the
Potts edge weight. This file identifies the resulting Holant with the
named proper-colouring count at weight `-1`.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Problem
open scoped Classical BigOperators

/-- Eliminate the left equality tensors of any nonempty code over the
fixed Potts palette. The right factors remain as actual row values. -/
theorem holant_fixedPalette_eq_leftSpinSum
    {K : Type} [CommSemiring K] (weight : K) (code : RawCode)
    (hcode : code.WellFormed (fixedPalette weight))
    (hnonempty : ∀ row : Fin code.left.length,
      0 < (code.left.get row).ports.length) :
    holant (fixedPalette weight) code =
      ∑ spin : Fin code.left.length → Fin 3,
        (code.right.map
          (rowValue (fixedPalette weight).right
            (edgeColourOfVertices code.left hcode.2.2.1 spin))).prod := by
  classical
  calc
    holant (fixedPalette weight) code =
        ∑ assignment : Fin code.edgeCount → Fin 3,
          if UniformOnRows code.left assignment then
            (code.right.map
              (rowValue (fixedPalette weight).right assignment)).prod
          else 0 := by
      unfold holant
      apply Finset.sum_congr rfl
      intro assignment _
      by_cases huniform : UniformOnRows code.left assignment
      · have hprod :
            (code.left.map
              (rowValue (fixedPalette weight).left assignment)).prod = 1 := by
          apply List.prod_eq_one
          intro value hvalue
          obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hvalue
          have hvalue := rowValue_equality [1, 3] assignment row
            (hcode.1 row hrow)
          have hr := ((allRowsUniform_iff code.left assignment).2 huniform)
            row hrow
          simpa [fixedPalette, hr] using hvalue
        rw [ite_eq_left huniform, hprod, one_mul]
      · have hbad : ∃ row ∈ code.left,
            ¬IsUniform (rowColours assignment row) := by
          by_contra h
          apply huniform
          exact (allRowsUniform_iff code.left assignment).1 (by
            intro row hrow
            by_contra hnon
            exact h ⟨row, hrow, hnon⟩)
        obtain ⟨row, hrow, hnot⟩ := hbad
        have hprod :
            (code.left.map
              (rowValue (fixedPalette weight).left assignment)).prod = 0 := by
          apply List.prod_eq_zero
          apply List.mem_map.mpr
          refine ⟨row, hrow, ?_⟩
          have hvalue := rowValue_equality [1, 3] assignment row
            (hcode.1 row hrow)
          simpa [fixedPalette, hnot] using hvalue
        rw [ite_eq_right huniform, hprod]
        simp
    _ = _ := sum_uniformOnRows_eq_sum_vertexColours
      code.left hcode.2.2.1 hnonempty
      (fun assignment =>
        (code.right.map
          (rowValue (fixedPalette weight).right assignment)).prod)

/-- Locate a dart's trivalent left row in the expansion. -/
noncomputable def dartRowIndex (input : PlanarPottsInput)
    (dart : Fin input.val.dartCount) :
    Fin (dartExpansionCode input).left.length :=
  Fin.cast (dartExpansionCode_left_length input).symm dart

@[simp] theorem get_dartRowIndex (input : PlanarPottsInput)
    (dart : Fin input.val.dartCount) :
    (dartExpansionCode input).left.get (dartRowIndex input dart) =
      dartLeftRow input dart := by
  simp only [dartExpansionCode, List.get_ofFn, dartRowIndex]
  congr 1

/-- Regard a left-row spin assignment as a function on map darts. -/
noncomputable def spinOnDarts {q : ℕ} (input : PlanarPottsInput)
    (spin : Fin (dartExpansionCode input).left.length → Fin q) :
    Fin input.val.dartCount → Fin q :=
  fun dart => spin (dartRowIndex input dart)

theorem edgeColour_tail {q : ℕ} (input : PlanarPottsInput)
    (spin : Fin (dartExpansionCode input).left.length → Fin q)
    (dart : Fin input.val.dartCount) :
    edgeColourOfVertices (dartExpansionCode input).left
        (dartExpansionCode_left_count_one input) spin
        (tailEdge input.val.dartCount dart) =
      spinOnDarts input spin dart := by
  have hbound : 0 < ((dartExpansionCode input).left.get
      (dartRowIndex input dart)).ports.length := by
    rw [get_dartRowIndex]
    change 0 < 3
    omega
  let port : Fin ((dartExpansionCode input).left.get
      (dartRowIndex input dart)).ports.length := ⟨0, hbound⟩
  have h := edgeColourOfVertices_at_port
    (dartExpansionCode input).left
    (dartExpansionCode_left_count_one input) spin
    (dartRowIndex input dart)
    port
  have hport : ((dartExpansionCode input).left.get
      (dartRowIndex input dart)).ports.get port =
      tailEdge input.val.dartCount dart := by
    simp [port, dartExpansionCode, dartRowIndex, dartLeftRow]
    congr 1
  rw [hport] at h
  exact h

theorem edgeColour_interaction {q : ℕ} (input : PlanarPottsInput)
    (spin : Fin (dartExpansionCode input).left.length → Fin q)
    (dart : Fin input.val.dartCount) :
    edgeColourOfVertices (dartExpansionCode input).left
        (dartExpansionCode_left_count_one input) spin
        (interactionEdge input.val.dartCount dart) =
      spinOnDarts input spin dart := by
  have hbound : 1 < ((dartExpansionCode input).left.get
      (dartRowIndex input dart)).ports.length := by
    rw [get_dartRowIndex]
    change 1 < 3
    omega
  let port : Fin ((dartExpansionCode input).left.get
      (dartRowIndex input dart)).ports.length := ⟨1, hbound⟩
  have h := edgeColourOfVertices_at_port
    (dartExpansionCode input).left
    (dartExpansionCode_left_count_one input) spin
    (dartRowIndex input dart)
    port
  have hport : ((dartExpansionCode input).left.get
      (dartRowIndex input dart)).ports.get port =
      interactionEdge input.val.dartCount dart := by
    simp [port, dartExpansionCode, dartRowIndex, dartLeftRow]
    congr 1
  rw [hport] at h
  exact h

theorem edgeColour_head {q : ℕ} (input : PlanarPottsInput)
    (spin : Fin (dartExpansionCode input).left.length → Fin q)
    (dart : Fin input.val.dartCount) :
    edgeColourOfVertices (dartExpansionCode input).left
        (dartExpansionCode_left_count_one input) spin
        (headEdge input.val.dartCount dart) =
      spinOnDarts input spin
        (input.val.rotationPermutation input.property.1 dart) := by
  let rotation := input.val.rotationPermutation input.property.1
  have hbound : 2 < ((dartExpansionCode input).left.get
      (dartRowIndex input (rotation dart))).ports.length := by
    rw [get_dartRowIndex]
    change 2 < 3
    omega
  let port : Fin ((dartExpansionCode input).left.get
      (dartRowIndex input (rotation dart))).ports.length := ⟨2, hbound⟩
  have h := edgeColourOfVertices_at_port
    (dartExpansionCode input).left
    (dartExpansionCode_left_count_one input) spin
    (dartRowIndex input (rotation dart))
    port
  have hport : ((dartExpansionCode input).left.get
      (dartRowIndex input (rotation dart))).ports.get port =
      headEdge input.val.dartCount dart := by
    apply Fin.ext
    simp [port, dartExpansionCode, dartRowIndex, dartLeftRow,
      headEdge, rotation]
    convert congrArg Fin.val
      (Equiv.symm_apply_apply
        (input.val.rotationPermutation input.property.1) dart) using 1
    congr 1
  rw [hport] at h
  exact h

theorem rowValue_rotationIdentity
    {K : Type} [CommSemiring K] (weight : K)
    (input : PlanarPottsInput)
    (assignment : Fin (3 * input.val.dartCount) → Fin 3)
    (dart : Fin input.val.dartCount) :
    rowValue (fixedPalette weight).right assignment
        (rotationIdentityRow input.val dart) =
      if assignment (tailEdge input.val.dartCount dart) =
          assignment (headEdge input.val.dartCount dart) then 1 else 0 := by
  change rowValue [interactionSignature weight, equalitySignature 2]
      assignment (rotationIdentityRow input.val dart) = _
  simp [rowValue, rotationIdentityRow, equalitySignature,
    List.get_eq_getElem]
  have htuple :
      (fun i : Fin 2 => assignment
        [tailEdge input.val.dartCount dart,
          headEdge input.val.dartCount dart][i.val]) =
      ![assignment (tailEdge input.val.dartCount dart),
        assignment (headEdge input.val.dartCount dart)] := by
    funext i
    fin_cases i <;> rfl
  rw [htuple, isUniform_two_iff]
  by_cases h : assignment (tailEdge input.val.dartCount dart) =
      assignment (headEdge input.val.dartCount dart) <;> simp [h]

theorem rowValue_pairedInteraction
    {K : Type} [CommSemiring K] (weight : K)
    (input : PlanarPottsInput)
    (assignment : Fin (3 * input.val.dartCount) → Fin 3)
    (dart : Fin input.val.dartCount) :
    rowValue (fixedPalette weight).right assignment
        (pairedInteractionRow input.val dart) =
      if assignment (interactionEdge input.val.dartCount dart) =
          assignment (interactionEdge input.val.dartCount
            (input.val.pairing dart)) then 1 + weight else 1 := by
  simp [rowValue, fixedPalette, pairedInteractionRow,
    interactionSignature, List.get_eq_getElem]

/-- The right product splits into rotation identities and one
interaction per paired map edge. -/
theorem dartExpansion_rightProduct
    {K : Type} [CommSemiring K] (weight : K)
    (input : PlanarPottsInput)
    (assignment : Fin (3 * input.val.dartCount) → Fin 3) :
    ((dartExpansionCode input).right.map
      (rowValue (fixedPalette weight).right assignment)).prod =
      (∏ dart : Fin input.val.dartCount,
        if assignment (tailEdge input.val.dartCount dart) =
            assignment (headEdge input.val.dartCount dart)
        then (1 : K) else 0) *
      ((edgeRepresentatives input.val).map fun dart =>
        if assignment (interactionEdge input.val.dartCount dart) =
            assignment (interactionEdge input.val.dartCount
              (input.val.pairing dart))
        then 1 + weight else 1).prod := by
  have hid :
      ((List.ofFn (rotationIdentityRow input.val)).map
        (rowValue (fixedPalette weight).right assignment)).prod =
        ∏ dart : Fin input.val.dartCount,
          if assignment (tailEdge input.val.dartCount dart) =
              assignment (headEdge input.val.dartCount dart)
          then (1 : K) else 0 := by
    rw [List.map_ofFn, List.prod_ofFn]
    apply Finset.prod_congr rfl
    intro dart _
    exact rowValue_rotationIdentity weight input assignment dart
  have hinteraction :
      (((edgeRepresentatives input.val).map
        (pairedInteractionRow input.val)).map
        (rowValue (fixedPalette weight).right assignment)).prod =
      ((edgeRepresentatives input.val).map fun dart =>
        if assignment (interactionEdge input.val.dartCount dart) =
            assignment (interactionEdge input.val.dartCount
              (input.val.pairing dart))
        then 1 + weight else 1).prod := by
    rw [List.map_map]
    congr 1
  change (((List.ofFn (rotationIdentityRow input.val)) ++
      (edgeRepresentatives input.val).map
        (pairedInteractionRow input.val)).map
      (rowValue (fixedPalette weight).right assignment)).prod = _
  rw [List.map_append, List.prod_append, hid, hinteraction]

theorem dartExpansion_rightProduct_onSpin
    {K : Type} [CommSemiring K] (weight : K)
    (input : PlanarPottsInput)
    (spin : Fin (dartExpansionCode input).left.length → Fin 3) :
    ((dartExpansionCode input).right.map
      (rowValue (fixedPalette weight).right
        (edgeColourOfVertices (dartExpansionCode input).left
          (dartExpansionCode_left_count_one input) spin))).prod =
      (∏ dart : Fin input.val.dartCount,
        if spinOnDarts input spin dart =
            spinOnDarts input spin
              (input.val.rotationPermutation input.property.1 dart)
        then (1 : K) else 0) *
      ((edgeRepresentatives input.val).map fun dart =>
        if spinOnDarts input spin dart =
            spinOnDarts input spin (input.val.pairing dart)
        then 1 + weight else 1).prod := by
  let assignment : Fin (3 * input.val.dartCount) → Fin 3 :=
    edgeColourOfVertices (dartExpansionCode input).left
      (dartExpansionCode_left_count_one input) spin
  calc
    _ = (∏ dart : Fin input.val.dartCount,
          if assignment (tailEdge input.val.dartCount dart) =
              assignment (headEdge input.val.dartCount dart)
          then (1 : K) else 0) *
        ((edgeRepresentatives input.val).map fun dart =>
          if assignment (interactionEdge input.val.dartCount dart) =
              assignment (interactionEdge input.val.dartCount
                (input.val.pairing dart))
          then 1 + weight else 1).prod :=
      dartExpansion_rightProduct weight input assignment
    _ = _ := by
      congr 1
      · apply Finset.prod_congr rfl
        intro dart _
        have htail : assignment (tailEdge input.val.dartCount dart) =
            spinOnDarts input spin dart := edgeColour_tail input spin dart
        have hhead : assignment (headEdge input.val.dartCount dart) =
            spinOnDarts input spin
              (input.val.rotationPermutation input.property.1 dart) :=
          edgeColour_head input spin dart
        rw [htail, hhead]
      · congr 1
        apply List.map_congr_left
        intro dart _
        have hfirst : assignment
            (interactionEdge input.val.dartCount dart) =
            spinOnDarts input spin dart :=
          edgeColour_interaction input spin dart
        have hsecond : assignment
            (interactionEdge input.val.dartCount
              (input.val.pairing dart)) =
            spinOnDarts input spin (input.val.pairing dart) :=
          edgeColour_interaction input spin (input.val.pairing dart)
        rw [hfirst, hsecond]

/-- The left rows are indexed by darts, so their spin functions are
canonically the map's dart-colouring functions. -/
noncomputable def dartSpinEquiv {q : ℕ} (input : PlanarPottsInput) :
    (Fin (dartExpansionCode input).left.length → Fin q) ≃
      (Fin input.val.dartCount → Fin q) where
  toFun := spinOnDarts input
  invFun colour := fun row =>
    colour (Fin.cast (dartExpansionCode_left_length input) row)
  left_inv spin := by
    funext row
    exact congrArg spin (Fin.ext rfl)
  right_inv colour := by
    funext dart
    exact congrArg colour (Fin.ext rfl)

theorem holant_dartExpansion_spinSum
    {K : Type} [CommSemiring K] (weight : K)
    (input : PlanarPottsInput) :
    holant (fixedPalette weight) (dartExpansionCode input) =
      ∑ colour : Fin input.val.dartCount → Fin 3,
        (∏ dart : Fin input.val.dartCount,
          if colour dart =
              colour (input.val.rotationPermutation input.property.1 dart)
          then (1 : K) else 0) *
        ((edgeRepresentatives input.val).map fun dart =>
          if colour dart = colour (input.val.pairing dart)
          then 1 + weight else 1).prod := by
  classical
  calc
    holant (fixedPalette weight) (dartExpansionCode input) =
        ∑ spin : Fin (dartExpansionCode input).left.length → Fin 3,
          ((dartExpansionCode input).right.map
            (rowValue (fixedPalette weight).right
              (edgeColourOfVertices (dartExpansionCode input).left
                (dartExpansionCode_left_count_one input) spin))).prod :=
      holant_fixedPalette_eq_leftSpinSum weight
        (dartExpansionCode input)
        (dartExpansionCode_wellFormed weight input)
        (dartExpansionCode_left_nonempty input)
    _ = ∑ spin : Fin (dartExpansionCode input).left.length → Fin 3,
          (∏ dart : Fin input.val.dartCount,
            if spinOnDarts input spin dart =
                spinOnDarts input spin
                  (input.val.rotationPermutation input.property.1 dart)
            then (1 : K) else 0) *
          ((edgeRepresentatives input.val).map fun dart =>
            if spinOnDarts input spin dart =
                spinOnDarts input spin (input.val.pairing dart)
            then 1 + weight else 1).prod := by
      apply Finset.sum_congr rfl
      intro spin _
      exact dartExpansion_rightProduct_onSpin weight input spin
    _ = _ := by
      exact Equiv.sum_comp (dartSpinEquiv input)
        (fun colour : Fin input.val.dartCount → Fin 3 =>
          (∏ dart : Fin input.val.dartCount,
            if colour dart =
                colour (input.val.rotationPermutation input.property.1 dart)
            then (1 : K) else 0) *
          ((edgeRepresentatives input.val).map fun dart =>
            if colour dart = colour (input.val.pairing dart)
            then 1 + weight else 1).prod)

private theorem edgeRepresentatives_proper_iff
    (input : PlanarPottsInput)
    (colour : Fin input.val.dartCount → Fin 3) :
    (∀ dart ∈ edgeRepresentatives input.val,
        colour dart ≠ colour (input.val.pairing dart)) ↔
      ∀ dart, colour (input.val.pairing dart) ≠ colour dart := by
  constructor
  · intro hrep dart
    rcases dart_or_pair_mem_edgeRepresentatives input dart with
      hfirst | hsecond
    · exact (hrep dart hfirst).symm
    · simpa only [input.property.1.2.1 dart] using
        hrep (input.val.pairing dart) hsecond
  · intro hall dart _
    exact (hall dart).symm

private theorem representative_prod_boole
    (input : PlanarPottsInput)
    (colour : Fin input.val.dartCount → Fin 3) :
    ((edgeRepresentatives input.val).map fun dart =>
      if colour dart ≠ colour (input.val.pairing dart)
      then (1 : ℤ) else 0).prod =
    if ∀ dart ∈ edgeRepresentatives input.val,
        colour dart ≠ colour (input.val.pairing dart)
    then 1 else 0 := by
  classical
  by_cases hall : ∀ dart ∈ edgeRepresentatives input.val,
      colour dart ≠ colour (input.val.pairing dart)
  · have hprod :
        ((edgeRepresentatives input.val).map fun dart =>
          if colour dart ≠ colour (input.val.pairing dart)
          then (1 : ℤ) else 0).prod = 1 := by
      apply List.prod_eq_one
      intro value hvalue
      obtain ⟨dart, hmem, rfl⟩ := List.mem_map.mp hvalue
      simp [hall dart hmem]
    calc
      _ = (1 : ℤ) := hprod
      _ = _ := (ite_eq_left hall).symm
  · have hwitness : ∃ dart ∈ edgeRepresentatives input.val,
        colour dart = colour (input.val.pairing dart) := by
      push Not at hall
      exact hall
    obtain ⟨dart, hmem, heq⟩ := hwitness
    have hzero : (0 : ℤ) ∈
        (edgeRepresentatives input.val).map (fun dart =>
          if colour dart ≠ colour (input.val.pairing dart)
          then (1 : ℤ) else 0) := by
      apply List.mem_map.mpr
      exact ⟨dart, hmem, by simp [heq]⟩
    have hnot : ¬∀ dart ∈ edgeRepresentatives input.val,
        colour dart ≠ colour (input.val.pairing dart) := by
      intro h
      exact (h dart hmem) heq
    calc
      _ = (0 : ℤ) := List.prod_eq_zero hzero
      _ = _ := (ite_eq_right hnot).symm

/-- At weight `-1`, the fixed-palette dart expansion counts exactly
the proper three-colourings of the named plane map. -/
theorem holant_dartExpansion_neg_one
    (input : PlanarPottsInput) :
    holant (fixedPalette (-1 : ℤ)) (dartExpansionCode input) =
      (planarThreeColouringCount input : ℤ) := by
  classical
  rw [holant_dartExpansion_spinSum]
  unfold planarThreeColouringCount
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro colour _
  have hrotation :
      (∏ dart : Fin input.val.dartCount,
        if colour dart =
            colour (input.val.rotationPermutation input.property.1 dart)
        then (1 : ℤ) else 0) =
      if ∀ dart, colour
          (input.val.rotationPermutation input.property.1 dart) =
          colour dart then 1 else 0 := by
    rw [Finset.prod_boole]
    simp only [Finset.mem_univ, true_implies]
    have hiff :
        (∀ dart, colour dart =
          colour (input.val.rotationPermutation input.property.1 dart)) ↔
        (∀ dart, colour
          (input.val.rotationPermutation input.property.1 dart) =
          colour dart) := by
      constructor <;> intro h dart <;> exact (h dart).symm
    by_cases h : ∀ dart, colour dart =
        colour (input.val.rotationPermutation input.property.1 dart)
    · calc
        _ = (1 : ℤ) := ite_eq_left h
        _ = _ := (ite_eq_left (hiff.mp h)).symm
    · have hreverse : ¬∀ dart, colour
          (input.val.rotationPermutation input.property.1 dart) =
          colour dart := fun hrev => h (hiff.mpr hrev)
      calc
        _ = (0 : ℤ) := ite_eq_right h
        _ = _ := (ite_eq_right hreverse).symm
  have hinteraction :
      ((edgeRepresentatives input.val).map fun dart =>
        if colour dart = colour (input.val.pairing dart)
        then (1 : ℤ) + (-1) else 1).prod =
      if ∀ dart, colour (input.val.pairing dart) ≠ colour dart
      then (1 : ℤ) else 0 := by
    have hreplace :
        ((edgeRepresentatives input.val).map fun dart =>
          if colour dart = colour (input.val.pairing dart)
          then (1 : ℤ) + (-1) else 1).prod =
        ((edgeRepresentatives input.val).map fun dart =>
          if colour dart ≠ colour (input.val.pairing dart)
          then (1 : ℤ) else 0).prod := by
      congr 1
      apply List.map_congr_left
      intro dart _
      by_cases h : colour dart = colour (input.val.pairing dart) <;>
        simp [h]
    rw [hreplace]
    calc
      _ = if ∀ dart ∈ edgeRepresentatives input.val,
            colour dart ≠ colour (input.val.pairing dart)
          then (1 : ℤ) else 0 :=
        representative_prod_boole input colour
      _ = _ := by
        have hiff := edgeRepresentatives_proper_iff input colour
        by_cases h : ∀ dart ∈ edgeRepresentatives input.val,
            colour dart ≠ colour (input.val.pairing dart)
        · calc
            _ = (1 : ℤ) := ite_eq_left h
            _ = _ := (ite_eq_left (hiff.mp h)).symm
        · have hreverse : ¬∀ dart,
              colour (input.val.pairing dart) ≠ colour dart :=
            fun hrev => h (hiff.mpr hrev)
          calc
            _ = (0 : ℤ) := ite_eq_right h
            _ = _ := (ite_eq_right hreverse).symm
  rw [hrotation, hinteraction]
  unfold ProperThreeColouring
  by_cases hrot : ∀ dart, colour (input.val.rotation dart) = colour dart
  · by_cases hedge : ∀ dart, colour (input.val.pairing dart) ≠ colour dart
    · simp [hrot, hedge]
    · simp [hrot, hedge]
  · by_cases hedge : ∀ dart, colour (input.val.pairing dart) ≠ colour dart
    · simp [hrot, hedge]
    · simp [hrot, hedge]

end Undec.Core.Holant.Problem.Potts
