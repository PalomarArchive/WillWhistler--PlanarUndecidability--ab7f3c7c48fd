module

public import Undec.Core.Holant.Problem.PlanarPottsQFixedIncidence
public import Undec.Core.Holant.Problem.PlanarPottsDartExpansionSemantics
public import Undec.Core.Holant.Problem.PlanarPottsParallelScalarStep

/-!
# Exact q-state value of the fixed bipartite palette

The existing three-block numeric dart expansion is independent of
the spin count. The q-state copy tensors reduce its Holant sum to
one spin per map dart; right identity rows impose vertex rotation,
and right interaction rows supply exactly the Potts edge factors.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Problem
open scoped Classical BigOperators

set_option maxHeartbeats 1000000

private theorem qUniform_two_iff {q : ℕ} (a b : Fin q) :
    QUniform ![a, b] ↔ a = b := by
  constructor
  · intro h
    exact h 0 1
  · rintro rfl
    intro i j
    fin_cases i <;> fin_cases j <;> rfl

theorem rowValue_qRotationIdentity
    {K : Type} [CommSemiring K]
    (q : ℕ) (v : K) (input : PlanarPottsInput)
    (assignment : Fin (3 * input.val.dartCount) → Fin q)
    (dart : Fin input.val.dartCount) :
    rowValue (qFixedPalette q v).right assignment
      (rotationIdentityRow input.val dart) =
        if assignment (tailEdge input.val.dartCount dart) =
            assignment (headEdge input.val.dartCount dart)
        then 1 else 0 := by
  change rowValue [qInteractionSignature q v, qEqualitySignature q 2]
    assignment (rotationIdentityRow input.val dart) = _
  simp [rowValue, rotationIdentityRow, qEqualitySignature,
    List.get_eq_getElem]
  have htuple :
      (fun i : Fin 2 => assignment
        [tailEdge input.val.dartCount dart,
          headEdge input.val.dartCount dart][i.val]) =
        ![assignment (tailEdge input.val.dartCount dart),
          assignment (headEdge input.val.dartCount dart)] := by
    funext i
    fin_cases i <;> rfl
  rw [htuple, qUniform_two_iff]
  by_cases h : assignment (tailEdge input.val.dartCount dart) =
      assignment (headEdge input.val.dartCount dart) <;> simp [h]

theorem rowValue_qPairedInteraction
    {K : Type} [CommSemiring K]
    (q : ℕ) (v : K) (input : PlanarPottsInput)
    (assignment : Fin (3 * input.val.dartCount) → Fin q)
    (dart : Fin input.val.dartCount) :
    rowValue (qFixedPalette q v).right assignment
      (pairedInteractionRow input.val dart) =
        if assignment (interactionEdge input.val.dartCount dart) =
            assignment (interactionEdge input.val.dartCount
              (input.val.pairing dart))
        then 1 + v else 1 := by
  simp [rowValue, qFixedPalette, pairedInteractionRow,
    qInteractionSignature, List.get_eq_getElem]

theorem dartExpansion_qRightProduct
    {K : Type} [CommSemiring K]
    (q : ℕ) (v : K) (input : PlanarPottsInput)
    (assignment : Fin (3 * input.val.dartCount) → Fin q) :
    ((dartExpansionCode input).right.map
      (rowValue (qFixedPalette q v).right assignment)).prod =
      (∏ dart : Fin input.val.dartCount,
        if assignment (tailEdge input.val.dartCount dart) =
            assignment (headEdge input.val.dartCount dart)
        then (1 : K) else 0) *
      ((edgeRepresentatives input.val).map fun dart =>
        if assignment (interactionEdge input.val.dartCount dart) =
            assignment (interactionEdge input.val.dartCount
              (input.val.pairing dart))
        then 1 + v else 1).prod := by
  have hid :
      ((List.ofFn (rotationIdentityRow input.val)).map
        (rowValue (qFixedPalette q v).right assignment)).prod =
        ∏ dart : Fin input.val.dartCount,
          if assignment (tailEdge input.val.dartCount dart) =
              assignment (headEdge input.val.dartCount dart)
          then (1 : K) else 0 := by
    rw [List.map_ofFn, List.prod_ofFn]
    apply Finset.prod_congr rfl
    intro dart _
    exact rowValue_qRotationIdentity q v input assignment dart
  have hinteraction :
      (((edgeRepresentatives input.val).map
        (pairedInteractionRow input.val)).map
          (rowValue (qFixedPalette q v).right assignment)).prod =
      ((edgeRepresentatives input.val).map fun dart =>
        if assignment (interactionEdge input.val.dartCount dart) =
            assignment (interactionEdge input.val.dartCount
              (input.val.pairing dart))
        then 1 + v else 1).prod := by
    rw [List.map_map]
    congr 1
  change (((List.ofFn (rotationIdentityRow input.val)) ++
      (edgeRepresentatives input.val).map
        (pairedInteractionRow input.val)).map
      (rowValue (qFixedPalette q v).right assignment)).prod = _
  rw [List.map_append, List.prod_append, hid, hinteraction]

/-- The raw Holant value is the rotation-compatible q-state Potts
spin sum, with one interaction factor for every paired edge. -/
theorem holant_qDartExpansion_spinSum
    {K : Type} [CommSemiring K]
    (q : ℕ) (v : K) (input : PlanarPottsInput) :
    holant (qFixedPalette q v) (dartExpansionCode input) =
      ∑ colour : Fin input.val.dartCount → Fin q,
        (∏ dart : Fin input.val.dartCount,
          if colour dart =
              colour (input.val.rotationPermutation input.property.1 dart)
          then (1 : K) else 0) *
        ((edgeRepresentatives input.val).map fun dart =>
          if colour dart = colour (input.val.pairing dart)
          then 1 + v else 1).prod := by
  classical
  calc
    holant (qFixedPalette q v) (dartExpansionCode input) =
        ∑ spin : Fin (dartExpansionCode input).left.length → Fin q,
          ((dartExpansionCode input).right.map
            (rowValue (qFixedPalette q v).right
              (edgeColourOfVertices (dartExpansionCode input).left
                (dartExpansionCode_left_count_one input) spin))).prod :=
      holant_qFixedPalette_eq_leftSpinSum q v
        (dartExpansionCode input)
        (dartExpansionCode_qWellFormed q v input)
        (dartExpansionCode_left_nonempty input)
    _ = ∑ spin : Fin (dartExpansionCode input).left.length → Fin q,
          (∏ dart : Fin input.val.dartCount,
            if spinOnDarts input spin dart =
                spinOnDarts input spin
                  (input.val.rotationPermutation input.property.1 dart)
            then (1 : K) else 0) *
          ((edgeRepresentatives input.val).map fun dart =>
            if spinOnDarts input spin dart =
                spinOnDarts input spin (input.val.pairing dart)
            then 1 + v else 1).prod := by
      apply Finset.sum_congr rfl
      intro spin _
      let assignment : Fin (3 * input.val.dartCount) → Fin q :=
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
              then 1 + v else 1).prod :=
          dartExpansion_qRightProduct q v input assignment
        _ = _ := by
          congr 1
          · apply Finset.prod_congr rfl
            intro dart _
            have htail : assignment (tailEdge input.val.dartCount dart) =
                spinOnDarts input spin dart :=
              edgeColour_tail input spin dart
            have hhead : assignment (headEdge input.val.dartCount dart) =
                spinOnDarts input spin
                  (input.val.rotationPermutation input.property.1 dart) :=
              edgeColour_head input spin dart
            rw [htail, hhead]
          · congr 1
            apply List.map_congr_left
            intro dart _
            have hfirst :
                assignment (interactionEdge input.val.dartCount dart) =
                  spinOnDarts input spin dart :=
              edgeColour_interaction input spin dart
            have hsecond :
                assignment (interactionEdge input.val.dartCount
                  (input.val.pairing dart)) =
                  spinOnDarts input spin (input.val.pairing dart) :=
              edgeColour_interaction input spin (input.val.pairing dart)
            rw [hfirst, hsecond]
    _ = _ := by
      exact Equiv.sum_comp (dartSpinEquiv (q := q) input)
        (fun colour : Fin input.val.dartCount → Fin q =>
          (∏ dart : Fin input.val.dartCount,
            if colour dart =
                colour (input.val.rotationPermutation input.property.1 dart)
            then (1 : K) else 0) *
          ((edgeRepresentatives input.val).map fun dart =>
            if colour dart = colour (input.val.pairing dart)
            then 1 + v else 1).prod)

private theorem edgeRepresentatives_toFinset_q
    (input : PlanarPottsInput) :
    (edgeRepresentatives input.val).toFinset =
      planarPottsEdgeRepresentatives input.val := by
  ext dart
  simp [edgeRepresentatives, planarPottsEdgeRepresentatives]

/-- The concrete four-signature q-state palette evaluates exactly
to the fixed scalar Potts point on every public plane map. No scalar
normalization occurs, including on loops and parallel edges. -/
theorem holant_qDartExpansion_eq_point
    (K : Type) [CommRing K]
    (q : ℕ) (v : K) (input : PlanarPottsInput) :
    holant (qFixedPalette q v) (dartExpansionCode input) =
      planarPottsQPointValue K q v input := by
  classical
  rw [holant_qDartExpansion_spinSum,
    planarPottsQPointValue_eq_dartSpinSum]
  apply Finset.sum_congr rfl
  intro colour _
  by_cases hrotation :
      ∀ dart, colour (input.val.rotation dart) = colour dart
  · have hrotationProduct :
        (∏ dart : Fin input.val.dartCount,
          if colour dart =
              colour (input.val.rotationPermutation input.property.1 dart)
          then (1 : K) else 0) = 1 := by
      apply Finset.prod_eq_one
      intro dart _
      simp [hrotation dart]
    rw [hrotationProduct, one_mul, ite_eq_left hrotation]
    rw [← List.prod_toFinset _
      (edgeRepresentatives_nodup input.val)]
    rw [edgeRepresentatives_toFinset_q]
    apply Finset.prod_congr rfl
    intro dart _
    simp [pottsPointMatrix]
  · have hrotationZero :
        (∏ dart : Fin input.val.dartCount,
          if colour dart =
              colour (input.val.rotationPermutation input.property.1 dart)
          then (1 : K) else 0) = 0 := by
      push Not at hrotation
      obtain ⟨dart, hbad⟩ := hrotation
      apply Finset.prod_eq_zero (Finset.mem_univ dart)
      have hbad' : colour dart ≠
          colour (input.val.rotation dart) := hbad.symm
      simp [hbad']
    rw [hrotationZero, zero_mul, ite_eq_right hrotation]

/-- Value equation through any supplied exact q-state presentation
whose palette is the concrete four-signature Potts palette. -/
theorem qDartExpansionPlaneInput_value
    {q : ℕ} (P : Presentation q) (v : P.K)
    (hpalette : P.palette = qFixedPalette q v)
    (input : PlanarPottsInput) :
    holant P.palette
        (qDartExpansionPlaneInput P v hpalette input).val =
      planarPottsQPointValue P.K q v input := by
  rw [qDartExpansionPlaneInput_code, hpalette]
  exact holant_qDartExpansion_eq_point P.K q v input

end Undec.Core.Holant.Problem.Potts
