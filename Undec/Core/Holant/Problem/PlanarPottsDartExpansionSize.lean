module

public import Undec.Core.Holant.Problem.PlanarPottsDartExpansionTarget
public import Undec.Core.Holant.Statement.RawCodeSizeUpper

/-!
# Output size of the fixed-palette Potts expansion

The official plane-input encoding grows quadratically in the source dart
count. This gives the query-length bound needed by the named anchor once
the table-to-row transformation is implemented as a TM2 program.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts

open Undec.Core.Holant.Statement

private theorem dartExpansion_left_label_le_one
    (input : PlanarPottsInput) :
    ∀ row ∈ (dartExpansionCode input).left,
      row.label ≤ 1 := by
  intro row hrow
  change row ∈ List.ofFn (dartLeftRow input) at hrow
  obtain ⟨dart, rfl⟩ := List.mem_ofFn.mp hrow
  rfl

private theorem dartExpansion_right_label_le_one
    (input : PlanarPottsInput) :
    ∀ row ∈ (dartExpansionCode input).right,
      row.label ≤ 1 := by
  intro row hrow
  change row ∈ List.ofFn (rotationIdentityRow input.val) ++
    (edgeRepresentatives input.val).map
      (pairedInteractionRow input.val) at hrow
  rcases List.mem_append.mp hrow with hidentity | hinteraction
  · obtain ⟨dart, rfl⟩ := List.mem_ofFn.mp hidentity
    rfl
  · obtain ⟨dart, _, rfl⟩ := List.mem_map.mp hinteraction
    simp [pairedInteractionRow]

/-- The target word has an explicit quadratic bound in the source dart
count, including every row, port, and self-delimiting integer. -/
theorem encode_dartExpansionPlaneInput_length_le_dartCount
    (input : PlanarPottsInput) :
    (encodePlaneInput rationalPottsPresentation
        (dartExpansionPlaneInput input)).length ≤
      18 * (input.val.dartCount + 1) ^ 2 := by
  let code := dartExpansionCode input
  let n := input.val.dartCount
  let r := (edgeRepresentatives input.val).length
  have hleftPorts : (sidePorts code.left).length = 3 * n := by
    simpa [code, n, dartExpansionCode] using
      sidePorts_length_of_count_one code.left
        (dartExpansionCode_left_count_one input)
  have hrightPorts : (sidePorts code.right).length = 3 * n := by
    simpa [code, n, dartExpansionCode] using
      sidePorts_length_of_count_one code.right
        (dartExpansionCode_right_count_one input)
  have htwice : 2 * r = n := by
    exact edgeRepresentatives_twice_length input
  have hsize :=
    encodeRawCode_length_le_structure code 1
      (dartExpansion_left_label_le_one input)
      (dartExpansion_right_label_le_one input)
  have hrowsLeft : code.left.length = n := by
    exact dartExpansionCode_left_length input
  have hrowsRight : code.right.length = n + r := by
    exact dartExpansionCode_right_length input
  have hedges : code.edgeCount = 3 * n := rfl
  change (encodeRawCode code).length ≤ 18 * (n + 1) ^ 2
  simp only [hedges, hrowsLeft, hrowsRight,
    hleftPorts, hrightPorts] at hsize
  nlinarith

/-- The same bound measured against the public encoded Potts map word. -/
theorem encode_dartExpansionPlaneInput_length_le_source
    (input : PlanarPottsInput) :
    (encodePlaneInput rationalPottsPresentation
        (dartExpansionPlaneInput input)).length ≤
      18 * ((encodePlanarPottsInput input).length + 1) ^ 2 := by
  have hsize :=
    encode_dartExpansionPlaneInput_length_le_dartCount input
  have hsource := dartCount_le_encodePlanarPottsInput_length input
  nlinarith

end Undec.Core.Holant.Problem.Potts
