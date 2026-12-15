module

public import Undec.Core.Holant.Problem.PlanarPottsDartExpansionFace
public import Undec.Core.Holant.Source.DartExpansionComponents
public import Undec.Core.Holant.Bridge.ChallengeOrbit
public import Undec.Core.Holant.Bridge.ChallengeSystem
public import Undec.Core.Holant.Bridge.ChallengeClosedPairingUniform

/-!
# Numeric port map of the fixed-palette Potts expansion

The three incidence-label blocks are an explicit numbering of the
neutral trivalent flag system. The following isomorphism connects the
ordered-port RawCode to that system, allowing its face and component
counts to be transported without relying on a drawing.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Source
open Undec.Core.Holant.Bridge
open scoped Classical

/-- The three numeric edge blocks enumerate tail, interaction, and
head flags of every source dart. -/
def edgeBlockEquiv (n : ℕ) :
    DartExpansion.Flag n ≃ Fin (3 * n) :=
  ((Equiv.sumCongr (Equiv.refl (Fin n))
      ((Equiv.sumComm (Fin n) (Fin n)).trans
        (finSumFinEquiv : Fin n ⊕ Fin n ≃ Fin (n + n)))).trans
    (finSumFinEquiv : Fin n ⊕ Fin (n + n) ≃ Fin (n + (n + n)))).trans
      (finCongr (by omega))

@[simp] theorem edgeBlockEquiv_tail (n : ℕ) (dart : Fin n) :
    edgeBlockEquiv n (DartExpansion.tail dart) = tailEdge n dart := by
  apply Fin.ext
  simp [edgeBlockEquiv, DartExpansion.tail, tailEdge,
    finSumFinEquiv_apply_left]

@[simp] theorem edgeBlockEquiv_interaction
    (n : ℕ) (dart : Fin n) :
    edgeBlockEquiv n (DartExpansion.interaction dart) =
      interactionEdge n dart := by
  apply Fin.ext
  simp [edgeBlockEquiv, DartExpansion.interaction,
    interactionEdge, finSumFinEquiv_apply_right]
  omega

@[simp] theorem edgeBlockEquiv_head (n : ℕ) (dart : Fin n) :
    edgeBlockEquiv n (DartExpansion.head dart) =
      headEdge n dart := by
  apply Fin.ext
  simp [edgeBlockEquiv, DartExpansion.head, headEdge,
    finSumFinEquiv_apply_right]

/-- The paired map involution is the same function as the source table. -/
noncomputable def expandedPermutationSystem (input : PlanarPottsInput) :
    PermutationSystem (DartExpansion.Flag input.val.dartCount) :=
  DartExpansion.system
    (input.val.rotationPermutation input.property.1)
    (input.val.pairingPermutation input.property.1)
    input.property.1.2.1

/-- Numeric edge labels and the bipartite side bit number all expanded
flags on both sides. -/
noncomputable def expansionDartEquiv (input : PlanarPottsInput) :
    (DartExpansion.Flag input.val.dartCount ⊕
      DartExpansion.Flag input.val.dartCount) ≃
      Dart (dartExpansionCode input) :=
  (Equiv.sumCongr
      (edgeBlockEquiv input.val.dartCount)
      (edgeBlockEquiv input.val.dartCount)).trans
    ((Equiv.boolProdEquivSum
      (Fin (3 * input.val.dartCount))).symm.trans
        (Equiv.prodComm Bool
          (Fin (3 * input.val.dartCount))))

@[simp] theorem expansionDartEquiv_inl
    (input : PlanarPottsInput)
    (flag : DartExpansion.Flag input.val.dartCount) :
    expansionDartEquiv input (.inl flag) =
      (edgeBlockEquiv input.val.dartCount flag, false) := rfl

@[simp] theorem expansionDartEquiv_inr
    (input : PlanarPottsInput)
    (flag : DartExpansion.Flag input.val.dartCount) :
    expansionDartEquiv input (.inr flag) =
      (edgeBlockEquiv input.val.dartCount flag, true) := rfl

/-- The neutral bipartite subdivision of the trivalent expansion. -/
noncomputable def expansionBipartiteSystem
    (input : PlanarPottsInput) :
    PermutationSystem
      (DartExpansion.Flag input.val.dartCount ⊕
        DartExpansion.Flag input.val.dartCount) :=
  BipartiteDegreeTwo.system
    (Equiv.refl _)
    (expandedPermutationSystem input).left
    (expandedPermutationSystem input).right

noncomputable def expansionCodeSystem (input : PlanarPottsInput) :
    PermutationSystem (Dart (dartExpansionCode input)) where
  left := dartExpansionRotation input
  right := flipPerm (dartExpansionCode input)

theorem edgeBlockEquiv_leftRotation
    (input : PlanarPottsInput)
    (flag : DartExpansion.Flag input.val.dartCount) :
    dartExpansionRotation input
        (edgeBlockEquiv input.val.dartCount flag, false) =
      (edgeBlockEquiv input.val.dartCount
        ((expandedPermutationSystem input).left flag), false) := by
  rcases flag with dart | dart | dart
  · change dartExpansionRotation input
        (edgeBlockEquiv _ (DartExpansion.tail dart), false) =
      (edgeBlockEquiv _ (DartExpansion.interaction dart), false)
    rw [edgeBlockEquiv_tail, edgeBlockEquiv_interaction]
    exact dartExpansionRotation_tail_left input dart
  · change dartExpansionRotation input
        (edgeBlockEquiv _ (DartExpansion.interaction dart), false) =
      (edgeBlockEquiv _
        (DartExpansion.head
          ((input.val.rotationPermutation input.property.1).symm dart)),
        false)
    rw [edgeBlockEquiv_interaction, edgeBlockEquiv_head]
    exact dartExpansionRotation_interaction_left input dart
  · change dartExpansionRotation input
        (edgeBlockEquiv _ (DartExpansion.head dart), false) =
      (edgeBlockEquiv _
        (DartExpansion.tail
          (input.val.rotationPermutation input.property.1 dart)), false)
    rw [edgeBlockEquiv_head, edgeBlockEquiv_tail]
    exact dartExpansionRotation_head_left input dart

theorem edgeBlockEquiv_rightRotation
    (input : PlanarPottsInput)
    (flag : DartExpansion.Flag input.val.dartCount) :
    dartExpansionRotation input
        (edgeBlockEquiv input.val.dartCount flag, true) =
      (edgeBlockEquiv input.val.dartCount
        ((expandedPermutationSystem input).right flag), true) := by
  rcases flag with dart | dart | dart
  · change dartExpansionRotation input
        (edgeBlockEquiv _ (DartExpansion.tail dart), true) =
      (edgeBlockEquiv _ (DartExpansion.head dart), true)
    rw [edgeBlockEquiv_tail, edgeBlockEquiv_head]
    exact dartExpansionRotation_tail_right input dart
  · change dartExpansionRotation input
        (edgeBlockEquiv _ (DartExpansion.interaction dart), true) =
      (edgeBlockEquiv _
        (DartExpansion.interaction (input.val.pairing dart)), true)
    simp only [edgeBlockEquiv_interaction]
    exact dartExpansionRotation_interaction_right input dart
  · change dartExpansionRotation input
        (edgeBlockEquiv _ (DartExpansion.head dart), true) =
      (edgeBlockEquiv _ (DartExpansion.tail dart), true)
    rw [edgeBlockEquiv_head, edgeBlockEquiv_tail]
    exact dartExpansionRotation_head_right input dart

/-- The numeric ordered-port map is precisely the bipartite
subdivision of the neutral trivalent expansion. -/
noncomputable def expansionCodeIsomorphism
    (input : PlanarPottsInput) :
    PermutationSystem.Isomorphism
      (expansionBipartiteSystem input)
      (expansionCodeSystem input) where
  pointEquiv := expansionDartEquiv input
  left_commutes := by
    intro point
    cases point with
    | inl flag =>
        change (edgeBlockEquiv input.val.dartCount
          ((expandedPermutationSystem input).left flag), false) =
          dartExpansionRotation input
            (edgeBlockEquiv input.val.dartCount flag, false)
        exact (edgeBlockEquiv_leftRotation input flag).symm
    | inr flag =>
        change (edgeBlockEquiv input.val.dartCount
          ((expandedPermutationSystem input).right flag), true) =
          dartExpansionRotation input
            (edgeBlockEquiv input.val.dartCount flag, true)
        exact (edgeBlockEquiv_rightRotation input flag).symm
  right_commutes := by
    intro point
    cases point with
    | inl flag =>
        change expansionDartEquiv input (.inr flag) =
          flipPerm (dartExpansionCode input)
            (expansionDartEquiv input (.inl flag))
        rw [expansionDartEquiv_inr, expansionDartEquiv_inl]
        rfl
    | inr flag =>
        change expansionDartEquiv input (.inl flag) =
          flipPerm (dartExpansionCode input)
            (expansionDartEquiv input (.inr flag))
        rw [expansionDartEquiv_inl, expansionDartEquiv_inr]
        rfl

theorem dartExpansion_faceCount (input : PlanarPottsInput) :
    orbitCount (dartExpansionCode input) (dartExpansionFace input) =
      input.val.vertexCount + input.val.faceCount := by
  let rotation := input.val.rotationPermutation input.property.1
  let pairing := input.val.pairingPermutation input.property.1
  let expanded := expandedPermutationSystem input
  let bipartite := expansionBipartiteSystem input
  let coded := expansionCodeSystem input
  let iso := expansionCodeIsomorphism input
  have hface (point :
      DartExpansion.Flag input.val.dartCount ⊕
        DartExpansion.Flag input.val.dartCount) :
      iso.pointEquiv ((bipartite.left * bipartite.right) point) =
        (coded.left * coded.right) (iso.pointEquiv point) := by
    calc
      _ = iso.pointEquiv (bipartite.left (bipartite.right point)) := rfl
      _ = coded.left (iso.pointEquiv (bipartite.right point)) :=
        iso.left_commutes _
      _ = coded.left (coded.right (iso.pointEquiv point)) :=
        congrArg coded.left (iso.right_commutes point)
      _ = _ := rfl
  have hbipartite :
      Permutation.orbitCount
          (bipartite.left * bipartite.right) =
        Permutation.orbitCount
          (expanded.left * expanded.right) := by
    simpa [bipartite, expansionBipartiteSystem,
      BipartiteDegreeTwo.compressedSystem,
      BipartiteDegreeTwo.compressedPairing] using
      (BipartiteDegreeTwo.faceOrbitCount_eq
        (Equiv.refl (DartExpansion.Flag input.val.dartCount))
        expanded.left expanded.right)
  calc
    orbitCount (dartExpansionCode input) (dartExpansionFace input) =
        Permutation.orbitCount (dartExpansionFace input) :=
      rawOrbitCount_eq _ _
    _ = Permutation.orbitCount
          (coded.left * coded.right) := by
      congr 1
    _ = Permutation.orbitCount
          (bipartite.left * bipartite.right) :=
      (Permutation.orbitCount_conj_equiv
        iso.pointEquiv hface).symm
    _ = Permutation.orbitCount
          (expanded.left * expanded.right) := hbipartite
    _ = Permutation.orbitCount rotation +
          Permutation.orbitCount (rotation * pairing) := by
      simpa [expanded, expandedPermutationSystem] using
        (DartExpansion.face_orbitCount rotation pairing
          input.property.1.2.1)
    _ = input.val.vertexCount + input.val.faceCount := by
      rw [input.val.vertexCount_eq_orbitCount input.property.1,
        input.val.faceCount_eq_orbitCount input.property.1]
      rfl

theorem dartExpansion_componentCount (input : PlanarPottsInput) :
    componentCount (dartExpansionCode input)
      (dartExpansionRotation input) = 1 := by
  let rotation := input.val.rotationPermutation input.property.1
  let pairing := input.val.pairingPermutation input.property.1
  let expanded := expandedPermutationSystem input
  let bipartite := expansionBipartiteSystem input
  let coded := expansionCodeSystem input
  let original := DartExpansion.originalSystem rotation pairing
  let iso := expansionCodeIsomorphism input
  have hbipartite : bipartite.componentCount =
      expanded.componentCount := by
    simpa [bipartite, expansionBipartiteSystem,
      BipartiteDegreeTwo.compressedSystem,
      BipartiteDegreeTwo.compressedPairing] using
      (BipartiteDegreeTwo.componentCount_eq
        (Equiv.refl (DartExpansion.Flag input.val.dartCount))
        expanded.left expanded.right)
  calc
    componentCount (dartExpansionCode input)
        (dartExpansionRotation input) =
      coded.componentCount := by
        symm
        exact rawPermutationSystem_componentCount
          (dartExpansionCode input) (dartExpansionRotation input)
    _ = bipartite.componentCount := iso.componentCount_eq.symm
    _ = expanded.componentCount := hbipartite
    _ = original.componentCount := by
      simpa [expanded, expandedPermutationSystem, original] using
        (DartExpansion.componentCount_eq rotation pairing
          input.property.1.2.1)
    _ = input.val.componentCount := by
      simpa [original, DartExpansion.originalSystem,
        MapCode.componentPermutationSystem] using
        (input.val.componentPermutationSystem_componentCount
          input.property.1)
    _ = 1 := input.val.componentCount_eq_one_of_connected
      input.property.2.2.1 input.property.2.1

theorem edgeRepresentatives_twice_length
    (input : PlanarPottsInput) :
    2 * (edgeRepresentatives input.val).length =
      input.val.dartCount := by
  have hside :=
    ClosedPairingUniform.sidePorts_length
      (dartExpansionCode input).right
      (dartExpansionCode_right_count_one input)
  have hlength :
      (sidePorts (dartExpansionCode input).right).length =
        2 * input.val.dartCount +
          2 * (edgeRepresentatives input.val).length := by
    simp [sidePorts, dartExpansionCode,
      List.length_flatMap, List.map_ofFn,
      Function.comp_def, rotationIdentityRow_ports_length,
      pairedInteractionRow_ports_length]
    omega
  rw [hlength] at hside
  change 2 * input.val.dartCount +
      2 * (edgeRepresentatives input.val).length =
      3 * input.val.dartCount at hside
  omega

theorem dartExpansion_activeVertexCount
    (input : PlanarPottsInput) :
    activeVertexCount (dartExpansionCode input) =
      2 * input.val.dartCount +
        (edgeRepresentatives input.val).length := by
  have hleft :
      (List.ofFn (dartLeftRow input)).filter
        (fun row => !row.ports.isEmpty) =
          List.ofFn (dartLeftRow input) := by
    apply List.filter_eq_self.mpr
    intro row hrow
    obtain ⟨dart, rfl⟩ := List.mem_ofFn.mp hrow
    rfl
  have hidentity :
      (List.ofFn (rotationIdentityRow input.val)).filter
        (fun row => !row.ports.isEmpty) =
          List.ofFn (rotationIdentityRow input.val) := by
    apply List.filter_eq_self.mpr
    intro row hrow
    obtain ⟨dart, rfl⟩ := List.mem_ofFn.mp hrow
    rfl
  have hinteraction :
      ((edgeRepresentatives input.val).map
        (pairedInteractionRow input.val)).filter
        (fun row => !row.ports.isEmpty) =
          (edgeRepresentatives input.val).map
            (pairedInteractionRow input.val) := by
    apply List.filter_eq_self.mpr
    intro row hrow
    obtain ⟨dart, _, rfl⟩ := List.mem_map.mp hrow
    rfl
  simp [activeVertexCount, dartExpansionCode,
    List.filter_append, hleft, hidentity, hinteraction]
  omega

/-- The ordered ports of the direct fixed-palette expansion define a
plane bipartite Holant instance whenever the source Potts map is plane. -/
theorem dartExpansionCode_isPlane
    (input : PlanarPottsInput) :
    (dartExpansionCode input).IsPlane := by
  have htwice := edgeRepresentatives_twice_length input
  have hrep :
      input.val.edgeCount =
        (edgeRepresentatives input.val).length := by
    unfold MapCode.edgeCount
    omega
  have heuler :
      (input.val.vertexCount : ℤ) +
          (input.val.faceCount : ℤ) -
          ((edgeRepresentatives input.val).length : ℤ) = 2 := by
    simpa [MapCode.eulerCharacteristic, hrep] using
      input.property.2.2.2
  refine ⟨dartExpansionRotation input,
    dartExpansionRotation_matches input, ?_⟩
  change (activeVertexCount (dartExpansionCode input) : ℤ) -
      ((3 * input.val.dartCount : ℕ) : ℤ) +
      (orbitCount (dartExpansionCode input)
        (dartExpansionFace input) : ℤ) =
    2 * (componentCount (dartExpansionCode input)
      (dartExpansionRotation input) : ℤ)
  rw [dartExpansion_activeVertexCount,
    dartExpansion_faceCount, dartExpansion_componentCount]
  omega

end Undec.Core.Holant.Problem.Potts
