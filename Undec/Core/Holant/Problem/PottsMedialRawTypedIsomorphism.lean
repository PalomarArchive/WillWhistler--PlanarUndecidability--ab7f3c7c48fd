module

public import Undec.Core.Holant.Problem.PottsMedialRawGeometry
public import Undec.Core.Holant.Bridge.ChallengeVertex
public import Mathlib.Tactic

/-!
# Exact raw/typed medial rotation isomorphism

The raw code's canonical ordered-row rotation is relabelled by its
numeric cable edge numbers to the typed bipartite site/turn system.
The edge flip becomes the typed cross-shore pairing.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.PottsMedial

open Undec.Core.Holant.Source
open Undec.Core.Holant.Statement
open Undec.Core.Holant.Bridge

/-- The official rotation chosen from the exact printed row lists. -/
noncomputable def rawRotation
    {d : ℕ} (P : Presentation d) (u : ℕ)
    (R : DirectPaletteResources P u)
    (input : PlanarPottsInput) :
    Equiv.Perm (Dart (rawCode P u R input)) :=
  canonicalRotation (rawCode P u R input)
    (rawCode_wellFormed P u R input).2.2.1
    (rawCode_wellFormed P u R input).2.2.2

theorem rawRotation_matches
    {d : ℕ} (P : Presentation d) (u : ℕ)
    (R : DirectPaletteResources P u)
    (input : PlanarPottsInput) :
    RotationMatches (rawCode P u R input)
      (rawRotation P u R input) :=
  canonicalRotation_matches (rawCode P u R input)
    (rawCode_wellFormed P u R input).2.2.1
    (rawCode_wellFormed P u R input).2.2.2

/-- Numeric edge labels and the shore bit determine the physical
typed cable port. -/
noncomputable def rawCableDartEquiv
    {d : ℕ} (P : Presentation d) (u : ℕ)
    (R : DirectPaletteResources P u)
    (input : PlanarPottsInput) :
    Dart (rawCode P u R input) ≃
      CablePort input.val u ⊕ CablePort input.val u where
  toFun
    | (edge, false) =>
        .inl ((cableEdgeEquiv input.val u).symm edge)
    | (edge, true) =>
        .inr ((cableEdgeEquiv input.val u).symm edge)
  invFun
    | .inl port => ((cableEdgeEquiv input.val u) port, false)
    | .inr port => ((cableEdgeEquiv input.val u) port, true)
  left_inv := by
    rintro ⟨edge, side⟩
    cases side
    · exact congrArg (fun e => (e, false))
        ((cableEdgeEquiv input.val u).apply_symm_apply edge)
    · exact congrArg (fun e => (e, true))
        ((cableEdgeEquiv input.val u).apply_symm_apply edge)
  right_inv := by
    rintro (port | port) <;> simp

theorem rawCableDartEquiv_leftPort
    {d : ℕ} (P : Presentation d) (u : ℕ)
    (R : DirectPaletteResources P u)
    (input : PlanarPottsInput)
    (position : RowPort (rawCode P u R input).left) :
    rawCableDartEquiv P u R input
        (edgeAt (rawCode P u R input).left position, false) =
      .inl (rawSitePortEquiv P u R input position) := by
  change Sum.inl ((cableEdgeEquiv input.val u).symm
      (edgeAt (rawCode P u R input).left position)) =
    Sum.inl (rawSitePortEquiv P u R input position)
  congr 1
  apply (cableEdgeEquiv input.val u).injective
  rw [(cableEdgeEquiv input.val u).apply_symm_apply]
  exact (rawSitePortEquiv_edge P u R input position).symm

theorem rawCableDartEquiv_rightPort
    {d : ℕ} (P : Presentation d) (u : ℕ)
    (R : DirectPaletteResources P u)
    (input : PlanarPottsInput)
    (position : RowPort (rawCode P u R input).right) :
    rawCableDartEquiv P u R input
        (edgeAt (rawCode P u R input).right position, true) =
      .inr (rawTurnPortEquiv P u R input position) := by
  change Sum.inr ((cableEdgeEquiv input.val u).symm
      (edgeAt (rawCode P u R input).right position)) =
    Sum.inr (rawTurnPortEquiv P u R input position)
  congr 1
  apply (cableEdgeEquiv input.val u).injective
  rw [(cableEdgeEquiv input.val u).apply_symm_apply]
  exact (rawTurnPortEquiv_edge P u R input position).symm

/-- The official raw dart system before numeric map integration. -/
noncomputable def rawSystem
    {d : ℕ} (P : Presentation d) (u : ℕ)
    (R : DirectPaletteResources P u)
    (input : PlanarPottsInput) :
    PermutationSystem (Dart (rawCode P u R input)) where
  left := rawRotation P u R input
  right := flipPerm (rawCode P u R input)

/-- The official row rotation and edge flip are precisely the
physical site/turn rotation and cross-shore pairing. -/
noncomputable def rawSystemIsomorphism
    {d : ℕ} (P : Presentation d) (u : ℕ)
    (R : DirectPaletteResources P u)
    (input : PlanarPottsInput) :
    PermutationSystem.Isomorphism
      (rawSystem P u R input)
      (cableBipartiteSystem input.val input.property.1 u) where
  pointEquiv := rawCableDartEquiv P u R input
  left_commutes := by
    intro dart
    let code := rawCode P u R input
    let hwell := rawCode_wellFormed P u R input
    let rowDart := portsDartEquiv code hwell.2.2.1 hwell.2.2.2
    obtain ⟨position, rfl⟩ := rowDart.surjective dart
    cases position with
    | inl position =>
        have hstep := portsDartEquiv_intertwines
          code (rawRotation P u R input)
          (rawRotation_matches P u R input)
          hwell.2.2.1 hwell.2.2.2 (.inl position)
        calc
          _ = rawCableDartEquiv P u R input
                (edgeAt code.left
                  (rotateRowPorts code.left position), false) := by
                change rawCableDartEquiv P u R input
                    (rawRotation P u R input
                      (portsDartEquiv code hwell.2.2.1 hwell.2.2.2
                        (.inl position))) = _
                rw [← hstep]
                rfl
          _ = .inl (rawSitePortEquiv P u R input
                (rotateRowPorts code.left position)) :=
              rawCableDartEquiv_leftPort P u R input _
          _ = .inl (cableSiteRotation input.val input.property.1 u
                (rawSitePortEquiv P u R input position)) := by
              rw [rawSitePortEquiv_rotation]
          _ = _ := by
              change Sum.inl (cableSiteRotation input.val input.property.1 u
                    (rawSitePortEquiv P u R input position)) =
                (cableBipartiteSystem input.val input.property.1 u).left
                  (rawCableDartEquiv P u R input
                    (edgeAt code.left position, false))
              rw [rawCableDartEquiv_leftPort]
              rfl
    | inr position =>
        have hstep := portsDartEquiv_intertwines
          code (rawRotation P u R input)
          (rawRotation_matches P u R input)
          hwell.2.2.1 hwell.2.2.2 (.inr position)
        calc
          _ = rawCableDartEquiv P u R input
                (edgeAt code.right
                  (rotateRowPorts code.right position), true) := by
                change rawCableDartEquiv P u R input
                    (rawRotation P u R input
                      (portsDartEquiv code hwell.2.2.1 hwell.2.2.2
                        (.inr position))) = _
                rw [← hstep]
                rfl
          _ = .inr (rawTurnPortEquiv P u R input
                (rotateRowPorts code.right position)) :=
              rawCableDartEquiv_rightPort P u R input _
          _ = .inr (cableTurnRotation input.val input.property.1 u
                (rawTurnPortEquiv P u R input position)) := by
              rw [rawTurnPortEquiv_rotation]
          _ = _ := by
              change Sum.inr (cableTurnRotation input.val input.property.1 u
                    (rawTurnPortEquiv P u R input position)) =
                (cableBipartiteSystem input.val input.property.1 u).left
                  (rawCableDartEquiv P u R input
                    (edgeAt code.right position, true))
              rw [rawCableDartEquiv_rightPort]
              rfl
  right_commutes := by
    rintro ⟨edge, role⟩
    cases role <;>
      simp [rawSystem, rawCableDartEquiv,
        cableBipartiteSystem, flipPerm, flipDart,
        BipartiteDegreeTwo.system,
        BipartiteDegreeTwo.crossPairing]

end Undec.Core.Holant.Problem.PottsMedial
