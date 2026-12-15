module

public import Undec.Core.Holant.Source.CanonicalComponentSystem
public import Undec.Core.Holant.Source.EmbeddedOrientedCyclePairing
public import Undec.Core.Holant.Source.GeneratedComponentSum
public import Undec.Core.Holant.Source.MapEulerSurgery
public import Undec.Core.Holant.Source.PermutationCycleJoin
public import Undec.Core.Holant.Diagram.CodeGlue

/-!
# The oriented interface trace for two shape codes

This module instantiates the neutral embedded cycle-pairing theorem at the
selected host vertex and the complete gadget boundary.  The ambient system
is the literal disjoint sum of the two canonical component systems.

The resulting statements expose three facts needed by the later
substitution proof:

1. the selected port and boundary cycles semiconjugate the two abstract
   predecessor cycles;
2. the mapped orientation-compatible swap schedule is safe;
3. after that schedule, every matched pair is a displayed two-dart
   rotation cycle.

No dart deletion, edge splice, output-code identification, genus,
planarity, or source-preservation conclusion is made here.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

open Undec.Core.Holant.Diagram

namespace ShapeCode

/-- The selected host vertex's ordered ports as an embedding into all host
flags. -/
def selectedPortFlagEmbedding
    (host : ShapeCode)
    (hhost : host.WellFormed)
    (removed : Fin host.vertexCount) :
    Fin (host.arity removed) ↪
      Fin host.flagCount where
  toFun := host.portFlag removed
  inj' := hhost.portFlag_injective removed

/-- Reindex the abstract interface order into the gadget boundary and then
embed its boundary flags into all gadget flags. -/
def interfaceBoundaryFlagEmbedding
    (host : ShapeCode)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode)
    (hgadget : gadget.WellFormed)
    (hinterface :
      gadget.boundaryCount =
        host.arity removed) :
    Fin (host.arity removed) ↪
      Fin gadget.flagCount where
  toFun := fun position =>
    gadget.boundaryFlag
      (Fin.cast hinterface.symm position)
  inj' := by
    intro first second hequal
    exact
      Fin.cast_injective hinterface.symm
        (gadget.boundaryFlag_injective
          hgadget hequal)

/-- The two displayed interface cycles embedded into the disjoint sum of
the complete host and gadget flag carriers. -/
def orientedInterfaceFlagEmbedding
    (host : ShapeCode)
    (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode)
    (hgadget : gadget.WellFormed)
    (hinterface :
      gadget.boundaryCount =
        host.arity removed) :
    (Fin (host.arity removed) ⊕
        Fin (host.arity removed)) ↪
      (Fin host.flagCount ⊕
        Fin gadget.flagCount) :=
  (selectedPortFlagEmbedding
      host hhost removed).sumMap
    (interfaceBoundaryFlagEmbedding
      host removed gadget hgadget
      hinterface)

@[simp]
theorem orientedInterfaceFlagEmbedding_inl
    (host : ShapeCode)
    (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode)
    (hgadget : gadget.WellFormed)
    (hinterface :
      gadget.boundaryCount =
        host.arity removed)
    (position : Fin (host.arity removed)) :
    orientedInterfaceFlagEmbedding
        host hhost removed gadget hgadget
        hinterface (.inl position) =
      .inl (host.portFlag removed position) :=
  rfl

@[simp]
theorem orientedInterfaceFlagEmbedding_inr
    (host : ShapeCode)
    (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode)
    (hgadget : gadget.WellFormed)
    (hinterface :
      gadget.boundaryCount =
        host.arity removed)
    (position : Fin (host.arity removed)) :
    orientedInterfaceFlagEmbedding
        host hhost removed gadget hgadget
        hinterface (.inr position) =
      .inr
        (gadget.boundaryFlag
          (Fin.cast hinterface.symm
            position)) :=
  rfl

/-- The abstract pair of predecessor cycles is semiconjugate to the
canonical host/gadget rotations on the displayed interface flags. -/
theorem orientedInterfaceFlagEmbedding_rotation_semiconj
    (host : ShapeCode)
    (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode)
    (hgadget : gadget.WellFormed)
    (hinterface :
      gadget.boundaryCount =
        host.arity removed) :
    Function.Semiconj
      (orientedInterfaceFlagEmbedding
        host hhost removed gadget hgadget
        hinterface)
      (Permutation.separateInterfaceRotation
        (host.arity removed))
      (PermutationSystem.sum
        (canonicalComponentSystem host hhost)
        (canonicalComponentSystem
          gadget hgadget)).left := by
  intro point
  cases point with
  | inl position =>
      simp [Permutation.separateInterfaceRotation,
        PermutationSystem.sum,
        canonicalRotation_port]
  | inr position =>
      change
        Sum.inr
            (gadget.boundaryFlag
              (Fin.cast hinterface.symm
                ((finRotate
                  (host.arity removed)).symm
                    position))) =
          Sum.inr
            (canonicalRotation gadget hgadget
              (gadget.boundaryFlag
                (Fin.cast hinterface.symm
                  position)))
      rw [canonicalRotation_boundary,
        Permutation.finRotate_symm_cast]

/-- Every selected host flag is initially in a different generated
component from every selected gadget flag in the literal disjoint sum. -/
theorem orientedInterfaceFlags_not_connected
    (host : ShapeCode)
    (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode)
    (hgadget : gadget.WellFormed)
    (hinterface :
      gadget.boundaryCount =
        host.arity removed)
    (position : Fin (host.arity removed)) :
    ¬
      (PermutationSystem.sum
        (canonicalComponentSystem host hhost)
        (canonicalComponentSystem
          gadget hgadget)).Connected
        (orientedInterfaceFlagEmbedding
          host hhost removed gadget hgadget
          hinterface (.inl position))
        (orientedInterfaceFlagEmbedding
          host hhost removed gadget hgadget
          hinterface
          (.inr
            (((finRotate
                (host.arity removed)).trans
              Fin.revPerm) position))) := by
  intro hconnected
  have hseparated :=
    (PermutationSystem.sum_connected_iff
      (canonicalComponentSystem host hhost)
      (canonicalComponentSystem gadget hgadget)
      (orientedInterfaceFlagEmbedding
        host hhost removed gadget hgadget
        hinterface (.inl position))
      (orientedInterfaceFlagEmbedding
        host hhost removed gadget hgadget
        hinterface
        (.inr
          (((finRotate
              (host.arity removed)).trans
            Fin.revPerm) position)))).mp
      hconnected
  exact hseparated

/-- The mapped orientation-compatible schedule on the actual host and
gadget flags. -/
def orientedInterfaceSwapTrace
    (host : ShapeCode)
    (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode)
    (hgadget : gadget.WellFormed)
    (hinterface :
      gadget.boundaryCount =
        host.arity removed) :
    List
      (PermutationSystem.SwapInstruction
        (Fin host.flagCount ⊕
          Fin gadget.flagCount)) :=
  PermutationSystem.embeddedOrientedCutSwapTrace
    (host.arity removed)
    (orientedInterfaceFlagEmbedding
      host hhost removed gadget hgadget
      hinterface)

/-- The actual host/gadget oriented interface schedule is certified safe. -/
theorem safeRotationTrace_orientedInterfaceSwapTrace
    (host : ShapeCode)
    (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode)
    (hgadget : gadget.WellFormed)
    (hinterface :
      gadget.boundaryCount =
        host.arity removed) :
    PermutationSystem.SafeRotationTrace
      (orientedInterfaceSwapTrace
        host hhost removed gadget hgadget
        hinterface)
      (PermutationSystem.sum
        (canonicalComponentSystem host hhost)
        (canonicalComponentSystem
          gadget hgadget)) :=
  PermutationSystem.safeRotationTrace_embeddedOrientedCutSwapTrace
    (host.arity removed)
    (orientedInterfaceFlagEmbedding
      host hhost removed gadget hgadget
      hinterface)
    (PermutationSystem.sum
      (canonicalComponentSystem host hhost)
      (canonicalComponentSystem
        gadget hgadget))
    (orientedInterfaceFlagEmbedding_rotation_semiconj
      host hhost removed gadget hgadget
      hinterface)
    (orientedInterfaceFlags_not_connected
      host hhost removed gadget hgadget
      hinterface)

/-- The actual oriented interface schedule weakly decreases the ambient
Euler potential. -/
theorem eulerPotential_orientedInterfaceSwapTrace_le
    (host : ShapeCode)
    (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode)
    (hgadget : gadget.WellFormed)
    (hinterface :
      gadget.boundaryCount =
        host.arity removed) :
    (PermutationSystem.applySwapTrace
        (orientedInterfaceSwapTrace
          host hhost removed gadget hgadget
          hinterface)
        (PermutationSystem.sum
          (canonicalComponentSystem host hhost)
          (canonicalComponentSystem
            gadget hgadget))).eulerPotential ≤
      (PermutationSystem.sum
        (canonicalComponentSystem host hhost)
        (canonicalComponentSystem
          gadget hgadget)).eulerPotential :=
  PermutationSystem.eulerPotential_applySwapTrace_le_of_safe
    (orientedInterfaceSwapTrace
      host hhost removed gadget hgadget
      hinterface)
    (PermutationSystem.sum
      (canonicalComponentSystem host hhost)
      (canonicalComponentSystem gadget hgadget))
    (safeRotationTrace_orientedInterfaceSwapTrace
      host hhost removed gadget hgadget
      hinterface)

/-- The Euler measure of the pre-suppression oriented interface state.
The rotation/face/component part is measured on the ambient summed
permutation system; the unchanged edge contribution is the sum of the host
and gadget edge counts. -/
noncomputable def orientedInterfaceIntermediateEulerMeasure
    (host : ShapeCode)
    (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode)
    (hgadget : gadget.WellFormed)
    (hinterface :
      gadget.boundaryCount =
        host.arity removed) : ℤ :=
  (PermutationSystem.applySwapTrace
      (orientedInterfaceSwapTrace
        host hhost removed gadget hgadget
        hinterface)
      (PermutationSystem.sum
        (canonicalComponentSystem host hhost)
        (canonicalComponentSystem
          gadget hgadget))).eulerPotential +
    (canonicalMap host hhost).edgeCount +
    (canonicalMap gadget hgadget).edgeCount

/-- The pre-suppression oriented interface state has component-Euler
measure at most the sum of the two input measures. -/
theorem orientedInterfaceIntermediateEulerMeasure_le
    (host : ShapeCode)
    (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode)
    (hgadget : gadget.WellFormed)
    (hinterface :
      gadget.boundaryCount =
        host.arity removed) :
    orientedInterfaceIntermediateEulerMeasure
        host hhost removed gadget hgadget
        hinterface ≤
      (canonicalMap host hhost).componentEulerMeasure +
        (canonicalMap
          gadget hgadget).componentEulerMeasure := by
  have hpotential :=
    eulerPotential_orientedInterfaceSwapTrace_le
      host hhost removed gadget hgadget
      hinterface
  rw [
    PermutationSystem.eulerPotential_sum
  ] at hpotential
  have hhostMeasure :=
    MapCode.componentEulerMeasure_eq_eulerPotential_add_edgeCount
      (canonicalMap host hhost)
      (canonicalMap_wellFormed host hhost)
  have hgadgetMeasure :=
    MapCode.componentEulerMeasure_eq_eulerPotential_add_edgeCount
      (canonicalMap gadget hgadget)
      (canonicalMap_wellFormed gadget hgadget)
  change
    (canonicalMap host hhost).componentEulerMeasure =
      (canonicalComponentSystem
          host hhost).eulerPotential +
        (canonicalMap host hhost).edgeCount at hhostMeasure
  change
    (canonicalMap gadget hgadget).componentEulerMeasure =
      (canonicalComponentSystem
          gadget hgadget).eulerPotential +
        (canonicalMap gadget hgadget).edgeCount at hgadgetMeasure
  unfold
    orientedInterfaceIntermediateEulerMeasure
  rw [hhostMeasure, hgadgetMeasure]
  omega

/-- After the complete actual schedule, the embedded interface has become
the reflected family of displayed two-dart rotation cycles. -/
theorem orientedInterfaceFlagEmbedding_pairRotation_semiconj
    (host : ShapeCode)
    (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode)
    (hgadget : gadget.WellFormed)
    (hinterface :
      gadget.boundaryCount =
        host.arity removed) :
    Function.Semiconj
      (orientedInterfaceFlagEmbedding
        host hhost removed gadget hgadget
        hinterface)
      (Permutation.orientedPairRotation
        (host.arity removed))
      (PermutationSystem.applySwapTrace
        (orientedInterfaceSwapTrace
          host hhost removed gadget hgadget
          hinterface)
        (PermutationSystem.sum
          (canonicalComponentSystem host hhost)
          (canonicalComponentSystem
            gadget hgadget))).left := by
  let interfaceSystem :
      PermutationSystem
        (Fin (host.arity removed) ⊕
          Fin (host.arity removed)) :=
    { left :=
        Permutation.separateInterfaceRotation
          (host.arity removed)
      right := 1 }
  have hintertwines :=
    PermutationSystem.applySwapTrace_left_semiconj
      (orientedInterfaceFlagEmbedding
        host hhost removed gadget hgadget
        hinterface)
      (PermutationSystem.orientedCutSwapTrace
        (host.arity removed))
      interfaceSystem
      (PermutationSystem.sum
        (canonicalComponentSystem host hhost)
        (canonicalComponentSystem
          gadget hgadget))
      (orientedInterfaceFlagEmbedding_rotation_semiconj
        host hhost removed gadget hgadget
        hinterface)
  have hsmall :
      (PermutationSystem.applySwapTrace
        (PermutationSystem.orientedCutSwapTrace
          (host.arity removed))
        interfaceSystem).left =
          Permutation.orientedPairRotation
            (host.arity removed) :=
    PermutationSystem.applySwapTrace_orientedCutSwapTrace_left
      (host.arity removed) interfaceSystem rfl
  rw [hsmall] at hintertwines
  exact hintertwines

end ShapeCode

end Undec.Core.Holant.Source
