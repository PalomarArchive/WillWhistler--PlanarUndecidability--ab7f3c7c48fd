module

public import Undec.Core.Holant.Source.DisplayedTwoCycleSuppression
public import Undec.Core.Holant.Source.ShapeOrientedInterfaceTrace

/-!
# Suppressing the complete oriented shape interface

This module instantiates the generic displayed-family suppression theorem
at the reflected host/gadget interface produced by
`ShapeOrientedInterfaceTrace`.

It proves:

* the post-trace interface is a disjoint family of literal two-cycles;
* its pairing remains a fixed-point-free involution;
* suppressing every interface pair raises the neutral Euler potential by
  exactly the interface arity.

The final carrier is packaged with its inclusion into the original
host/gadget sum.  Identifying that carrier and its two permutations with
the canonical reversed-boundary substitution output is deliberately left
to a later correspondence module.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

open Undec.Core.Holant.Diagram

namespace ShapeCode

/-- The ambient host/gadget component system after the complete safe
orientation-compatible rotation trace and before dart suppression. -/
noncomputable def orientedInterfaceIntermediateSystem
    (host : ShapeCode)
    (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode)
    (hgadget : gadget.WellFormed)
    (hinterface :
      gadget.boundaryCount =
        host.arity removed) :
    PermutationSystem
      (Fin host.flagCount ⊕
        Fin gadget.flagCount) :=
  PermutationSystem.applySwapTrace
    (orientedInterfaceSwapTrace
      host hhost removed gadget hgadget
      hinterface)
    (PermutationSystem.sum
      (canonicalComponentSystem host hhost)
      (canonicalComponentSystem
        gadget hgadget))

/-- Reindex only the right copy by reflection, so equal indices name the
two darts of one final displayed pair. -/
def reflectedInterfaceIndexEquiv
    (arity : ℕ) :
    (Fin arity ⊕ Fin arity) ≃
      (Fin arity ⊕ Fin arity) :=
  Equiv.sumCongr
    (Equiv.refl (Fin arity))
    Fin.revPerm

/-- Equal indices embedded as the two darts of one reflected interface
pair in the ambient host/gadget carrier. -/
def orientedInterfacePairEmbedding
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
  (reflectedInterfaceIndexEquiv
      (host.arity removed)).toEmbedding.trans
    (orientedInterfaceFlagEmbedding
      host hhost removed gadget hgadget
      hinterface)

@[simp]
theorem orientedInterfacePairEmbedding_inl
    (host : ShapeCode)
    (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode)
    (hgadget : gadget.WellFormed)
    (hinterface :
      gadget.boundaryCount =
        host.arity removed)
    (index : Fin (host.arity removed)) :
    orientedInterfacePairEmbedding
        host hhost removed gadget hgadget
        hinterface (.inl index) =
      orientedInterfaceFlagEmbedding
        host hhost removed gadget hgadget
        hinterface (.inl index) :=
  rfl

@[simp]
theorem orientedInterfacePairEmbedding_inr
    (host : ShapeCode)
    (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode)
    (hgadget : gadget.WellFormed)
    (hinterface :
      gadget.boundaryCount =
        host.arity removed)
    (index : Fin (host.arity removed)) :
    orientedInterfacePairEmbedding
        host hhost removed gadget hgadget
        hinterface (.inr index) =
      orientedInterfaceFlagEmbedding
        host hhost removed gadget hgadget
        hinterface (.inr index.rev) :=
  rfl

/-- The complete reflected interface is a disjoint indexed family of
literal two-cycles in the post-trace rotation. -/
noncomputable def orientedInterfaceTwoCycleFamily
    (host : ShapeCode)
    (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode)
    (hgadget : gadget.WellFormed)
    (hinterface :
      gadget.boundaryCount =
        host.arity removed) :
    PermutationSystem.DisplayedTwoCycleFamily
      (orientedInterfaceIntermediateSystem
        host hhost removed gadget hgadget
        hinterface)
      (host.arity removed) where
  pointEmbedding :=
    orientedInterfacePairEmbedding
      host hhost removed gadget hgadget
      hinterface
  first_to_second := by
    intro index
    have hintertwines :=
      orientedInterfaceFlagEmbedding_pairRotation_semiconj
        host hhost removed gadget hgadget
        hinterface
        (.inl index)
    exact hintertwines.symm
  second_to_first := by
    intro index
    have hintertwines :=
      orientedInterfaceFlagEmbedding_pairRotation_semiconj
        host hhost removed gadget hgadget
        hinterface
        (.inr index.rev)
    simpa [orientedInterfaceIntermediateSystem] using
      hintertwines.symm

/-- The safe rotation trace leaves the ambient edge pairing unchanged. -/
theorem orientedInterfaceIntermediateSystem_right
    (host : ShapeCode)
    (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode)
    (hgadget : gadget.WellFormed)
    (hinterface :
      gadget.boundaryCount =
        host.arity removed) :
    (orientedInterfaceIntermediateSystem
      host hhost removed gadget hgadget
      hinterface).right =
      (PermutationSystem.sum
        (canonicalComponentSystem host hhost)
        (canonicalComponentSystem
          gadget hgadget)).right := by
  exact
    PermutationSystem.applySwapTrace_right_eq_of_safe
      (orientedInterfaceSwapTrace
        host hhost removed gadget hgadget
        hinterface)
      (PermutationSystem.sum
        (canonicalComponentSystem host hhost)
        (canonicalComponentSystem
          gadget hgadget))
      (safeRotationTrace_orientedInterfaceSwapTrace
        host hhost removed gadget hgadget
        hinterface)

/-- The post-trace ambient pairing is still involutive. -/
theorem orientedInterfaceIntermediateSystem_right_involutive
    (host : ShapeCode)
    (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode)
    (hgadget : gadget.WellFormed)
    (hinterface :
      gadget.boundaryCount =
        host.arity removed) :
    Function.Involutive
      (orientedInterfaceIntermediateSystem
        host hhost removed gadget hgadget
        hinterface).right := by
  rw [orientedInterfaceIntermediateSystem_right]
  intro point
  cases point with
  | inl flag =>
      exact congrArg Sum.inl
        ((host.structuralDiagram
          hhost).pairing_involutive flag)
  | inr flag =>
      exact congrArg Sum.inr
        ((gadget.structuralDiagram
          hgadget).pairing_involutive flag)

/-- The post-trace ambient pairing remains fixed-point-free. -/
theorem orientedInterfaceIntermediateSystem_right_fixedPointFree
    (host : ShapeCode)
    (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode)
    (hgadget : gadget.WellFormed)
    (hinterface :
      gadget.boundaryCount =
        host.arity removed) :
    ∀ point,
      (orientedInterfaceIntermediateSystem
          host hhost removed gadget hgadget
          hinterface).right point ≠
        point := by
  rw [orientedInterfaceIntermediateSystem_right]
  intro point
  cases point with
  | inl flag =>
      intro hequal
      exact
        (host.structuralDiagram
          hhost).pairing_fixedPointFree flag
          (Sum.inl.inj hequal)
  | inr flag =>
      intro hequal
      exact
        (gadget.structuralDiagram
          hgadget).pairing_fixedPointFree flag
          (Sum.inr.inj hequal)

/-- The carrier-changing result of suppressing every reflected interface
pair. -/
noncomputable def orientedInterfaceSuppressionResult
    (host : ShapeCode)
    (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode)
    (hgadget : gadget.WellFormed)
    (hinterface :
      gadget.boundaryCount =
        host.arity removed) :
    PermutationSystem.SuppressionResult
      (Fin host.flagCount ⊕
        Fin gadget.flagCount) :=
  (orientedInterfaceTwoCycleFamily
    host hhost removed gadget hgadget
    hinterface).suppressAll
      (host.arity removed)

/-- Suppressing the complete oriented interface raises the neutral Euler
potential by exactly its arity. -/
theorem orientedInterfaceSuppressionResult_eulerPotential
    (host : ShapeCode)
    (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode)
    (hgadget : gadget.WellFormed)
    (hinterface :
      gadget.boundaryCount =
        host.arity removed) :
    (orientedInterfaceSuppressionResult
      host hhost removed gadget hgadget
      hinterface).eulerPotential =
        (orientedInterfaceIntermediateSystem
          host hhost removed gadget hgadget
          hinterface).eulerPotential +
            host.arity removed := by
  exact
    PermutationSystem.DisplayedTwoCycleFamily.suppressAll_eulerPotential
      (host.arity removed)
      (orientedInterfaceIntermediateSystem
        host hhost removed gadget hgadget
        hinterface)
      (orientedInterfaceTwoCycleFamily
        host hhost removed gadget hgadget
        hinterface)
      (orientedInterfaceIntermediateSystem_right_involutive
        host hhost removed gadget hgadget
        hinterface)
      (orientedInterfaceIntermediateSystem_right_fixedPointFree
        host hhost removed gadget hgadget
        hinterface)

/-- Once the final edge count is known to be the ambient edge count minus
the interface arity, complete Euler measure is preserved across all
interface suppressions. -/
theorem orientedInterfaceSuppressionResult_eulerMeasure
    (host : ShapeCode)
    (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode)
    (hgadget : gadget.WellFormed)
    (hinterface :
      gadget.boundaryCount =
        host.arity removed)
    (suppressedEdgeCount : ℕ)
    (hedge :
      suppressedEdgeCount +
          host.arity removed =
        (canonicalMap host hhost).edgeCount +
          (canonicalMap gadget hgadget).edgeCount) :
    (orientedInterfaceSuppressionResult
        host hhost removed gadget hgadget
        hinterface).eulerPotential +
          suppressedEdgeCount =
      orientedInterfaceIntermediateEulerMeasure
        host hhost removed gadget hgadget
        hinterface := by
  have hpotential :=
    orientedInterfaceSuppressionResult_eulerPotential
      host hhost removed gadget hgadget
      hinterface
  have hedgeInt :
      (suppressedEdgeCount : ℤ) +
          host.arity removed =
        ((canonicalMap host hhost).edgeCount : ℤ) +
          (canonicalMap gadget hgadget).edgeCount := by
    exact_mod_cast hedge
  unfold orientedInterfaceIntermediateEulerMeasure
    orientedInterfaceIntermediateSystem at *
  omega

/-- Abstract full-interface subadditivity endpoint.  It is stated before
the final survivor system is identified with the canonical substitution
map, so the only adapter hypothesis is its exact edge count. -/
theorem orientedInterfaceSuppressionResult_eulerMeasure_le
    (host : ShapeCode)
    (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode)
    (hgadget : gadget.WellFormed)
    (hinterface :
      gadget.boundaryCount =
        host.arity removed)
    (suppressedEdgeCount : ℕ)
    (hedge :
      suppressedEdgeCount +
          host.arity removed =
        (canonicalMap host hhost).edgeCount +
          (canonicalMap gadget hgadget).edgeCount) :
    (orientedInterfaceSuppressionResult
        host hhost removed gadget hgadget
        hinterface).eulerPotential +
          suppressedEdgeCount ≤
      (canonicalMap host hhost).componentEulerMeasure +
        (canonicalMap
          gadget hgadget).componentEulerMeasure := by
  rw [
    orientedInterfaceSuppressionResult_eulerMeasure
      host hhost removed gadget hgadget
      hinterface suppressedEdgeCount hedge
  ]
  exact
    orientedInterfaceIntermediateEulerMeasure_le
      host hhost removed gadget hgadget
      hinterface

end ShapeCode

end Undec.Core.Holant.Source
