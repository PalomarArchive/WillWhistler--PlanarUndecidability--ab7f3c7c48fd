module

public import Undec.Core.Holant.Source.DisplayedTwoCycleInterfacePairing
public import Undec.Core.Holant.Source.DisjointUnionRotation
public import Undec.Core.Holant.Source.ShapeOrientedInterfaceCarrier
public import Undec.Core.Holant.Source.ShapeOrientedInterfaceCorrespondence
public import Undec.Core.Holant.Source.Substitution.ExcisionRotation

/-!
# Pairing correspondence for the complete oriented shape interface

The safe rotation trace never changes edge pairing.  Vertex excision and
boundary reversal also leave the two input pairing tables unchanged, while
dependent disjoint union transports their literal sum through
`finSumFinEquiv`.

These facts instantiate the generic pairing correspondence at the initial
host/gadget state.  Its recursive theorem then proves that the explicit
final point equivalence intertwines the suppression pairing with the
canonical reversed-boundary substitution pairing.

No rotation commutation, component, Euler, genus, source, planarity, or
dichotomy theorem is proved here.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

open Undec.Core.Holant.Diagram

namespace ShapeCode

/-- The actual initial host/gadget carrier correspondence also intertwines
the unchanged edge-pairing permutations. -/
noncomputable def orientedInterfacePairingCorrespondence
    (host : ShapeCode)
    (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode)
    (hgadget : gadget.WellFormed)
    (hinterface :
      gadget.boundaryCount =
        host.arity removed) :
    PermutationSystem.DisplayedTwoCycleFamily.InterfacePairingCorrespondence
      (orientedInterfaceTwoCycleFamily
        host hhost removed gadget hgadget
        hinterface)
      (orientedInterfacePreparation
        host hhost removed gadget hgadget
        hinterface) where
  toInterfaceCarrierCorrespondence :=
    orientedInterfaceCarrierCorrespondence
      host hhost removed gadget hgadget
      hinterface
  right_commutes := by
    intro point
    let excised :=
      host.exciseVertex hhost removed
    let hexcised :=
      host.exciseVertex_wellFormed
        hhost removed
    let reversed :=
      gadget.reverseBoundary
    let hreversed :=
      gadget.reverseBoundary_wellFormed
        hgadget
    have hunion :=
      disjointUnion_pairing_intertwines
        excised reversed
        hexcised hreversed point
    rw [
      orientedInterfaceIntermediateSystem_right
        host hhost removed gadget hgadget
        hinterface
    ]
    change
      finSumFinEquiv
          ((PermutationSystem.sum
            (canonicalComponentSystem host hhost)
            (canonicalComponentSystem
              gadget hgadget)).right point) =
        (excised.disjointUnion reversed).pairing
          (finSumFinEquiv point)
    have hright :
        (PermutationSystem.sum
            (canonicalComponentSystem host hhost)
            (canonicalComponentSystem
              gadget hgadget)).right point =
          (PermutationSystem.sum
            (canonicalComponentSystem
              excised hexcised)
            (canonicalComponentSystem
              reversed hreversed)).right point := by
      cases point with
      | inl flag =>
          simp only [
            PermutationSystem.sum,
            Equiv.Perm.sumCongr_apply,
            Sum.map_inl,
            canonicalComponentSystem_right
          ]
          apply congrArg Sum.inl
          change
            host.pairing flag =
              excised.pairing flag
          exact
            (exciseVertex_pairing
              host hhost removed flag).symm
      | inr flag =>
          simp only [
            PermutationSystem.sum,
            Equiv.Perm.sumCongr_apply,
            Sum.map_inr,
            canonicalComponentSystem_right
          ]
          apply congrArg Sum.inr
          rfl
    rw [hright]
    exact hunion

/-- The explicit final point equivalence intertwines the complete
suppression pairing with the canonical reversed-boundary substitution
pairing. -/
theorem orientedInterfaceSuppressionPointEquiv_right_commutes
    (host : ShapeCode)
    (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode)
    (hgadget : gadget.WellFormed)
    (hinterface :
      gadget.boundaryCount =
        host.arity removed) :
    ∀ point,
      orientedInterfaceSuppressionPointEquiv
          host hhost removed gadget hgadget
          hinterface
          ((orientedInterfaceSuppressionResult
            host hhost removed gadget hgadget
            hinterface).system.right point) =
        (orientedSubstitutionOutputSystem
          host hhost removed gadget hgadget
          hinterface).right
          (orientedInterfaceSuppressionPointEquiv
            host hhost removed gadget hgadget
            hinterface point) := by
  intro point
  have hcommutes :=
    PermutationSystem.DisplayedTwoCycleFamily.InterfacePairingCorrespondence.closePointEquiv_right_commutes
      (host.arity removed)
      (orientedInterfacePairingCorrespondence
        host hhost removed gadget hgadget
        hinterface)
      point
  exact hcommutes

end ShapeCode

end Undec.Core.Holant.Source
