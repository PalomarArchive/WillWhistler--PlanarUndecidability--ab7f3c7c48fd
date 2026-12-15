module

public import Undec.Core.Holant.Source.ShapeOrientedInterfaceOutputRotation
public import Undec.Core.Holant.Source.ShapeOrientedInterfacePairing

/-!
# Complete oriented-interface system correspondence

This module closes the final geometric correspondence.  It proves that the
explicit survivor/output point equivalence intertwines the left generator,
then combines that theorem with the independently audited right-generator
theorem to construct an isomorphism of two-permutation systems.

The left-generator proof has one exhaustive case split, visible here:

* a host flag is either a surviving internal port or an old boundary flag;
* a gadget flag is either an internal port or a deleted boundary flag.

The selected host-port and gadget-boundary cases contradict the previously
proved survivor-support theorem.  Every remaining case is discharged by
one of the named output-origin lemmas.

There is no component, Euler, genus, planarity, source, or dichotomy
statement here; those are downstream consumers of the system isomorphism.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

open Undec.Core.Holant.Diagram

namespace ShapeCode

/-- The folded output rotation and the ordinary summed host/gadget
rotation have the same initial origin at every final suppression
survivor. -/
theorem orientedInterfaceOutput_left_origin
    (host : ShapeCode)
    (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode)
    (hgadget : gadget.WellFormed)
    (hinterface :
      gadget.boundaryCount =
        host.arity removed)
    (survivor :
      (orientedInterfaceSuppressionResult
        host hhost removed gadget hgadget
        hinterface).Carrier) :
    (orientedInterfacePreparation
        host hhost removed gadget hgadget
        hinterface).closeFlagEmbedding
        (host.arity removed)
        ((orientedSubstitutionOutputSystem
          host hhost removed gadget hgadget
          hinterface).left
          (orientedInterfaceSuppressionPointEquiv
            host hhost removed gadget hgadget
            hinterface survivor)) =
      finSumFinEquiv
        ((PermutationSystem.sum
          (canonicalComponentSystem host hhost)
          (canonicalComponentSystem
            gadget hgadget)).left
          ((orientedInterfaceSuppressionResult
            host hhost removed gadget hgadget
            hinterface).inclusion survivor)) := by
  let preparation :=
    orientedInterfacePreparation
      host hhost removed gadget hgadget
      hinterface
  let outputPoint :=
    orientedInterfaceSuppressionPointEquiv
      host hhost removed gadget hgadget
      hinterface survivor
  have horigin :=
    PermutationSystem.DisplayedTwoCycleFamily.InterfaceCarrierCorrespondence.closePointEquiv_origin
      (host.arity removed)
      (orientedInterfaceCarrierCorrespondence
        host hhost removed gadget hgadget
        hinterface)
      survivor
  change
    preparation.closeFlagEmbedding
        (host.arity removed) outputPoint =
      finSumFinEquiv
        ((orientedInterfaceSuppressionResult
          host hhost removed gadget hgadget
          hinterface).inclusion survivor)
    at horigin
  change
    preparation.closeFlagEmbedding
        (host.arity removed)
        (canonicalRotation
          (preparation.close
            (host.arity removed)).code
          (preparation.close
            (host.arity removed)).wellFormed
          outputPoint) =
      finSumFinEquiv
        ((PermutationSystem.sum
          (canonicalComponentSystem host hhost)
          (canonicalComponentSystem
            gadget hgadget)).left
          ((orientedInterfaceSuppressionResult
            host hhost removed gadget hgadget
            hinterface).inclusion survivor))
  cases hsum :
      (orientedInterfaceSuppressionResult
        host hhost removed gadget hgadget
        hinterface).inclusion survivor with
  | inl hostFlag =>
      cases hattach : host.attach hostFlag with
      | inl vertex =>
          obtain ⟨port, hflag⟩ :=
            hhost.portFlag_complete
              vertex hostFlag hattach
          have hvertexNe :
              vertex ≠ removed := by
            intro hequal
            subst vertex
            have houtside :=
              orientedInterfaceSuppression_inclusion_ne_interface
                host hhost removed gadget hgadget
                hinterface survivor (.inl port)
            apply houtside
            calc
              (orientedInterfaceSuppressionResult
                  host hhost removed gadget hgadget
                  hinterface).inclusion survivor =
                  .inl hostFlag :=
                hsum
              _ =
                  .inl
                    (host.portFlag removed port) :=
                congrArg Sum.inl hflag.symm
              _ =
                  orientedInterfaceFlagEmbedding
                    host hhost removed gadget hgadget
                    hinterface (.inl port) :=
                rfl
          let survivingVertex :
              {candidate : Fin host.vertexCount //
                candidate ≠ removed} :=
            ⟨vertex, hvertexNe⟩
          let namedPoint :=
            (preparation.close
              (host.arity removed)).code.portFlag
              (Undec.Core.Holant.Source.ShapeCode.InterfaceCode.closeVertex
                (host.arity removed) preparation
                (orientedHostPreparationVertex
                  host hhost removed gadget hgadget
                  hinterface survivingVertex))
              (Undec.Core.Holant.Source.ShapeCode.InterfaceCode.closePort
                (host.arity removed) preparation
                (orientedHostPreparationVertex
                  host hhost removed gadget hgadget
                  hinterface survivingVertex)
                (orientedHostPreparationPort
                  host hhost removed gadget hgadget
                  hinterface survivingVertex port))
          have hnamedOrigin :=
            orientedHostOutput_portFlag_origin
              host hhost removed gadget hgadget
              hinterface survivingVertex port
          have hnamedRotation :=
            orientedHostOutput_portFlag_rotation_origin
              host hhost removed gadget hgadget
              hinterface survivingVertex port
          change
            preparation.closeFlagEmbedding
                (host.arity removed) namedPoint =
              finSumFinEquiv
                (.inl
                  (host.portFlag vertex port))
            at hnamedOrigin
          change
            preparation.closeFlagEmbedding
                (host.arity removed)
                (canonicalRotation
                  (preparation.close
                    (host.arity removed)).code
                  (preparation.close
                    (host.arity removed)).wellFormed
                  namedPoint) =
              finSumFinEquiv
                (.inl
                  (host.portFlag vertex
                    ((finRotate
                      (host.arity vertex)).symm
                      port)))
            at hnamedRotation
          rw [hsum, ← hflag] at horigin
          have hpoint :
              outputPoint = namedPoint :=
            preparation.closeFlagEmbedding.injective
              (horigin.trans hnamedOrigin.symm)
          rw [hpoint, ← hflag]
          simp only [
            PermutationSystem.sum,
            Equiv.Perm.sumCongr_apply,
            Sum.map_inl,
            canonicalComponentSystem_left,
            canonicalRotation_port
          ]
          apply Fin.ext
          exact congrArg Fin.val hnamedRotation
      | inr boundary =>
          have hflag :=
            hhost.boundaryFlag_complete
              boundary hostFlag hattach
          let namedPoint :=
            (preparation.close
              (host.arity removed)).code.boundaryFlag
              (Undec.Core.Holant.Source.ShapeCode.InterfaceCode.outerBoundaryPosition
                (preparation.close
                  (host.arity removed))
                boundary)
          have hnamedOrigin :=
            orientedHostOutput_boundaryFlag_origin
              host hhost removed gadget hgadget
              hinterface boundary
          have hnamedRotation :=
            orientedHostOutput_boundaryFlag_rotation_origin
              host hhost removed gadget hgadget
              hinterface boundary
          change
            preparation.closeFlagEmbedding
                (host.arity removed) namedPoint =
              finSumFinEquiv
                (.inl
                  (host.boundaryFlag boundary))
            at hnamedOrigin
          change
            preparation.closeFlagEmbedding
                (host.arity removed)
                (canonicalRotation
                  (preparation.close
                    (host.arity removed)).code
                  (preparation.close
                    (host.arity removed)).wellFormed
                  namedPoint) =
              finSumFinEquiv
                (.inl
                  (host.boundaryFlag
                    ((finRotate
                      host.boundaryCount).symm
                      boundary)))
            at hnamedRotation
          rw [hsum, hflag] at horigin
          have hpoint :
              outputPoint = namedPoint :=
            preparation.closeFlagEmbedding.injective
              (horigin.trans hnamedOrigin.symm)
          rw [hpoint, hflag]
          simp only [
            PermutationSystem.sum,
            Equiv.Perm.sumCongr_apply,
            Sum.map_inl,
            canonicalComponentSystem_left,
            canonicalRotation_boundary
          ]
          apply Fin.ext
          exact congrArg Fin.val hnamedRotation
  | inr gadgetFlag =>
      cases hattach : gadget.attach gadgetFlag with
      | inl vertex =>
          obtain ⟨port, hflag⟩ :=
            hgadget.portFlag_complete
              vertex gadgetFlag hattach
          let namedPoint :=
            (preparation.close
              (host.arity removed)).code.portFlag
              (Undec.Core.Holant.Source.ShapeCode.InterfaceCode.closeVertex
                (host.arity removed) preparation
                (orientedGadgetPreparationVertex
                  host hhost removed gadget hgadget
                  hinterface vertex))
              (Undec.Core.Holant.Source.ShapeCode.InterfaceCode.closePort
                (host.arity removed) preparation
                (orientedGadgetPreparationVertex
                  host hhost removed gadget hgadget
                  hinterface vertex)
                (orientedGadgetPreparationPort
                  host hhost removed gadget hgadget
                  hinterface vertex port))
          have hnamedOrigin :=
            orientedGadgetOutput_portFlag_origin
              host hhost removed gadget hgadget
              hinterface vertex port
          have hnamedRotation :=
            orientedGadgetOutput_portFlag_rotation_origin
              host hhost removed gadget hgadget
              hinterface vertex port
          change
            preparation.closeFlagEmbedding
                (host.arity removed) namedPoint =
              finSumFinEquiv
                (.inr
                  (gadget.portFlag vertex port))
            at hnamedOrigin
          change
            preparation.closeFlagEmbedding
                (host.arity removed)
                (canonicalRotation
                  (preparation.close
                    (host.arity removed)).code
                  (preparation.close
                    (host.arity removed)).wellFormed
                  namedPoint) =
              finSumFinEquiv
                (.inr
                  (gadget.portFlag vertex
                    ((finRotate
                      (gadget.arity vertex)).symm
                      port)))
            at hnamedRotation
          rw [hsum, ← hflag] at horigin
          have hpoint :
              outputPoint = namedPoint :=
            preparation.closeFlagEmbedding.injective
              (horigin.trans hnamedOrigin.symm)
          rw [hpoint, ← hflag]
          simpa only [
            PermutationSystem.sum,
            Equiv.Perm.sumCongr_apply,
            Sum.map_inr,
            canonicalComponentSystem_left,
            canonicalRotation_port
          ] using hnamedRotation
      | inr boundary =>
          have hflag :=
            hgadget.boundaryFlag_complete
              boundary gadgetFlag hattach
          let interfacePoint :
              Fin (host.arity removed) :=
            Fin.cast hinterface boundary
          have houtside :=
            orientedInterfaceSuppression_inclusion_ne_interface
              host hhost removed gadget hgadget
              hinterface survivor (.inr interfacePoint)
          apply (houtside ?_).elim
          calc
            (orientedInterfaceSuppressionResult
                host hhost removed gadget hgadget
                hinterface).inclusion survivor =
                .inr gadgetFlag :=
              hsum
            _ =
                .inr
                  (gadget.boundaryFlag boundary) :=
              congrArg Sum.inr hflag
            _ =
                orientedInterfaceFlagEmbedding
                  host hhost removed gadget hgadget
                  hinterface (.inr interfacePoint) := by
              apply congrArg Sum.inr
              apply congrArg gadget.boundaryFlag
              apply Fin.ext
              rfl

/-- The explicit final point equivalence intertwines the complete
suppression rotation with the canonical reversed-boundary substitution
rotation. -/
theorem orientedInterfaceSuppressionPointEquiv_left_commutes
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
            hinterface).system.left point) =
        (orientedSubstitutionOutputSystem
          host hhost removed gadget hgadget
          hinterface).left
          (orientedInterfaceSuppressionPointEquiv
            host hhost removed gadget hgadget
            hinterface point) := by
  intro point
  let preparation :=
    orientedInterfacePreparation
      host hhost removed gadget hgadget
      hinterface
  have hsuppression :=
    orientedInterfaceSuppressionPointEquiv_left_origin
      host hhost removed gadget hgadget
      hinterface point
  have houtput :=
    orientedInterfaceOutput_left_origin
      host hhost removed gadget hgadget
      hinterface point
  apply
    preparation.closeFlagEmbedding.injective
  exact hsuppression.trans houtput.symm

/-- The final suppression system is explicitly isomorphic to the canonical
component system of reversed-boundary substitution. -/
noncomputable def orientedInterfaceSuppressionCorrespondence
    (host : ShapeCode)
    (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode)
    (hgadget : gadget.WellFormed)
    (hinterface :
      gadget.boundaryCount =
        host.arity removed) :
    OrientedInterfaceSuppressionCorrespondence
      host hhost removed gadget hgadget
      hinterface where
  systemIsomorphism :=
    { pointEquiv :=
        orientedInterfaceSuppressionPointEquiv
          host hhost removed gadget hgadget
          hinterface
      left_commutes :=
        orientedInterfaceSuppressionPointEquiv_left_commutes
          host hhost removed gadget hgadget
          hinterface
      right_commutes :=
        orientedInterfaceSuppressionPointEquiv_right_commutes
          host hhost removed gadget hgadget
          hinterface }

end ShapeCode

end Undec.Core.Holant.Source
