module

public import Undec.Core.Holant.Source.DisplayedTwoCycleInterfaceCarrier
public import Undec.Core.Holant.Source.ShapeOrientedInterfaceSuppression
public import Undec.Core.Holant.Diagram.CodeOrientedSubstitution

/-!
# Final carrier of oriented shape substitution

This module instantiates the generic interface-carrier recursion at the
actual host/gadget construction.

The initial host/gadget sum is relabelled by `finSumFinEquiv` to the flag
range of the dependent substitution preparation.  The left displayed block
is exactly the excised host vertex's port block.  The right displayed block
is exactly the reversed gadget boundary.  The generic recursion then gives
an explicit equivalence from the final suppression carrier to the flag
carrier of `substituteReversedBoundary`.

This file proves the point-equivalence part of the final system
correspondence.  It deliberately proves neither rotation commutation nor
pairing commutation, and therefore does not yet construct
`OrientedInterfaceSuppressionCorrespondence`.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

open Undec.Core.Holant.Diagram

namespace ShapeCode

/-- The proof-carrying outer/left/right layout whose canonical fold is
reversed-boundary substitution. -/
noncomputable def orientedInterfacePreparation
    (host : ShapeCode)
    (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode)
    (hgadget : gadget.WellFormed)
    (hinterface :
      gadget.boundaryCount =
        host.arity removed) :
    Undec.Core.Holant.Diagram.ShapeCode.InterfaceCode
      host.boundaryCount
      (host.arity removed) :=
  Undec.Core.Holant.Diagram.ShapeCode.prepareSubstitution
    host hhost removed
    gadget.reverseBoundary
    (gadget.reverseBoundary_wellFormed
      hgadget)
    (Undec.Core.Holant.Diagram.ShapeCode.reversedBoundaryInterfaceEq
      host removed gadget hinterface)

/-- The actual displayed interface points are exactly the two canonical
interface boundary blocks of the dependent substitution preparation. -/
noncomputable def orientedInterfaceCarrierCorrespondence
    (host : ShapeCode)
    (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode)
    (hgadget : gadget.WellFormed)
    (hinterface :
      gadget.boundaryCount =
        host.arity removed) :
    PermutationSystem.DisplayedTwoCycleFamily.InterfaceCarrierCorrespondence
      (orientedInterfaceTwoCycleFamily
        host hhost removed gadget hgadget
        hinterface)
      (orientedInterfacePreparation
        host hhost removed gadget hgadget
        hinterface) where
  pointEquiv :=
    finSumFinEquiv
  first_eq := by
    intro index
    let preparation :=
      orientedInterfacePreparation
        host hhost removed gadget hgadget
        hinterface
    let excised :=
      host.exciseVertex hhost removed
    let reversed :=
      gadget.reverseBoundary
    let excisedPort :
        Fin excised.boundaryCount :=
      Fin.cast
        (by
          simp [excised])
        (Fin.natAdd
          host.boundaryCount index)
    have hexcisedPort :
        excisedPort =
          Fin.natAdd
            host.boundaryCount index := by
      apply Fin.ext
      rfl
    have hposition :
        PermutationSystem.DisplayedTwoCycleFamily.leftInterfacePosition
            preparation index =
          Fin.castAdd reversed.boundaryCount
            excisedPort := by
      apply Fin.ext
      rfl
    change
      Fin.castAdd gadget.flagCount
          (host.portFlag removed index) =
        preparation.code.boundaryFlag
          (PermutationSystem.DisplayedTwoCycleFamily.leftInterfacePosition
            preparation index)
    rw [hposition]
    change
      Fin.castAdd gadget.flagCount
          (host.portFlag removed index) =
        (excised.disjointUnion
          reversed).boundaryFlag
          (Fin.castAdd reversed.boundaryCount
            excisedPort)
    rw [
      Undec.Core.Holant.Diagram.ShapeCode.disjointUnion_boundaryFlag_castAdd
    ]
    rw [hexcisedPort]
    change
      Fin.castAdd gadget.flagCount
          (host.portFlag removed index) =
        Fin.castAdd gadget.flagCount
          ((host.exciseVertex hhost removed).boundaryFlag
            (Fin.natAdd
              host.boundaryCount index))
    rw [
      Undec.Core.Holant.Diagram.ShapeCode.exciseVertex_boundaryFlag_port
    ]
  second_eq := by
    intro index
    let preparation :=
      orientedInterfacePreparation
        host hhost removed gadget hgadget
        hinterface
    let excised :=
      host.exciseVertex hhost removed
    let reversed :=
      gadget.reverseBoundary
    let gadgetIndex :
        Fin gadget.boundaryCount :=
      Fin.cast hinterface.symm index
    let reversedIndex :
        Fin reversed.boundaryCount :=
      Fin.cast
        (by rfl)
        gadgetIndex
    have hreversedIndex :
        reversedIndex =
          gadgetIndex := by
      apply Fin.ext
      rfl
    have hposition :
        PermutationSystem.DisplayedTwoCycleFamily.rightInterfacePosition
            preparation index =
          Fin.natAdd
            excised.boundaryCount
            reversedIndex := by
      apply Fin.ext
      rfl
    have hreversal :
        Fin.cast hinterface.symm index.rev =
          gadgetIndex.rev := by
      exact Fin.cast_rev index hinterface.symm
    change
      Fin.natAdd host.flagCount
          (gadget.boundaryFlag
            (Fin.cast hinterface.symm
              index.rev)) =
        preparation.code.boundaryFlag
          (PermutationSystem.DisplayedTwoCycleFamily.rightInterfacePosition
            preparation index)
    rw [hposition]
    change
      Fin.natAdd host.flagCount
          (gadget.boundaryFlag
            (Fin.cast hinterface.symm
              index.rev)) =
        (excised.disjointUnion
          reversed).boundaryFlag
          (Fin.natAdd
            excised.boundaryCount
            reversedIndex)
    rw [
      Undec.Core.Holant.Diagram.ShapeCode.disjointUnion_boundaryFlag_natAdd
    ]
    rw [hreversedIndex]
    change
      Fin.natAdd host.flagCount
          (gadget.boundaryFlag
            (Fin.cast hinterface.symm
              index.rev)) =
        Fin.natAdd host.flagCount
          (gadget.reverseBoundary.boundaryFlag
            gadgetIndex)
    rw [
      Undec.Core.Holant.Diagram.ShapeCode.reverseBoundary_boundaryFlag,
      hreversal
    ]
    rfl

/-- Explicit point equivalence from the recursively nested suppression
carrier to the canonical finite flag range of the reversed-boundary
substitution output. -/
noncomputable def orientedInterfaceSuppressionPointEquiv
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
        hinterface).Carrier ≃
      Fin
        (host.substituteReversedBoundary
          hhost removed gadget hgadget
          hinterface).flagCount :=
  (orientedInterfaceCarrierCorrespondence
    host hhost removed gadget hgadget
    hinterface).closePointEquiv
      (host.arity removed)

end ShapeCode

end Undec.Core.Holant.Source
