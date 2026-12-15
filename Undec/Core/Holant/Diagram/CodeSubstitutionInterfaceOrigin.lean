module

public import Undec.Core.Holant.Diagram.CodeGlueFoldAllFarPairing
public import Undec.Core.Holant.Diagram.CodeOrientedSubstitution

/-!
# Boundary flag origins before reversed-boundary substitution

The canonical interface preparation has three boundary blocks: old host
boundary, exposed selected-host ports, and reversed gadget boundary.
These equations identify the last two blocks at every port, including
the reversal that is essential for the native physical insertion.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.ShapeCode

theorem prepareReversed_leftInterfaceFlag
    (host : ShapeCode) (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode) (hgadget : gadget.WellFormed)
    (hinterface : gadget.boundaryCount = host.arity removed)
    (port : Fin (host.arity removed)) :
    let input := host.prepareSubstitution hhost removed
      gadget.reverseBoundary (gadget.reverseBoundary_wellFormed hgadget)
      (reversedBoundaryInterfaceEq host removed gadget hinterface)
    input.leftInterfaceFlag port =
      Fin.castAdd gadget.flagCount (host.portFlag removed port) := by
  dsimp only
  let excised := host.exciseVertex hhost removed
  let reversed := gadget.reverseBoundary
  let input := host.prepareSubstitution hhost removed reversed
    (gadget.reverseBoundary_wellFormed hgadget)
    (reversedBoundaryInterfaceEq host removed gadget hinterface)
  have hindex :
      Fin.cast input.boundaryCount_eq.symm
        (leftInterfaceIndex (outerBoundaryCount := host.boundaryCount) port) =
      Fin.castAdd reversed.boundaryCount
        (Fin.natAdd host.boundaryCount port) := by
    apply Fin.ext
    rfl
  change (excised.disjointUnion reversed).boundaryFlag
      (Fin.cast input.boundaryCount_eq.symm
        (leftInterfaceIndex (outerBoundaryCount := host.boundaryCount) port)) = _
  rw [hindex, disjointUnion_boundaryFlag_castAdd,
    exciseVertex_boundaryFlag_port]
  rfl

theorem prepareReversed_rightInterfaceFlag
    (host : ShapeCode) (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode) (hgadget : gadget.WellFormed)
    (hinterface : gadget.boundaryCount = host.arity removed)
    (port : Fin (host.arity removed)) :
    let input := host.prepareSubstitution hhost removed
      gadget.reverseBoundary (gadget.reverseBoundary_wellFormed hgadget)
      (reversedBoundaryInterfaceEq host removed gadget hinterface)
    input.rightInterfaceFlag port =
      Fin.natAdd host.flagCount
        (gadget.boundaryFlag (Fin.rev (Fin.cast hinterface.symm port))) := by
  dsimp only
  let excised := host.exciseVertex hhost removed
  let reversed := gadget.reverseBoundary
  let input := host.prepareSubstitution hhost removed reversed
    (gadget.reverseBoundary_wellFormed hgadget)
    (reversedBoundaryInterfaceEq host removed gadget hinterface)
  let rightPort : Fin reversed.boundaryCount :=
    Fin.cast hinterface.symm port
  have hindex :
      Fin.cast input.boundaryCount_eq.symm
        (rightInterfaceIndex (outerBoundaryCount := host.boundaryCount) port) =
      Fin.natAdd excised.boundaryCount rightPort := by
    apply Fin.ext
    rfl
  change (excised.disjointUnion reversed).boundaryFlag
      (Fin.cast input.boundaryCount_eq.symm
        (rightInterfaceIndex (outerBoundaryCount := host.boundaryCount) port)) = _
  rw [hindex]
  rw [disjointUnion_boundaryFlag_natAdd]
  rfl

end Undec.Core.Holant.Diagram.ShapeCode
