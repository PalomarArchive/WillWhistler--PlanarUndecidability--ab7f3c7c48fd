module

public import Undec.Core.Holant.Source.CodeGlueFoldFlagOrigin
public import Undec.Core.Holant.Source.ShapeOrientedInterfaceCarrier

/-!
# Named origins in the oriented substitution preparation

The oriented preparation is the dependent disjoint union of:

* the host with one vertex excised; and
* the gadget with its boundary order reversed.

This module names the three classes of flags which survive complete
interface closure and proves their exact origins in the original
host/gadget sum:

* ports at surviving host vertices;
* ports at gadget vertices;
* old host boundary flags.

Each port class also receives an explicit arity equation and a cyclic
predecessor equation.  Those are precisely the local facts needed to audit
the final rotation correspondence.

No suppression, pairing, component, Euler, genus, planarity, or dichotomy
statement is made here.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

open Undec.Core.Holant.Diagram

namespace ShapeCode

/-- Transporting a port along an equality of vertex indices does not
change its flag. -/
theorem portFlag_cast_vertex
    (code : ShapeCode)
    {first second : Fin code.vertexCount}
    (hequal : first = second)
    (port : Fin (code.arity second)) :
    code.portFlag first
        (Fin.cast
          (congrArg code.arity hequal).symm
          port) =
      code.portFlag second port := by
  subst second
  rfl

/-- The preparation vertex occupied by one surviving host vertex. -/
noncomputable def orientedHostPreparationVertex
    (host : ShapeCode)
    (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode)
    (hgadget : gadget.WellFormed)
    (hinterface :
      gadget.boundaryCount =
        host.arity removed)
    (vertex :
      {candidate : Fin host.vertexCount //
        candidate ≠ removed}) :
    Fin
      (orientedInterfacePreparation
        host hhost removed gadget hgadget
        hinterface).code.vertexCount :=
  Fin.castAdd gadget.reverseBoundary.vertexCount
    (host.survivingVertexEquiv
      removed vertex)

/-- A surviving host vertex has its original arity in the preparation. -/
theorem orientedHostPreparation_arity
    (host : ShapeCode)
    (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode)
    (hgadget : gadget.WellFormed)
    (hinterface :
      gadget.boundaryCount =
        host.arity removed)
    (vertex :
      {candidate : Fin host.vertexCount //
        candidate ≠ removed}) :
    (orientedInterfacePreparation
        host hhost removed gadget hgadget
        hinterface).code.arity
        (orientedHostPreparationVertex
          host hhost removed gadget hgadget
          hinterface vertex) =
      host.arity vertex.val := by
  let excised :=
    host.exciseVertex hhost removed
  let newVertex :=
    host.survivingVertexEquiv
      removed vertex
  have hinverse :
      (host.survivingVertexEquiv
        removed).symm newVertex =
        vertex :=
    (host.survivingVertexEquiv
      removed).symm_apply_apply vertex
  change
    (excised.disjointUnion
      gadget.reverseBoundary).arity
        (Fin.castAdd
          gadget.reverseBoundary.vertexCount
          newVertex) =
      host.arity vertex.val
  calc
    _ = excised.arity newVertex :=
      Undec.Core.Holant.Diagram.ShapeCode.disjointUnion_arity_castAdd
        excised gadget.reverseBoundary
        newVertex
    _ =
        host.arity
          ((host.survivingVertexEquiv
            removed).symm newVertex).val :=
      Undec.Core.Holant.Diagram.ShapeCode.exciseVertex_arity
        host hhost removed newVertex
    _ = host.arity vertex.val := by
      rw [hinverse]

/-- One original host port transported into the preparation's port type. -/
noncomputable def orientedHostPreparationPort
    (host : ShapeCode)
    (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode)
    (hgadget : gadget.WellFormed)
    (hinterface :
      gadget.boundaryCount =
        host.arity removed)
    (vertex :
      {candidate : Fin host.vertexCount //
        candidate ≠ removed})
    (port : Fin (host.arity vertex.val)) :
    Fin
      ((orientedInterfacePreparation
        host hhost removed gadget hgadget
        hinterface).code.arity
        (orientedHostPreparationVertex
          host hhost removed gadget hgadget
          hinterface vertex)) :=
  Fin.cast
    (orientedHostPreparation_arity
      host hhost removed gadget hgadget
      hinterface vertex).symm
    port

/-- A preparation host-port flag is exactly the initial host summand flag. -/
theorem orientedHostPreparation_portFlag
    (host : ShapeCode)
    (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode)
    (hgadget : gadget.WellFormed)
    (hinterface :
      gadget.boundaryCount =
        host.arity removed)
    (vertex :
      {candidate : Fin host.vertexCount //
        candidate ≠ removed})
    (port : Fin (host.arity vertex.val)) :
    (orientedInterfacePreparation
        host hhost removed gadget hgadget
        hinterface).code.portFlag
        (orientedHostPreparationVertex
          host hhost removed gadget hgadget
          hinterface vertex)
        (orientedHostPreparationPort
          host hhost removed gadget hgadget
          hinterface vertex port) =
      finSumFinEquiv
        (.inl
          (host.portFlag vertex.val port)) := by
  let excised :=
    host.exciseVertex hhost removed
  let reversed :=
    gadget.reverseBoundary
  let newVertex :=
    host.survivingVertexEquiv
      removed vertex
  have hinverse :
      (host.survivingVertexEquiv
        removed).symm newVertex =
        vertex :=
    (host.survivingVertexEquiv
      removed).symm_apply_apply vertex
  let expandedPort :
      Fin
        (host.arity
          ((host.survivingVertexEquiv
            removed).symm newVertex).val) :=
    Fin.cast
      (congrArg host.arity
        (congrArg Subtype.val
          hinverse).symm)
      port
  let excisedPort :
      Fin (excised.arity newVertex) :=
    Fin.cast
      (Undec.Core.Holant.Diagram.ShapeCode.exciseVertex_arity
        host hhost removed newVertex).symm
      expandedPort
  change
    (excised.disjointUnion reversed).portFlag
        (Fin.castAdd reversed.vertexCount
          newVertex)
        (Fin.cast
          (Undec.Core.Holant.Diagram.ShapeCode.disjointUnion_arity_castAdd
            excised reversed newVertex).symm
          excisedPort) =
      Fin.castAdd reversed.flagCount
        (host.portFlag vertex.val port)
  rw [
    Undec.Core.Holant.Diagram.ShapeCode.disjointUnion_portFlag_castAdd
  ]
  change
    Fin.castAdd reversed.flagCount
        (excised.portFlag newVertex
          excisedPort) =
      Fin.castAdd reversed.flagCount
        (host.portFlag vertex.val port)
  rw [
    Undec.Core.Holant.Diagram.ShapeCode.exciseVertex_portFlag
  ]
  have hvertex :
      ((host.survivingVertexEquiv
        removed).symm newVertex).val =
        vertex.val :=
    congrArg Subtype.val hinverse
  exact congrArg
    (Fin.castAdd reversed.flagCount)
    (portFlag_cast_vertex
      host hvertex port)

/-- Cyclic predecessor on a surviving host port has the corresponding
original host-port origin. -/
theorem orientedHostPreparation_portFlag_predecessor
    (host : ShapeCode)
    (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode)
    (hgadget : gadget.WellFormed)
    (hinterface :
      gadget.boundaryCount =
        host.arity removed)
    (vertex :
      {candidate : Fin host.vertexCount //
        candidate ≠ removed})
    (port : Fin (host.arity vertex.val)) :
    (orientedInterfacePreparation
        host hhost removed gadget hgadget
        hinterface).code.portFlag
        (orientedHostPreparationVertex
          host hhost removed gadget hgadget
          hinterface vertex)
        ((finRotate
          ((orientedInterfacePreparation
            host hhost removed gadget hgadget
            hinterface).code.arity
            (orientedHostPreparationVertex
              host hhost removed gadget hgadget
              hinterface vertex))).symm
          (orientedHostPreparationPort
            host hhost removed gadget hgadget
            hinterface vertex port)) =
      finSumFinEquiv
        (.inl
          (host.portFlag vertex.val
            ((finRotate
              (host.arity vertex.val)).symm
              port))) := by
  have hport :=
    Undec.Core.Holant.Source.Permutation.finRotate_symm_cast
      (orientedHostPreparation_arity
        host hhost removed gadget hgadget
        hinterface vertex).symm
      port
  change
    (orientedInterfacePreparation
        host hhost removed gadget hgadget
        hinterface).code.portFlag
        (orientedHostPreparationVertex
          host hhost removed gadget hgadget
          hinterface vertex)
        ((finRotate
          ((orientedInterfacePreparation
            host hhost removed gadget hgadget
            hinterface).code.arity
            (orientedHostPreparationVertex
              host hhost removed gadget hgadget
              hinterface vertex))).symm
          (Fin.cast
            (orientedHostPreparation_arity
              host hhost removed gadget hgadget
              hinterface vertex).symm
            port)) =
      _
  rw [hport]
  exact
    orientedHostPreparation_portFlag
      host hhost removed gadget hgadget
      hinterface vertex
      ((finRotate
        (host.arity vertex.val)).symm port)

/-- The preparation vertex occupied by one gadget vertex. -/
noncomputable def orientedGadgetPreparationVertex
    (host : ShapeCode)
    (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode)
    (hgadget : gadget.WellFormed)
    (hinterface :
      gadget.boundaryCount =
        host.arity removed)
    (vertex : Fin gadget.vertexCount) :
    Fin
      (orientedInterfacePreparation
        host hhost removed gadget hgadget
        hinterface).code.vertexCount :=
  Fin.natAdd
    (host.exciseVertex hhost removed).vertexCount
    (Fin.cast
      (by rfl)
      vertex)

/-- A gadget vertex has its original arity in the preparation. -/
theorem orientedGadgetPreparation_arity
    (host : ShapeCode)
    (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode)
    (hgadget : gadget.WellFormed)
    (hinterface :
      gadget.boundaryCount =
        host.arity removed)
    (vertex : Fin gadget.vertexCount) :
    (orientedInterfacePreparation
        host hhost removed gadget hgadget
        hinterface).code.arity
        (orientedGadgetPreparationVertex
          host hhost removed gadget hgadget
          hinterface vertex) =
      gadget.arity vertex := by
  change
    ((host.exciseVertex hhost removed).disjointUnion
      gadget.reverseBoundary).arity
        (Fin.natAdd
          (host.exciseVertex hhost removed).vertexCount
          (Fin.cast (by rfl) vertex)) =
      gadget.arity vertex
  calc
    _ =
        gadget.reverseBoundary.arity
          (Fin.cast (by rfl) vertex) :=
      Undec.Core.Holant.Diagram.ShapeCode.disjointUnion_arity_natAdd
        (host.exciseVertex hhost removed)
        gadget.reverseBoundary
        (Fin.cast (by rfl) vertex)
    _ = gadget.arity vertex := by
      rfl

/-- One original gadget port transported into the preparation's port type. -/
noncomputable def orientedGadgetPreparationPort
    (host : ShapeCode)
    (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode)
    (hgadget : gadget.WellFormed)
    (hinterface :
      gadget.boundaryCount =
        host.arity removed)
    (vertex : Fin gadget.vertexCount)
    (port : Fin (gadget.arity vertex)) :
    Fin
      ((orientedInterfacePreparation
        host hhost removed gadget hgadget
        hinterface).code.arity
        (orientedGadgetPreparationVertex
          host hhost removed gadget hgadget
          hinterface vertex)) :=
  Fin.cast
    (orientedGadgetPreparation_arity
      host hhost removed gadget hgadget
      hinterface vertex).symm
    port

/-- A preparation gadget-port flag is exactly the initial gadget summand
flag. -/
theorem orientedGadgetPreparation_portFlag
    (host : ShapeCode)
    (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode)
    (hgadget : gadget.WellFormed)
    (hinterface :
      gadget.boundaryCount =
        host.arity removed)
    (vertex : Fin gadget.vertexCount)
    (port : Fin (gadget.arity vertex)) :
    (orientedInterfacePreparation
        host hhost removed gadget hgadget
        hinterface).code.portFlag
        (orientedGadgetPreparationVertex
          host hhost removed gadget hgadget
          hinterface vertex)
        (orientedGadgetPreparationPort
          host hhost removed gadget hgadget
          hinterface vertex port) =
      finSumFinEquiv
        (.inr
          (gadget.portFlag vertex port)) := by
  let excised :=
    host.exciseVertex hhost removed
  let reversed :=
    gadget.reverseBoundary
  let reversedVertex :
      Fin reversed.vertexCount :=
    Fin.cast (by rfl) vertex
  let reversedPort :
      Fin (reversed.arity reversedVertex) :=
    Fin.cast (by rfl) port
  change
    (excised.disjointUnion reversed).portFlag
        (Fin.natAdd excised.vertexCount
          reversedVertex)
        (Fin.cast
          (Undec.Core.Holant.Diagram.ShapeCode.disjointUnion_arity_natAdd
            excised reversed reversedVertex).symm
          reversedPort) =
      Fin.natAdd excised.flagCount
        (gadget.portFlag vertex port)
  rw [
    Undec.Core.Holant.Diagram.ShapeCode.disjointUnion_portFlag_natAdd
  ]
  rfl

/-- Cyclic predecessor on a gadget port has the corresponding original
gadget-port origin. -/
theorem orientedGadgetPreparation_portFlag_predecessor
    (host : ShapeCode)
    (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode)
    (hgadget : gadget.WellFormed)
    (hinterface :
      gadget.boundaryCount =
        host.arity removed)
    (vertex : Fin gadget.vertexCount)
    (port : Fin (gadget.arity vertex)) :
    (orientedInterfacePreparation
        host hhost removed gadget hgadget
        hinterface).code.portFlag
        (orientedGadgetPreparationVertex
          host hhost removed gadget hgadget
          hinterface vertex)
        ((finRotate
          ((orientedInterfacePreparation
            host hhost removed gadget hgadget
            hinterface).code.arity
            (orientedGadgetPreparationVertex
              host hhost removed gadget hgadget
              hinterface vertex))).symm
          (orientedGadgetPreparationPort
            host hhost removed gadget hgadget
            hinterface vertex port)) =
      finSumFinEquiv
        (.inr
          (gadget.portFlag vertex
            ((finRotate
              (gadget.arity vertex)).symm
              port))) := by
  have hport :=
    Undec.Core.Holant.Source.Permutation.finRotate_symm_cast
      (orientedGadgetPreparation_arity
        host hhost removed gadget hgadget
        hinterface vertex).symm
      port
  change
    (orientedInterfacePreparation
        host hhost removed gadget hgadget
        hinterface).code.portFlag
        (orientedGadgetPreparationVertex
          host hhost removed gadget hgadget
          hinterface vertex)
        ((finRotate
          ((orientedInterfacePreparation
            host hhost removed gadget hgadget
            hinterface).code.arity
            (orientedGadgetPreparationVertex
              host hhost removed gadget hgadget
              hinterface vertex))).symm
          (Fin.cast
            (orientedGadgetPreparation_arity
              host hhost removed gadget hgadget
              hinterface vertex).symm
            port)) =
      _
  rw [hport]
  exact
    orientedGadgetPreparation_portFlag
      host hhost removed gadget hgadget
      hinterface vertex
      ((finRotate
        (gadget.arity vertex)).symm port)

/-- A preparation outer-boundary flag is exactly the corresponding
original host boundary flag. -/
theorem orientedInterfacePreparation_outerBoundaryFlag
    (host : ShapeCode)
    (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode)
    (hgadget : gadget.WellFormed)
    (hinterface :
      gadget.boundaryCount =
        host.arity removed)
    (boundary : Fin host.boundaryCount) :
    (orientedInterfacePreparation
        host hhost removed gadget hgadget
        hinterface).code.boundaryFlag
        (Undec.Core.Holant.Source.ShapeCode.InterfaceCode.outerBoundaryPosition
          (orientedInterfacePreparation
            host hhost removed gadget hgadget
            hinterface)
          boundary) =
      finSumFinEquiv
        (.inl
          (host.boundaryFlag boundary)) := by
  let excised :=
    host.exciseVertex hhost removed
  let reversed :=
    gadget.reverseBoundary
  change
    (excised.disjointUnion reversed).boundaryFlag
        (Fin.castAdd reversed.boundaryCount
          (Fin.castAdd
            (host.arity removed)
            boundary)) =
      Fin.castAdd gadget.flagCount
        (host.boundaryFlag boundary)
  change
    (excised.disjointUnion reversed).boundaryFlag
        (Fin.castAdd reversed.boundaryCount
          (Fin.castAdd
            (host.arity removed)
            boundary)) =
      Fin.castAdd reversed.flagCount
        (host.boundaryFlag boundary)
  rw [
    Undec.Core.Holant.Diagram.ShapeCode.disjointUnion_boundaryFlag_castAdd,
    Undec.Core.Holant.Diagram.ShapeCode.exciseVertex_boundaryFlag_old
  ]

end ShapeCode

end Undec.Core.Holant.Source
