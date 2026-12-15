module

public import Undec.Core.Holant.Diagram.CodeOrientedSubstitutionArity
public import Undec.Core.Holant.Diagram.CodeGlueFoldPortFlagEmbedding

/-!
# Vertex port origins in oriented dependent substitution

These equations identify final vertex ports under the actual interface
fold with the old host or gadget flags in the prepared disjoint sum.
They are the typed source of the physical-edge transport required for
connectedness of a clause-disc replacement.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.ShapeCode

set_option maxRecDepth 4096

variable (host : ShapeCode) (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode) (hgadget : gadget.WellFormed)
    (hinterface : gadget.boundaryCount = host.arity removed)

/-- Prepare the interface for substitution after reversing the gadget boundary. -/
noncomputable def preparedOrientedSubstitution :
    InterfaceCode host.boundaryCount (host.arity removed) :=
  host.prepareSubstitution hhost removed gadget.reverseBoundary
    (gadget.reverseBoundary_wellFormed hgadget) hinterface

/-- A final gadget port originates at the same gadget flag in the
right-hand block of the prepared disjoint union. -/
theorem substituteReversedBoundary_gadgetPort_origin
    (vertex : Fin gadget.vertexCount)
    (port : Fin (gadget.arity vertex)) :
    (preparedOrientedSubstitution host hhost removed gadget hgadget hinterface).closeFlagEmbedding
        (host.arity removed)
        ((host.substituteReversedBoundary hhost removed
          gadget hgadget hinterface).portFlag
          (Fin.cast
            (host.substituteReversedBoundary_vertexCount hhost removed
              gadget hgadget hinterface).symm
            (Fin.natAdd (host.vertexCount - 1) vertex))
          (Fin.cast
            (host.substituteReversedBoundary_arity_gadget hhost removed
              gadget hgadget hinterface vertex).symm port)) =
      Fin.natAdd host.flagCount (gadget.portFlag vertex port) := by
  let input := preparedOrientedSubstitution
    host hhost removed gadget hgadget hinterface
  have hport := input.closeFlagEmbedding_portFlag
    (host.arity removed)
    (Fin.cast
      (host.substituteReversedBoundary_vertexCount hhost removed
        gadget hgadget hinterface).symm
      (Fin.natAdd (host.vertexCount - 1) vertex))
    (Fin.cast
      (host.substituteReversedBoundary_arity_gadget hhost removed
        gadget hgadget hinterface vertex).symm port)
  change input.closeFlagEmbedding (host.arity removed)
      ((input.close (host.arity removed)).code.portFlag
        (Fin.cast
          (host.substituteReversedBoundary_vertexCount hhost removed
            gadget hgadget hinterface).symm
          (Fin.natAdd (host.vertexCount - 1) vertex))
        (Fin.cast
          (host.substituteReversedBoundary_arity_gadget hhost removed
            gadget hgadget hinterface vertex).symm port)) = _
  rw [hport]
  change ((host.exciseVertex hhost removed).disjointUnion
      gadget.reverseBoundary).portFlag
        (Fin.natAdd (host.vertexCount - 1) vertex)
        (Fin.cast
          (disjointUnion_arity_natAdd
            (host.exciseVertex hhost removed)
            gadget.reverseBoundary vertex).symm port) = _
  simp [disjointUnion, rightPort, unionArity,
    reverseBoundary, relabelBoundary]
  congr 1

/-- A surviving host port originates at its old host flag in the
left-hand block of the prepared disjoint union. -/
theorem substituteReversedBoundary_hostPort_origin
    (vertex : Fin host.vertexCount) (hne : vertex ≠ removed)
    (port : Fin (host.arity vertex)) :
    (preparedOrientedSubstitution host hhost removed gadget hgadget hinterface).closeFlagEmbedding
        (host.arity removed)
        ((host.substituteReversedBoundary hhost removed
          gadget hgadget hinterface).portFlag
          (Fin.cast
            (host.substituteReversedBoundary_vertexCount hhost removed
              gadget hgadget hinterface).symm
            (Fin.castAdd gadget.vertexCount
              (host.survivingVertexEquiv removed ⟨vertex, hne⟩)))
          (Fin.cast
            (host.substituteReversedBoundary_arity_original hhost removed
              gadget hgadget hinterface vertex hne).symm port)) =
      Fin.castAdd gadget.flagCount (host.portFlag vertex port) := by
  let input := preparedOrientedSubstitution
    host hhost removed gadget hgadget hinterface
  have hport := input.closeFlagEmbedding_portFlag
    (host.arity removed)
    (Fin.cast
      (host.substituteReversedBoundary_vertexCount hhost removed
        gadget hgadget hinterface).symm
      (Fin.castAdd gadget.vertexCount
        (host.survivingVertexEquiv removed ⟨vertex, hne⟩)))
    (Fin.cast
      (host.substituteReversedBoundary_arity_original hhost removed
        gadget hgadget hinterface vertex hne).symm port)
  change input.closeFlagEmbedding (host.arity removed)
      ((input.close (host.arity removed)).code.portFlag
        (Fin.cast
          (host.substituteReversedBoundary_vertexCount hhost removed
            gadget hgadget hinterface).symm
          (Fin.castAdd gadget.vertexCount
            (host.survivingVertexEquiv removed ⟨vertex, hne⟩)))
        (Fin.cast
          (host.substituteReversedBoundary_arity_original hhost removed
            gadget hgadget hinterface vertex hne).symm port)) = _
  rw [hport]
  have hcompressedArity :
      (host.exciseVertex hhost removed).arity
          (host.survivingVertexEquiv removed ⟨vertex, hne⟩) =
        host.arity vertex := by
    simpa only [Equiv.symm_apply_apply] using
      (host.exciseVertex_arity hhost removed
        (host.survivingVertexEquiv removed ⟨vertex, hne⟩))
  change ((host.exciseVertex hhost removed).disjointUnion
      gadget.reverseBoundary).portFlag
        (Fin.castAdd gadget.vertexCount
          (host.survivingVertexEquiv removed ⟨vertex, hne⟩))
        (Fin.cast
          (disjointUnion_arity_castAdd
            (host.exciseVertex hhost removed)
            gadget.reverseBoundary
            (host.survivingVertexEquiv removed ⟨vertex, hne⟩)).symm
          (Fin.cast hcompressedArity.symm port)) = _
  simp [disjointUnion, leftPort, unionArity,
    reverseBoundary, relabelBoundary]
  change (host.exciseVertex hhost removed).portFlag
      (host.survivingVertexEquiv removed ⟨vertex, hne⟩)
      (Fin.cast hcompressedArity.symm port) = host.portFlag vertex port
  have hsame : host.arity vertex =
      host.arity
        ((host.survivingVertexEquiv removed).symm
          (host.survivingVertexEquiv removed ⟨vertex, hne⟩)).val := by
    simp
  have h := host.exciseVertex_portFlag hhost removed
    (host.survivingVertexEquiv removed ⟨vertex, hne⟩)
    (Fin.cast hsame port)
  convert h using 1
  · apply Fin.ext
    rfl
  · have hvertex :
        ((host.survivingVertexEquiv removed).symm
          (host.survivingVertexEquiv removed ⟨vertex, hne⟩)).val =
          vertex := by
      exact congrArg Subtype.val
        ((host.survivingVertexEquiv removed).symm_apply_apply
          ⟨vertex, hne⟩)
    have hslot :
        (⟨_, Fin.cast hsame port⟩ :
          Σ v : Fin host.vertexCount, Fin (host.arity v)) =
          ⟨vertex, port⟩ := by
      apply Sigma.ext hvertex
      apply (Fin.heq_ext_iff (congrArg host.arity hvertex)).2
      rfl
    exact (congrArg
      (fun slot : Σ v : Fin host.vertexCount, Fin (host.arity v) =>
        host.portFlag slot.1 slot.2) hslot).symm

end Undec.Core.Holant.Diagram.ShapeCode
