module

public import Undec.Core.Holant.Problem.PlanarPottsOpenShapeColouring
public import Undec.Core.Holant.Source.PermutationSigmaOrbit

/-!
# Vertex colours recovered from open-shape flag colours

An actual open map colouring assigns a colour to every flag. The internal
rotation law forces the flags of each occupied vertex to have one colour.
This module extracts that fact without identifying independent boundary
ports. The nonempty-port hypothesis below is explicit: an isolated
zero-arity vertex has no flag whose colour can be recovered.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open Undec.Core.Holant.Diagram

/-- Invariance under cyclic predecessor makes a colour table constant on
every finite port cycle, including the singleton cycle. -/
theorem finRotate_symm_invariant_constant
    {n : ℕ} (colour : Fin n → Fin 3)
    (hinvariant : ∀ port,
      colour ((finRotate n).symm port) = colour port)
    (first second : Fin n) :
    colour first = colour second := by
  let rotate : Equiv.Perm (Fin n) := (finRotate n)⁻¹
  have hstep : ∀ port, colour (rotate port) = colour port :=
    hinvariant
  have hpow : ∀ count : ℕ, ∀ port : Fin n,
      colour ((rotate ^ count) port) = colour port := by
    intro count
    induction count with
    | zero => intro port; simp
    | succ count ih =>
        intro port
        rw [pow_succ]
        simpa only [Equiv.Perm.mul_apply] using
          (ih (rotate port)).trans (hstep port)
  obtain ⟨count, hcount⟩ :=
    (Undec.Core.Holant.Source.Permutation.finRotate_symm_sameCycle
      first second).exists_nat_pow_eq
  change (rotate ^ count) first = second at hcount
  rw [← hcount, hpow]

/-- Two flags at one internal vertex have equal colours under the open
shape's internal rotation law. -/
theorem openShapeProperThreeColouring_portColour_eq
    (code : ShapeCode)
    (colour : Fin code.flagCount → Fin 3)
    (hproper : OpenShapeProperThreeColouring code colour)
    (vertex : Fin code.vertexCount)
    (first second : Fin (code.arity vertex)) :
    colour (code.portFlag vertex first) =
      colour (code.portFlag vertex second) := by
  exact finRotate_symm_invariant_constant
    (fun port => colour (code.portFlag vertex port))
    (hproper.1 vertex) first second

/-- Choose one actual flag at every nonempty internal vertex. -/
noncomputable def openShapeVertexColour
    (code : ShapeCode)
    (hnonempty : ∀ vertex : Fin code.vertexCount,
      Nonempty (Fin (code.arity vertex)))
    (colour : Fin code.flagCount → Fin 3) :
    Fin code.vertexCount → Fin 3 :=
  fun vertex =>
    colour (code.portFlag vertex
      (Classical.choice (hnonempty vertex)))

/-- Every actual internal flag has exactly the extracted vertex colour. -/
theorem openShapeProperThreeColouring_port_eq_vertexColour
    (code : ShapeCode)
    (hnonempty : ∀ vertex : Fin code.vertexCount,
      Nonempty (Fin (code.arity vertex)))
    (colour : Fin code.flagCount → Fin 3)
    (hproper : OpenShapeProperThreeColouring code colour)
    (vertex : Fin code.vertexCount)
    (port : Fin (code.arity vertex)) :
    colour (code.portFlag vertex port) =
      openShapeVertexColour code hnonempty colour vertex := by
  exact openShapeProperThreeColouring_portColour_eq
    code colour hproper vertex port
      (Classical.choice (hnonempty vertex))

/-- Recover a coloured flag from its actual attachment: an internal
vertex colour or that boundary position's independent colour. -/
theorem openShapeProperThreeColouring_flag_eq_attachmentColour
    (code : ShapeCode) (hwell : code.WellFormed)
    (hnonempty : ∀ vertex : Fin code.vertexCount,
      Nonempty (Fin (code.arity vertex)))
    (colour : Fin code.flagCount → Fin 3)
    (hproper : OpenShapeProperThreeColouring code colour)
    (flag : Fin code.flagCount) :
    colour flag =
      (code.attach flag).elim
        (openShapeVertexColour code hnonempty colour)
        (fun boundary => colour (code.boundaryFlag boundary)) := by
  cases hattach : code.attach flag with
  | inl vertex =>
      obtain ⟨port, hport⟩ :=
        hwell.portFlag_complete vertex flag hattach
      rw [← hport]
      simpa [hwell.attach_portFlag] using
        openShapeProperThreeColouring_port_eq_vertexColour
          code hnonempty colour hproper vertex port
  | inr boundary =>
      have hflag := hwell.boundaryFlag_complete
        boundary flag hattach
      rw [hflag]
      simp

/-- Vertex-colour extraction is a left inverse to attaching a vertex
colour and an independent boundary colour to every flag. -/
theorem openShapeVertexColour_attachmentColour_eq
    (code : ShapeCode) (hwell : code.WellFormed)
    (hnonempty : ∀ vertex : Fin code.vertexCount,
      Nonempty (Fin (code.arity vertex)))
    (vertexColour : Fin code.vertexCount → Fin 3)
    (boundaryColour : Fin code.boundaryCount → Fin 3) :
    openShapeVertexColour code hnonempty
      (fun flag => (code.attach flag).elim
        vertexColour boundaryColour) = vertexColour := by
  funext vertex
  change (code.attach (code.portFlag vertex
      (Classical.choice (hnonempty vertex)))).elim
        vertexColour boundaryColour = vertexColour vertex
  rw [hwell.attach_portFlag]
  rfl

/-- Independent boundary colours are also recovered exactly. -/
theorem openShapeBoundaryColour_attachmentColour_eq
    (code : ShapeCode) (hwell : code.WellFormed)
    (vertexColour : Fin code.vertexCount → Fin 3)
    (boundaryColour : Fin code.boundaryCount → Fin 3) :
    (fun boundary =>
      (code.attach (code.boundaryFlag boundary)).elim
        vertexColour boundaryColour) = boundaryColour := by
  funext boundary
  rw [hwell.attach_boundaryFlag]
  rfl

end Undec.Core.Holant.Problem
