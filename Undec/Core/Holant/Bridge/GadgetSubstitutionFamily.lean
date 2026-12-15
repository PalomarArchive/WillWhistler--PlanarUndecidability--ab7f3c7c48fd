module

public import Undec.Core.Holant.Bridge.GadgetForeignScan

/-!
# A fixed family of actual replacements for adjoined labels

Each replacement depends only on a label and its arity, not on the host
instance. Its gadget has a base-palette planarity certificate, a boundary
side certificate, a nonzero scalar, and an exact reversed-port tensor law.
The resulting one-step operation preserves the extended-palette plane code
and strictly decreases the number of foreign labels.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Diagram

/-- A closed, certified planar code over one fixed palette. -/
structure ClosedPalettePlaneCode
    {K : Type} {d : ℕ} (palette : Palette K d) where
  code : LabelledCode (fun _ => Bool × ℕ)
  plane : PalettePlaneCode palette code
  closed : code.shape.boundaryCount = 0

/-- A fixed actual planar gadget for one adjoined signature, including
the exact projective scalar and the host-side boundary condition. -/
structure AdjoinedGadgetRealization
    {d : ℕ} (P : Presentation d)
    (newLeft newRight : List (Statement.Signature P.K d))
    (arity : ℕ) (label : Bool × ℕ) where
  gadget : LabelledCode (fun _ => Bool × ℕ)
  plane : PalettePlaneCode P.palette gadget
  interfaceEq : gadget.shape.boundaryCount = arity
  boundary : BoundaryMeetsSide gadget label.1
  scalar : P.K
  scalar_ne_zero : scalar ≠ 0
  realizes : ∀ ports : Fin arity → Fin d,
    (gadget.denote plane.wellFormed
      (closedPaletteSignature P.palette)).evaluate
        ((ports ∘ finCongr interfaceEq) ∘ Fin.revPerm) =
      scalar *
        closedPaletteSignature
          (P.palette.extend newLeft newRight)
          arity label ports

/-- Every adjoined label has one fixed planar realization over the base
palette. A future machine compiler will read this finite family as data. -/
structure FixedPaletteSubstitution
    {d : ℕ} (P : Presentation d)
    (newLeft newRight : List (Statement.Signature P.K d)) where
  realization :
    ∀ (arity : ℕ) (label : Bool × ℕ),
      PaletteLabelValid
        (P.palette.extend newLeft newRight) arity label →
      IsForeignLabel P.palette label →
      AdjoinedGadgetRealization
        P newLeft newRight arity label

namespace ClosedPalettePlaneCode

/-- The closed gadget's exact tensor value, with free circles retained. -/
def diagramValue
    {K : Type} [CommSemiring K] {d : ℕ}
    {palette : Palette K d}
    (host : ClosedPalettePlaneCode palette) : K :=
  (host.code.denote host.plane.wellFormed
    (closedPaletteSignature palette)).evaluate
      (fun boundary => Fin.elim0
        (Fin.cast host.closed boundary))

/-- Recover an official planar Holant query from a closed palette code. -/
def recoveredInput
    {d : ℕ} (P : Presentation d)
    (host : ClosedPalettePlaneCode P.palette) : PlaneInput P :=
  host.plane.recoveredPlaneInput P host.code host.closed

/-- The physical diagram value includes exactly its free-circle factor. -/
theorem diagramValue_eq_recoveredInput
    {d : ℕ} (P : Presentation d)
    (host : ClosedPalettePlaneCode P.palette) :
    host.diagramValue =
      (d : P.K) ^ host.code.shape.circles *
        planarHolantTarget P (host.recoveredInput P) := by
  exact host.plane.recoveredPlaneInput_evaluate
    P host.code host.closed

variable {d : ℕ} (P : Presentation d)
variable (newLeft newRight : List (Statement.Signature P.K d))

/-- The fixed replacement chosen for a selected foreign host vertex. -/
noncomputable def replacement
    (family : FixedPaletteSubstitution P newLeft newRight)
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight))
    (removed : Fin host.code.shape.vertexCount)
    (hforeign : IsForeignLabel P.palette
      (host.code.signatureCode removed)) :
    AdjoinedGadgetRealization P newLeft newRight
      (host.code.shape.arity removed)
      (host.code.signatureCode removed) :=
  family.realization _ _
    (host.plane.colorConsistent.1 removed) hforeign

/-- Assemble the checked insertion input from the host and the fixed
replacement, with its boundary width equality as the interface proof. -/
noncomputable def replacementInput
    (family : FixedPaletteSubstitution P newLeft newRight)
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight))
    (removed : Fin host.code.shape.vertexCount)
    (hforeign : IsForeignLabel P.palette
      (host.code.signatureCode removed)) :
    LabelledCode.ValidOrientedInsertionInputDependent
      (fun _ => Bool × ℕ) :=
  let replacement :=
    host.replacement P newLeft newRight family removed hforeign
  { host := host.code
    gadget := replacement.gadget
    hostWellFormed := host.plane.wellFormed
    gadgetWellFormed := replacement.plane.wellFormed
    removed := removed
    interfaceEq := replacement.interfaceEq }

/-- The replacement gadget also satisfies the larger palette's local
certificate, since all of its labels come from the base palette. -/
theorem replacement_extendedPlane
    (family : FixedPaletteSubstitution P newLeft newRight)
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight))
    (removed : Fin host.code.shape.vertexCount)
    (hforeign : IsForeignLabel P.palette
      (host.code.signatureCode removed)) :
    PalettePlaneCode (P.palette.extend newLeft newRight)
      (host.replacement P newLeft newRight family
        removed hforeign).gadget := by
  let replacement :=
    host.replacement P newLeft newRight family removed hforeign
  exact {
    wellFormed := replacement.plane.wellFormed
    planar := replacement.plane.planar
    colorConsistent :=
      ⟨PaletteSupported.extend P.palette newLeft newRight
          replacement.gadget replacement.plane.colorConsistent.1,
        replacement.plane.colorConsistent.2⟩ }

/-- One foreign-label replacement stays inside the closed planar
extended-palette class. -/
noncomputable def replaceForeign
    (family : FixedPaletteSubstitution P newLeft newRight)
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight))
    (removed : Fin host.code.shape.vertexCount)
    (hforeign : IsForeignLabel P.palette
      (host.code.signatureCode removed)) :
    ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight) :=
  let input := host.replacementInput P newLeft newRight
    family removed hforeign
  let replacement := host.replacement P newLeft newRight
    family removed hforeign
  let houtput := PalettePlaneCode.insertOrientedDependent_closed
    (P.palette.extend newLeft newRight) input
    host.plane
    (host.replacement_extendedPlane P newLeft newRight
      family removed hforeign)
    host.closed replacement.boundary
  ⟨LabelledCode.insertOrientedDependent input,
    houtput.1, houtput.2⟩

/-- The exact foreign-label count decreases after one fixed replacement. -/
theorem replaceForeign_count_lt
    (family : FixedPaletteSubstitution P newLeft newRight)
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight))
    (removed : Fin host.code.shape.vertexCount)
    (hforeign : IsForeignLabel P.palette
      (host.code.signatureCode removed)) :
    foreignVertexCount P.palette
        (host.replaceForeign P newLeft newRight
          family removed hforeign).code <
      foreignVertexCount P.palette host.code := by
  let input := host.replacementInput P newLeft newRight
    family removed hforeign
  let replacement := host.replacement P newLeft newRight
    family removed hforeign
  exact foreignVertexCount_insert_lt P.palette input hforeign
    replacement.plane.colorConsistent.1

/-- One replacement scales the closed diagram value by its fixed
projective scalar. Other adjoined labels may remain in the host and output. -/
theorem replaceForeign_diagramValue
    (family : FixedPaletteSubstitution P newLeft newRight)
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight))
    (removed : Fin host.code.shape.vertexCount)
    (hforeign : IsForeignLabel P.palette
      (host.code.signatureCode removed)) :
    (host.replaceForeign P newLeft newRight
        family removed hforeign).diagramValue =
      (host.replacement P newLeft newRight
        family removed hforeign).scalar *
        host.diagramValue := by
  let replacement := host.replacement P newLeft newRight
    family removed hforeign
  let input := host.replacementInput P newLeft newRight
    family removed hforeign
  let output := host.replaceForeign P newLeft newRight
    family removed hforeign
  have hdecoder := PaletteSupported.denote_extend
    P.palette newLeft newRight replacement.gadget
      replacement.plane.wellFormed
      replacement.plane.colorConsistent.1
  have hrealizes :
      ∀ ports : Fin (input.host.shape.arity input.removed) → Fin d,
        (input.gadget.denote input.gadgetWellFormed
          (closedPaletteSignature
            (P.palette.extend newLeft newRight))).evaluate
              ((ports ∘ finCongr input.interfaceEq) ∘
                Fin.revPerm) =
          replacement.scalar *
            closedPaletteSignature
              (P.palette.extend newLeft newRight)
              (input.host.shape.arity input.removed)
              (input.host.signatureCode input.removed) ports := by
    intro ports
    change (replacement.gadget.denote
        replacement.plane.wellFormed
        (closedPaletteSignature
          (P.palette.extend newLeft newRight))).evaluate
            ((ports ∘ finCongr replacement.interfaceEq) ∘
              Fin.revPerm) =
      replacement.scalar *
        closedPaletteSignature
          (P.palette.extend newLeft newRight)
          (host.code.shape.arity removed)
          (host.code.signatureCode removed) ports
    rw [hdecoder]
    exact replacement.realizes ports
  let outputAssignment : Fin output.code.shape.boundaryCount → Fin d :=
    fun boundary => Fin.elim0
      (Fin.cast output.closed boundary)
  let hostAssignment : Fin host.code.shape.boundaryCount → Fin d :=
    fun boundary => Fin.elim0
      (Fin.cast host.closed boundary)
  have hsem :=
    LabelledCode.evaluate_denote_insertOrientedDependent_eq_mul_of_realizesSignature
      input (closedPaletteSignature
        (P.palette.extend newLeft newRight))
      replacement.scalar hrealizes outputAssignment
  have hsem' :
      ((LabelledCode.insertOrientedDependent input).denote
        (LabelledCode.insertOrientedDependent_wellFormed input)
        (closedPaletteSignature
          (P.palette.extend newLeft newRight))).evaluate
          outputAssignment =
        replacement.scalar *
          (input.host.denote input.hostWellFormed
            (closedPaletteSignature
              (P.palette.extend newLeft newRight))).evaluate
                hostAssignment := by
    convert hsem using 1
    congr 1
  convert hsem' using 1 <;> rfl

/-- A closed extended-palette code with no foreign labels is a genuine
closed source-palette code with the same physical shape. -/
def baseOfZeroForeign
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight))
    (hzero : foreignVertexCount P.palette host.code = 0) :
    ClosedPalettePlaneCode P.palette :=
  { code := host.code
    plane :=
      { wellFormed := host.plane.wellFormed
        planar := host.plane.planar
        colorConsistent :=
          ⟨PaletteSupported.of_extend_of_foreignVertexCount_zero
              P.palette newLeft newRight host.code
              host.plane.colorConsistent.1 hzero,
            host.plane.colorConsistent.2⟩ }
    closed := host.closed }

/-- The final zero-foreign reinterpretation changes no tensor value. -/
theorem baseOfZeroForeign_diagramValue
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight))
    (hzero : foreignVertexCount P.palette host.code = 0) :
    (host.baseOfZeroForeign P newLeft newRight hzero).diagramValue =
      host.diagramValue := by
  have hsupport :=
    PaletteSupported.of_extend_of_foreignVertexCount_zero
      P.palette newLeft newRight host.code
      host.plane.colorConsistent.1 hzero
  have hdecoder := PaletteSupported.denote_extend
    P.palette newLeft newRight host.code
      host.plane.wellFormed hsupport
  simp only [diagramValue, baseOfZeroForeign]
  rw [hdecoder]
  congr 1

end ClosedPalettePlaneCode

/-- The semantic output of eliminating every adjoined-label occurrence.
The correction is a nonzero exact field element; later machine work must
compute its coordinate word with polynomial bit cost. -/
structure GadgetEliminationResult
    {d : ℕ} (P : Presentation d)
    (newLeft newRight : List (Statement.Signature P.K d))
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight)) where
  final : ClosedPalettePlaneCode P.palette
  correction : P.K
  correction_ne_zero : correction ≠ 0
  factors : List P.K
  correction_eq_prod : correction = factors.prod
  factors_length : factors.length =
    foreignVertexCount P.palette host.code
  value_eq : host.diagramValue = correction * final.diagramValue

/-- Repeated semantic substitution terminates by the number of foreign
physical vertex labels. Every step uses one of the fixed realizations,
and the accumulated projective correction stays nonzero. -/
noncomputable def eliminateForeignLabels
    {d : ℕ} (P : Presentation d)
    (newLeft newRight : List (Statement.Signature P.K d))
    (family : FixedPaletteSubstitution P newLeft newRight)
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight)) :
    GadgetEliminationResult P newLeft newRight host := by
  classical
  by_cases hzero : foreignVertexCount P.palette host.code = 0
  · let final := host.baseOfZeroForeign
      P newLeft newRight hzero
    refine { final := final
             correction := 1
             correction_ne_zero := one_ne_zero
             factors := []
             correction_eq_prod := by simp
             factors_length := by simp [hzero]
             value_eq := ?_ }
    simpa only [one_mul, final] using
      (host.baseOfZeroForeign_diagramValue
        P newLeft newRight hzero).symm
  · have hpositive :
        0 < foreignVertexCount P.palette host.code :=
      Nat.pos_of_ne_zero hzero
    let removed := firstForeignVertex P.palette host.code hpositive
    have hforeign : IsForeignLabel P.palette
        (host.code.signatureCode removed) :=
      firstForeignVertex_foreign P.palette host.code hpositive
    let next := host.replaceForeign P newLeft newRight
      family removed hforeign
    have hlt : foreignVertexCount P.palette next.code <
        foreignVertexCount P.palette host.code :=
      host.replaceForeign_count_lt P newLeft newRight
        family removed hforeign
    let result := eliminateForeignLabels
      P newLeft newRight family next
    let replacement := host.replacement
      P newLeft newRight family removed hforeign
    refine { final := result.final
             correction := replacement.scalar⁻¹ * result.correction
             correction_ne_zero :=
               mul_ne_zero
                 (inv_ne_zero replacement.scalar_ne_zero)
                 result.correction_ne_zero
             factors := replacement.scalar⁻¹ :: result.factors
             correction_eq_prod := by
               simp [result.correction_eq_prod]
             factors_length := ?_
             value_eq := ?_ }
    · have hcount := foreignVertexCount_insert_add_one
        P.palette
        (host.replacementInput P newLeft newRight
          family removed hforeign)
        hforeign replacement.plane.colorConsistent.1
      change foreignVertexCount P.palette next.code + 1 =
        foreignVertexCount P.palette host.code at hcount
      simp only [List.length_cons, result.factors_length]
      omega
    have hstep : next.diagramValue =
        replacement.scalar * host.diagramValue :=
      host.replaceForeign_diagramValue
        P newLeft newRight family removed hforeign
    calc
      host.diagramValue =
          replacement.scalar⁻¹ *
            (replacement.scalar * host.diagramValue) := by
        simp [replacement.scalar_ne_zero]
      _ = replacement.scalar⁻¹ * next.diagramValue := by
        rw [hstep]
      _ = replacement.scalar⁻¹ *
          (result.correction * result.final.diagramValue) := by
        rw [result.value_eq]
      _ = (replacement.scalar⁻¹ * result.correction) *
          result.final.diagramValue := by
        rw [mul_assoc]
termination_by foreignVertexCount P.palette host.code
decreasing_by
  all_goals exact hlt

/-- The complete semantic substitution equation at the official planar
Holant query interface, with all free-circle factors explicit. -/
theorem eliminateForeignLabels_query_value
    {d : ℕ} (P : Presentation d)
    (newLeft newRight : List (Statement.Signature P.K d))
    (family : FixedPaletteSubstitution P newLeft newRight)
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight)) :
    let result := eliminateForeignLabels P newLeft newRight family host
    (d : P.K) ^ host.code.shape.circles *
        holant (P.palette.extend newLeft newRight)
          (host.recoveredInput (P.extend newLeft newRight)).val =
      result.correction *
        ((d : P.K) ^ result.final.code.shape.circles *
          planarHolantTarget P (result.final.recoveredInput P)) := by
  let result := eliminateForeignLabels P newLeft newRight family host
  have hhost := host.diagramValue_eq_recoveredInput
    (P.extend newLeft newRight)
  have hfinal := result.final.diagramValue_eq_recoveredInput P
  change (d : P.K) ^ host.code.shape.circles *
      holant (P.palette.extend newLeft newRight)
        (host.recoveredInput (P.extend newLeft newRight)).val =
    result.correction *
      ((d : P.K) ^ result.final.code.shape.circles *
        planarHolantTarget P (result.final.recoveredInput P))
  exact hhost.symm.trans
    (result.value_eq.trans
      (congrArg (result.correction * ·) hfinal))

/-- A positive domain makes the free-circle factor invertible. The
coefficient is exact and nonzero; the machine-cost theorem remains a
separate obligation. -/
theorem eliminateForeignLabels_recover_value
    {d : ℕ} (P : Presentation d) (hd : 0 < d)
    (newLeft newRight : List (Statement.Signature P.K d))
    (family : FixedPaletteSubstitution P newLeft newRight)
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight)) :
    let result := eliminateForeignLabels P newLeft newRight family host
    holant (P.palette.extend newLeft newRight)
        (host.recoveredInput (P.extend newLeft newRight)).val =
      ((result.correction *
        (d : P.K) ^ result.final.code.shape.circles) /
          (d : P.K) ^ host.code.shape.circles) *
        planarHolantTarget P (result.final.recoveredInput P) := by
  let result := eliminateForeignLabels P newLeft newRight family host
  haveI : CharZero P.K := algebraRat.charZero P.K
  have hdnonzero : (d : P.K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  have hfactor : (d : P.K) ^ host.code.shape.circles ≠ 0 :=
    pow_ne_zero _ hdnonzero
  have hvalue := eliminateForeignLabels_query_value
    P newLeft newRight family host
  change (d : P.K) ^ host.code.shape.circles *
      holant (P.palette.extend newLeft newRight)
        (host.recoveredInput (P.extend newLeft newRight)).val =
    result.correction *
      ((d : P.K) ^ result.final.code.shape.circles *
        planarHolantTarget P (result.final.recoveredInput P)) at hvalue
  calc
    holant (P.palette.extend newLeft newRight)
        (host.recoveredInput (P.extend newLeft newRight)).val =
      ((d : P.K) ^ host.code.shape.circles)⁻¹ *
        ((d : P.K) ^ host.code.shape.circles *
          holant (P.palette.extend newLeft newRight)
            (host.recoveredInput (P.extend newLeft newRight)).val) := by
      simp [hfactor]
    _ = ((d : P.K) ^ host.code.shape.circles)⁻¹ *
        (result.correction *
          ((d : P.K) ^ result.final.code.shape.circles *
            planarHolantTarget P (result.final.recoveredInput P))) := by
      rw [hvalue]
    _ = _ := by
      rw [div_eq_mul_inv]
      ring

end Undec.Core.Holant.Bridge
