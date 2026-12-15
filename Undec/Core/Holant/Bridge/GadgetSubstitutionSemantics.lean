module

public import Undec.Core.Holant.Bridge.GadgetSubstitutionLocal
public import Undec.Core.Holant.Bridge.ChallengePaletteRawRecoveryEvaluation
public import Undec.Core.Holant.Diagram.CodeLabelledOrientedInsertionDependentContraction

/-!
# Exact semantics of a locally substituted palette gadget

The source and extended palette decoders agree at every old valid label.
This is the coefficient-level bridge needed before applying the generic
oriented-insertion contraction theorem to one adjoined signature.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Diagram

/-- Appending signatures does not change the tensor of a valid old label,
including its ordered physical port reversal. -/
theorem closedPaletteSignature_extend_of_valid
    {K : Type} [Zero K] {d arity : ℕ}
    (palette : Palette K d)
    (newLeft newRight : List (Statement.Signature K d))
    (label : Bool × ℕ)
    (hvalid : PaletteLabelValid palette arity label) :
    closedPaletteSignature
      (palette.extend newLeft newRight) arity label =
        closedPaletteSignature palette arity label := by
  obtain ⟨index, hindex, harity⟩ := hvalid
  rcases label with ⟨side, number⟩
  cases side with
  | false =>
      change Fin palette.left.length at index
      change index.val = number at hindex
      subst number
      funext assignment
      have happend : index.val < (palette.left ++ newLeft).length := by
        simp
        omega
      dsimp [closedPaletteSignature, Palette.extend]
      rw [dite_eq_left happend, dite_eq_left index.isLt]
      have hget :
          (palette.left ++ newLeft)[index.val]'happend =
            palette.left[index.val] :=
        List.getElem_append_left index.isLt
      let value (sig : Statement.Signature K d) : K :=
        if harity : arity = sig.arity then
          sig.table (fun port =>
            assignment (Fin.rev (Fin.cast harity.symm port)))
        else 0
      simpa only [value] using congrArg value hget
  | true =>
      change Fin palette.right.length at index
      change index.val = number at hindex
      subst number
      funext assignment
      have happend : index.val < (palette.right ++ newRight).length := by
        simp
        omega
      dsimp [closedPaletteSignature, Palette.extend]
      rw [dite_eq_left happend, dite_eq_left index.isLt]
      have hget :
          (palette.right ++ newRight)[index.val]'happend =
            palette.right[index.val] :=
        List.getElem_append_left index.isLt
      let value (sig : Statement.Signature K d) : K :=
        if harity : arity = sig.arity then
          sig.table (fun port =>
            assignment (Fin.rev (Fin.cast harity.symm port)))
        else 0
      simpa only [value] using congrArg value hget

/-- A source-supported labelled code has exactly the same denotation
under the source and appended-palette decoders. -/
theorem PaletteSupported.denote_extend
    {K : Type} [Zero K] {d : ℕ}
    (palette : Palette K d)
    (newLeft newRight : List (Statement.Signature K d))
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (hsupported : PaletteSupported palette code) :
    code.denote hwell
        (closedPaletteSignature
          (palette.extend newLeft newRight)) =
      code.denote hwell (closedPaletteSignature palette) := by
  change code.shape.denote hwell
      (fun vertex =>
        closedPaletteSignature
          (palette.extend newLeft newRight)
          (code.shape.arity vertex)
          (code.signatureCode vertex)) =
    code.shape.denote hwell
      (fun vertex =>
        closedPaletteSignature palette
          (code.shape.arity vertex)
          (code.signatureCode vertex))
  congr 1
  funext vertex
  exact closedPaletteSignature_extend_of_valid
    palette newLeft newRight _ (hsupported vertex)

/-- A gadget whose source-palette tensor is a scalar multiple of the
selected adjoined signature scales the closed host value by that scalar.
The statement also applies to open hosts and arbitrary external assignments;
the geometric closure theorem is separate. -/
theorem PaletteSupportedAwayFrom.insertOrientedDependent_evaluate
    {K : Type} [CommSemiring K] {d : ℕ}
    (palette : Palette K d)
    (newLeft newRight : List (Statement.Signature K d))
    (input : LabelledCode.ValidOrientedInsertionInputDependent
      (fun _ => Bool × ℕ))
    (haway : PaletteSupportedAwayFrom palette
      input.host input.removed)
    (hgadget : PaletteSupported palette input.gadget)
    (scalar : K)
    (hrealizes :
      ∀ ports : Fin (input.host.shape.arity input.removed) → Fin d,
        (input.gadget.denote input.gadgetWellFormed
          (closedPaletteSignature palette)).evaluate
            ((ports ∘ finCongr input.interfaceEq) ∘ Fin.revPerm) =
          scalar *
            closedPaletteSignature
              (palette.extend newLeft newRight)
              (input.host.shape.arity input.removed)
              (input.host.signatureCode input.removed) ports)
    (assignment :
      Fin (LabelledCode.insertOrientedDependent input).shape.boundaryCount →
        Fin d) :
    ((LabelledCode.insertOrientedDependent input).denote
      (LabelledCode.insertOrientedDependent_wellFormed input)
      (closedPaletteSignature palette)).evaluate assignment =
      scalar *
        (input.host.denote input.hostWellFormed
          (closedPaletteSignature
            (palette.extend newLeft newRight))).evaluate
          (assignment ∘
            (finCongr
              (LabelledCode.insertOrientedDependent_boundaryCount
                input)).symm) := by
  have houtputSupported :=
    PaletteSupportedAwayFrom.insertOrientedDependent
      palette input haway hgadget
  have houtputDecoder := PaletteSupported.denote_extend
    palette newLeft newRight
    (LabelledCode.insertOrientedDependent input)
    (LabelledCode.insertOrientedDependent_wellFormed input)
    houtputSupported
  have hgadgetDecoder := PaletteSupported.denote_extend
    palette newLeft newRight input.gadget
    input.gadgetWellFormed hgadget
  rw [← houtputDecoder]
  apply LabelledCode.evaluate_denote_insertOrientedDependent_eq_mul_of_realizesSignature
    input (closedPaletteSignature
      (palette.extend newLeft newRight)) scalar
  intro ports
  rw [hgadgetDecoder]
  exact hrealizes ports

/-- Recover the physical statement input after one certified replacement.
The source-palette labels, planar rotation code and bipartite edge matching
are all supplied by the local legality theorem. -/
noncomputable def localSubstitutionQuery
    {d : ℕ} (P : Presentation d)
    (newLeft newRight : List (Statement.Signature P.K d))
    (input : LabelledCode.ValidOrientedInsertionInputDependent
      (fun _ => Bool × ℕ))
    (hhost : PalettePlaneCode
      (P.palette.extend newLeft newRight) input.host)
    (hgadget : PalettePlaneCode P.palette input.gadget)
    (hclosed : input.host.shape.boundaryCount = 0)
    (haway : PaletteSupportedAwayFrom P.palette
      input.host input.removed)
    (hboundary : BoundaryMeetsSide input.gadget
      (input.host.signatureCode input.removed).1) :
    PlaneInput P :=
  let houtput := PalettePlaneCode.insertOrientedDependent_adjoined
    P.palette newLeft newRight input hhost hgadget
      hclosed haway hboundary
  houtput.1.recoveredPlaneInput P
    (LabelledCode.insertOrientedDependent input) houtput.2

/-- One physical substitution obeys the exact closed-value identity.
The free-circle factors remain explicit, so no division by the domain
cardinality is hidden in the reduction. -/
theorem localSubstitutionQuery_value
    {d : ℕ} (P : Presentation d)
    (newLeft newRight : List (Statement.Signature P.K d))
    (input : LabelledCode.ValidOrientedInsertionInputDependent
      (fun _ => Bool × ℕ))
    (hhost : PalettePlaneCode
      (P.palette.extend newLeft newRight) input.host)
    (hgadget : PalettePlaneCode P.palette input.gadget)
    (hclosed : input.host.shape.boundaryCount = 0)
    (haway : PaletteSupportedAwayFrom P.palette
      input.host input.removed)
    (hboundary : BoundaryMeetsSide input.gadget
      (input.host.signatureCode input.removed).1)
    (scalar : P.K)
    (hrealizes :
      ∀ ports : Fin (input.host.shape.arity input.removed) → Fin d,
        (input.gadget.denote input.gadgetWellFormed
          (closedPaletteSignature P.palette)).evaluate
            ((ports ∘ finCongr input.interfaceEq) ∘ Fin.revPerm) =
          scalar *
            closedPaletteSignature
              (P.palette.extend newLeft newRight)
              (input.host.shape.arity input.removed)
              (input.host.signatureCode input.removed) ports) :
    (d : P.K) ^
        (LabelledCode.insertOrientedDependent input).shape.circles *
      planarHolantTarget P
        (localSubstitutionQuery P newLeft newRight input
          hhost hgadget hclosed haway hboundary) =
      scalar *
        ((d : P.K) ^ input.host.shape.circles *
          holant (P.palette.extend newLeft newRight)
            (hhost.recoveredPlaneInput
              (P.extend newLeft newRight) input.host hclosed).val) := by
  let output := LabelledCode.insertOrientedDependent input
  let houtput := PalettePlaneCode.insertOrientedDependent_adjoined
    P.palette newLeft newRight input hhost hgadget
      hclosed haway hboundary
  have houtputEval := houtput.1.recoveredPlaneInput_evaluate
    P output houtput.2
  have hhostEval := hhost.recoveredPlaneInput_evaluate
    (P.extend newLeft newRight) input.host hclosed
  let outputAssignment : Fin output.shape.boundaryCount → Fin d :=
    fun boundary => Fin.elim0 (Fin.cast houtput.2 boundary)
  let hostAssignment : Fin input.host.shape.boundaryCount → Fin d :=
    fun boundary => Fin.elim0 (Fin.cast hclosed boundary)
  have hsemantic := PaletteSupportedAwayFrom.insertOrientedDependent_evaluate
    P.palette newLeft newRight input haway hgadget.colorConsistent.1
      scalar hrealizes outputAssignment
  have hassignment :
      (outputAssignment ∘
          (finCongr
            (LabelledCode.insertOrientedDependent_boundaryCount input)).symm) =
        hostAssignment := by
    funext boundary
    exact Fin.elim0 (Fin.cast hclosed boundary)
  calc
    _ = (output.denote houtput.1.wellFormed
          (closedPaletteSignature P.palette)).evaluate
            outputAssignment := by
        simpa only [planarHolantTarget,
          localSubstitutionQuery, output, houtput,
          outputAssignment] using
          houtputEval.symm
    _ = scalar *
          (input.host.denote input.hostWellFormed
            (closedPaletteSignature
              (P.palette.extend newLeft newRight))).evaluate
              hostAssignment := by
        simpa only [hassignment, output, outputAssignment]
          using hsemantic
    _ = _ := by
        convert congrArg (fun value => scalar * value) hhostEval
          using 1 <;> rfl

/-- For a positive domain, the scalar and free-circle factors in the
one-step identity can be inverted in the fixed presentation field. This
is the exact recovery coefficient for a single substitution query. -/
theorem localSubstitutionQuery_recover_value
    {d : ℕ} (P : Presentation d)
    (hd : 0 < d)
    (newLeft newRight : List (Statement.Signature P.K d))
    (input : LabelledCode.ValidOrientedInsertionInputDependent
      (fun _ => Bool × ℕ))
    (hhost : PalettePlaneCode
      (P.palette.extend newLeft newRight) input.host)
    (hgadget : PalettePlaneCode P.palette input.gadget)
    (hclosed : input.host.shape.boundaryCount = 0)
    (haway : PaletteSupportedAwayFrom P.palette
      input.host input.removed)
    (hboundary : BoundaryMeetsSide input.gadget
      (input.host.signatureCode input.removed).1)
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (hrealizes :
      ∀ ports : Fin (input.host.shape.arity input.removed) → Fin d,
        (input.gadget.denote input.gadgetWellFormed
          (closedPaletteSignature P.palette)).evaluate
            ((ports ∘ finCongr input.interfaceEq) ∘ Fin.revPerm) =
          scalar *
            closedPaletteSignature
              (P.palette.extend newLeft newRight)
              (input.host.shape.arity input.removed)
              (input.host.signatureCode input.removed) ports) :
    holant (P.palette.extend newLeft newRight)
        (hhost.recoveredPlaneInput
          (P.extend newLeft newRight) input.host hclosed).val =
      (((d : P.K) ^
          (LabelledCode.insertOrientedDependent input).shape.circles) /
        (scalar * (d : P.K) ^ input.host.shape.circles)) *
        planarHolantTarget P
          (localSubstitutionQuery P newLeft newRight input
            hhost hgadget hclosed haway hboundary) := by
  have hdnonzero : (d : P.K) ≠ 0 := by
    haveI : CharZero P.K := algebraRat.charZero P.K
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  have hdenom : scalar * (d : P.K) ^ input.host.shape.circles ≠ 0 :=
    mul_ne_zero hscalar (pow_ne_zero _ hdnonzero)
  have hvalue := localSubstitutionQuery_value
    P newLeft newRight input hhost hgadget hclosed
      haway hboundary scalar hrealizes
  let a : P.K :=
    (d : P.K) ^
      (LabelledCode.insertOrientedDependent input).shape.circles
  let b : P.K := scalar * (d : P.K) ^ input.host.shape.circles
  let x : P.K := holant (P.palette.extend newLeft newRight)
    (hhost.recoveredPlaneInput
      (P.extend newLeft newRight) input.host hclosed).val
  let y : P.K := planarHolantTarget P
    (localSubstitutionQuery P newLeft newRight input
      hhost hgadget hclosed haway hboundary)
  have hab : a * y = b * x := by
    simpa only [a, b, x, y, mul_assoc] using hvalue
  have hb : b ≠ 0 := hdenom
  calc
    x = b⁻¹ * (b * x) := by
      simp [hb]
    _ = b⁻¹ * (a * y) := by rw [hab]
    _ = (a / b) * y := by
      simp [div_eq_mul_inv, mul_comm, mul_left_comm]

end Undec.Core.Holant.Bridge
