module

public import Undec.Core.Holant.Bridge.GadgetSubstitutionSize

/-!
# Structural resource bounds for repeated gadget substitution

The bound covers physical vertices, flags, and free circles. It does not
bound the encoded bit length by itself; it supplies the combinatorial
invariant for the later word-level machine proof.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Diagram

/-- A coarse structural resource count for a physical closed code. -/
def structuralSize (code : LabelledCode (fun _ => Bool × ℕ)) : ℕ :=
  code.shape.vertexCount + code.shape.flagCount + code.shape.circles

/-- The cost of one fixed replacement includes a second copy of its
flags to pay for the interface ports that can become free circles. -/
def gadgetStructuralCost
    (code : LabelledCode (fun _ => Bool × ℕ)) : ℕ :=
  code.shape.vertexCount + 2 * code.shape.flagCount +
    code.shape.circles

/-- For a closed well-formed code, the table-item count is at most twice
the coarse structural size: all vertex ports are already counted by flags. -/
theorem ClosedPalettePlaneCode.itemCount_le_two_mul_structuralSize
    {K : Type} {d : ℕ} {palette : Palette K d}
    (host : ClosedPalettePlaneCode palette) :
    host.code.shape.itemCount ≤ 2 * structuralSize host.code := by
  have hports := host.code.shape.portCount_add_boundaryCount_eq_flagCount
    host.plane.wellFormed
  have hclosed := host.closed
  simp only [ShapeCode.itemCount, structuralSize]
  omega

/-- A constant structural budget for each replacement in a fixed family. -/
def FixedPaletteSubstitution.StructuralBound
    {d : ℕ} (P : Presentation d)
    (newLeft newRight : List (Statement.Signature P.K d))
    (family : FixedPaletteSubstitution P newLeft newRight)
    (bound : ℕ) : Prop :=
  ∀ arity label
    (hvalid : PaletteLabelValid
      (P.palette.extend newLeft newRight) arity label)
    (hforeign : IsForeignLabel P.palette label),
    gadgetStructuralCost
      (family.realization arity label hvalid hforeign).gadget ≤ bound

/-- Cost at one actual label of the extended palette. -/
noncomputable def FixedPaletteSubstitution.structuralCostAt
    {d : ℕ} (P : Presentation d)
    (newLeft newRight : List (Statement.Signature P.K d))
    (family : FixedPaletteSubstitution P newLeft newRight)
    (side : Bool)
    (index : Fin (paletteSide
      (P.palette.extend newLeft newRight) side).length) : ℕ := by
  classical
  let label : Bool × ℕ := (side, index.val)
  if hforeign : IsForeignLabel P.palette label then
    exact gadgetStructuralCost
      (family.realization
        ((paletteSide (P.palette.extend newLeft newRight) side).get index).arity
        label ⟨index, rfl, rfl⟩ hforeign).gadget
  else
    exact 0

noncomputable def FixedPaletteSubstitution.structuralCosts
    {d : ℕ} (P : Presentation d)
    (newLeft newRight : List (Statement.Signature P.K d))
    (family : FixedPaletteSubstitution P newLeft newRight) : List ℕ :=
  List.ofFn (family.structuralCostAt P newLeft newRight false) ++
    List.ofFn (family.structuralCostAt P newLeft newRight true)

private theorem le_foldr_max_of_mem (values : List ℕ) (n : ℕ)
    (hmem : n ∈ values) : n ≤ values.foldr max 0 := by
  induction values with
  | nil => simp at hmem
  | cons value rest ih =>
      simp only [List.mem_cons] at hmem
      simp only [List.foldr_cons]
      rcases hmem with rfl | hmem
      · exact Nat.le_max_left _ _
      · exact (ih hmem).trans (Nat.le_max_right _ _)

/-- Finiteness of the extended palette supplies a constant budget for
every actual replacement gadget, including its free circles. -/
theorem FixedPaletteSubstitution.exists_structuralBound
    {d : ℕ} (P : Presentation d)
    (newLeft newRight : List (Statement.Signature P.K d))
    (family : FixedPaletteSubstitution P newLeft newRight) :
    ∃ bound, family.StructuralBound P newLeft newRight bound := by
  classical
  let costs := family.structuralCosts P newLeft newRight
  refine ⟨costs.foldr max 0, ?_⟩
  intro arity label hvalid hforeign
  obtain ⟨index, hindex, harity⟩ := hvalid
  rcases label with ⟨side, number⟩
  change Fin (paletteSide
    (P.palette.extend newLeft newRight) side).length at index
  change index.val = number at hindex
  subst number
  change ((paletteSide
    (P.palette.extend newLeft newRight) side).get index).arity =
      arity at harity
  subst arity
  have hmem : family.structuralCostAt P newLeft newRight
      side index ∈ costs := by
    cases side <;>
      simp [costs, FixedPaletteSubstitution.structuralCosts]
  have hle := le_foldr_max_of_mem costs _ hmem
  convert hle using 1
  simp [FixedPaletteSubstitution.structuralCostAt, hforeign]

/-- The structural bound also bounds replacement vertex count. -/
theorem FixedPaletteSubstitution.StructuralBound.vertexBound
    {d : ℕ} (P : Presentation d)
    (newLeft newRight : List (Statement.Signature P.K d))
    (family : FixedPaletteSubstitution P newLeft newRight)
    (bound : ℕ)
    (hbound : family.StructuralBound P newLeft newRight bound) :
    family.VertexBound P newLeft newRight bound := by
  intro arity label hvalid hforeign
  have hcost := hbound arity label hvalid hforeign
  simp only [gadgetStructuralCost] at hcost
  omega

namespace ClosedPalettePlaneCode

variable {d : ℕ} (P : Presentation d)
variable (newLeft newRight : List (Statement.Signature P.K d))

/-- Insertion can add at most one free circle per joined interface port. -/
theorem replaceForeign_circles_le
    (family : FixedPaletteSubstitution P newLeft newRight)
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight))
    (removed : Fin host.code.shape.vertexCount)
    (hforeign : IsForeignLabel P.palette
      (host.code.signatureCode removed)) :
    (host.replaceForeign P newLeft newRight family
        removed hforeign).code.shape.circles ≤
      host.code.shape.circles +
        (host.replacement P newLeft newRight family
          removed hforeign).gadget.shape.circles +
          host.code.shape.arity removed := by
  let input := host.replacementInput P newLeft newRight
    family removed hforeign
  let prepared := ShapeCode.prepareSubstitution
    input.host.shape input.hostWellFormed input.removed
    input.gadget.shape.reverseBoundary
    (input.gadget.shape.reverseBoundary_wellFormed
      input.gadgetWellFormed) input.interfaceEq
  have hcircles : prepared.code.circles =
      host.code.shape.circles + input.gadget.shape.circles := by
    change prepared.code.circles =
      input.host.shape.circles + input.gadget.shape.circles
    simp [prepared, ShapeCode.reverseBoundary]
  have hbound := prepared.glueInterface_circles_le
  change (host.replaceForeign P newLeft newRight family
      removed hforeign).code.shape.circles ≤
    host.code.shape.circles + input.gadget.shape.circles +
      host.code.shape.arity removed
  change (host.replaceForeign P newLeft newRight family
      removed hforeign).code.shape.circles ≤
    prepared.code.circles + host.code.shape.arity removed at hbound
  omega

/-- No insertion creates more flags than the host and gadget combined. -/
theorem replaceForeign_flagCount_le
    (family : FixedPaletteSubstitution P newLeft newRight)
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight))
    (removed : Fin host.code.shape.vertexCount)
    (hforeign : IsForeignLabel P.palette
      (host.code.signatureCode removed)) :
    (host.replaceForeign P newLeft newRight family
        removed hforeign).code.shape.flagCount ≤
      host.code.shape.flagCount +
        (host.replacement P newLeft newRight family
          removed hforeign).gadget.shape.flagCount := by
  let input := host.replacementInput P newLeft newRight
    family removed hforeign
  have hflags :
      (host.replaceForeign P newLeft newRight family
        removed hforeign).code.shape.flagCount =
      host.code.shape.flagCount + input.gadget.shape.flagCount -
        2 * host.code.shape.arity removed := by
    change
      (LabelledCode.insertOrientedDependent input).shape.flagCount =
        input.host.shape.flagCount + input.gadget.shape.flagCount -
          2 * input.host.shape.arity input.removed
    rw [LabelledCode.insertOrientedDependent_shape]
    exact ShapeCode.substituteReversedBoundary_flagCount
      input.host.shape input.hostWellFormed input.removed
      input.gadget.shape input.gadgetWellFormed input.interfaceEq
  change (host.replaceForeign P newLeft newRight family
      removed hforeign).code.shape.flagCount ≤
    host.code.shape.flagCount + input.gadget.shape.flagCount
  omega

/-- A selected interface has at most as many ports as gadget flags. -/
theorem replacement_arity_le_flagCount
    (family : FixedPaletteSubstitution P newLeft newRight)
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight))
    (removed : Fin host.code.shape.vertexCount)
    (hforeign : IsForeignLabel P.palette
      (host.code.signatureCode removed)) :
    host.code.shape.arity removed ≤
      (host.replacement P newLeft newRight family
        removed hforeign).gadget.shape.flagCount := by
  let replacement := host.replacement P newLeft newRight
    family removed hforeign
  have hports := replacement.gadget.shape.portCount_add_boundaryCount_eq_flagCount
    replacement.plane.wellFormed
  have hinterface := replacement.interfaceEq
  change host.code.shape.arity removed ≤
    replacement.gadget.shape.flagCount
  omega

/-- One step increases structural size by at most the fixed gadget cost. -/
theorem replaceForeign_structuralSize_le
    (family : FixedPaletteSubstitution P newLeft newRight)
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight))
    (removed : Fin host.code.shape.vertexCount)
    (hforeign : IsForeignLabel P.palette
      (host.code.signatureCode removed)) :
    structuralSize (host.replaceForeign P newLeft newRight
        family removed hforeign).code ≤
      structuralSize host.code +
        gadgetStructuralCost
          (host.replacement P newLeft newRight family
            removed hforeign).gadget := by
  have hvertices := host.replaceForeign_vertexCount_add_one
    P newLeft newRight family removed hforeign
  have hflags := host.replaceForeign_flagCount_le
    P newLeft newRight family removed hforeign
  have hcircles := host.replaceForeign_circles_le
    P newLeft newRight family removed hforeign
  have harity := host.replacement_arity_le_flagCount
    P newLeft newRight family removed hforeign
  simp only [structuralSize, gadgetStructuralCost]
  omega

end ClosedPalettePlaneCode

/-- Flag and free-circle counts have separate additive bounds. Keeping
them separate matters because the circle counter is encoded in binary. -/
theorem eliminateForeignLabels_flags_and_circles_le
    {d : ℕ} (P : Presentation d)
    (newLeft newRight : List (Statement.Signature P.K d))
    (family : FixedPaletteSubstitution P newLeft newRight)
    (bound : ℕ)
    (hbound : family.StructuralBound P newLeft newRight bound)
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight)) :
    let final := (eliminateForeignLabels P newLeft newRight family host).final
    final.code.shape.flagCount ≤
        host.code.shape.flagCount +
          bound * foreignVertexCount P.palette host.code ∧
      final.code.shape.circles ≤
        host.code.shape.circles +
          bound * foreignVertexCount P.palette host.code := by
  classical
  have aux : ∀ n : ℕ,
      ∀ host : ClosedPalettePlaneCode
        (P.palette.extend newLeft newRight),
      foreignVertexCount P.palette host.code = n →
      let final := (eliminateForeignLabels P newLeft newRight family host).final
      final.code.shape.flagCount ≤
          host.code.shape.flagCount + bound * n ∧
        final.code.shape.circles ≤
          host.code.shape.circles + bound * n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro host hn
        by_cases hzero : foreignVertexCount P.palette host.code = 0
        · have hfinal :
            (eliminateForeignLabels P newLeft newRight
              family host).final =
                host.baseOfZeroForeign P newLeft newRight hzero := by
            rw [eliminateForeignLabels.eq_1]
            simp [hzero]
          dsimp only
          rw [hfinal]
          change host.code.shape.flagCount ≤
              host.code.shape.flagCount + bound * n ∧
            host.code.shape.circles ≤
              host.code.shape.circles + bound * n
          omega
        · have hpositive : 0 < foreignVertexCount P.palette host.code :=
            Nat.pos_of_ne_zero hzero
          let removed := firstForeignVertex
            P.palette host.code hpositive
          have hforeign : IsForeignLabel P.palette
              (host.code.signatureCode removed) :=
            firstForeignVertex_foreign
              P.palette host.code hpositive
          let next := host.replaceForeign P newLeft newRight
            family removed hforeign
          let gadget := host.replacement P newLeft newRight
            family removed hforeign
          have hcost := hbound _ _
            (host.plane.colorConsistent.1 removed) hforeign
          change gadgetStructuralCost gadget.gadget ≤ bound at hcost
          have hflagStep := host.replaceForeign_flagCount_le
            P newLeft newRight family removed hforeign
          have hcircleStep := host.replaceForeign_circles_le
            P newLeft newRight family removed hforeign
          have harity := host.replacement_arity_le_flagCount
            P newLeft newRight family removed hforeign
          have hcount := host.replaceForeign_foreignCount_add_one
            P newLeft newRight family removed hforeign
          have hlt : foreignVertexCount P.palette next.code < n := by
            change foreignVertexCount P.palette next.code + 1 =
              foreignVertexCount P.palette host.code at hcount
            omega
          have hrec := ih _ hlt next rfl
          have hfinal :
              (eliminateForeignLabels P newLeft newRight
                family host).final =
                  (eliminateForeignLabels P newLeft newRight
                    family next).final := by
            rw [eliminateForeignLabels.eq_1]
            simp only [dite_eq_right hzero]
            rfl
          dsimp only at hrec ⊢
          rw [hfinal]
          change next.code.shape.flagCount ≤
            host.code.shape.flagCount + gadget.gadget.shape.flagCount
              at hflagStep
          change next.code.shape.circles ≤
            host.code.shape.circles + gadget.gadget.shape.circles +
              host.code.shape.arity removed at hcircleStep
          change host.code.shape.arity removed ≤
            gadget.gadget.shape.flagCount at harity
          change foreignVertexCount P.palette next.code + 1 =
            foreignVertexCount P.palette host.code at hcount
          have hn' : foreignVertexCount P.palette next.code + 1 = n := by
            omega
          rw [← hn']
          simp only [mul_add, mul_one]
          simp only [gadgetStructuralCost] at hcost
          constructor <;> omega
  exact aux _ host rfl

/-- The final source-palette code has structural resource growth linear
in the number of original foreign vertices. -/
theorem eliminateForeignLabels_structuralSize_le
    {d : ℕ} (P : Presentation d)
    (newLeft newRight : List (Statement.Signature P.K d))
    (family : FixedPaletteSubstitution P newLeft newRight)
    (bound : ℕ)
    (hbound : family.StructuralBound P newLeft newRight bound)
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight)) :
    structuralSize
        (eliminateForeignLabels P newLeft newRight family host).final.code ≤
      structuralSize host.code +
        bound * foreignVertexCount P.palette host.code := by
  classical
  have aux : ∀ n : ℕ,
      ∀ host : ClosedPalettePlaneCode
        (P.palette.extend newLeft newRight),
      foreignVertexCount P.palette host.code = n →
      structuralSize
          (eliminateForeignLabels P newLeft newRight family host).final.code ≤
        structuralSize host.code + bound * n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro host hn
        by_cases hzero : foreignVertexCount P.palette host.code = 0
        · have hfinal :
            (eliminateForeignLabels P newLeft newRight
              family host).final =
                host.baseOfZeroForeign P newLeft newRight hzero := by
            rw [eliminateForeignLabels.eq_1]
            simp [hzero]
          rw [hfinal]
          change structuralSize host.code ≤
            structuralSize host.code + bound * n
          omega
        · have hpositive : 0 < foreignVertexCount P.palette host.code :=
            Nat.pos_of_ne_zero hzero
          let removed := firstForeignVertex
            P.palette host.code hpositive
          have hforeign : IsForeignLabel P.palette
              (host.code.signatureCode removed) :=
            firstForeignVertex_foreign
              P.palette host.code hpositive
          let next := host.replaceForeign P newLeft newRight
            family removed hforeign
          have hcount := host.replaceForeign_foreignCount_add_one
            P newLeft newRight family removed hforeign
          have hcost := hbound _ _
            (host.plane.colorConsistent.1 removed) hforeign
          change gadgetStructuralCost
            (host.replacement P newLeft newRight
              family removed hforeign).gadget ≤ bound at hcost
          have hstep : structuralSize next.code ≤
              structuralSize host.code + bound := by
            calc
              _ ≤ structuralSize host.code +
                    gadgetStructuralCost
                      (host.replacement P newLeft newRight
                        family removed hforeign).gadget :=
                host.replaceForeign_structuralSize_le
                  P newLeft newRight family removed hforeign
              _ ≤ structuralSize host.code + bound :=
                Nat.add_le_add_left hcost _
          have hlt : foreignVertexCount P.palette next.code < n := by
            change foreignVertexCount P.palette next.code + 1 =
              foreignVertexCount P.palette host.code at hcount
            omega
          have hrec := ih _ hlt next rfl
          have hfinal :
              (eliminateForeignLabels P newLeft newRight
                family host).final =
                  (eliminateForeignLabels P newLeft newRight
                    family next).final := by
            rw [eliminateForeignLabels.eq_1]
            simp only [dite_eq_right hzero]
            rfl
          rw [hfinal]
          change foreignVertexCount P.palette next.code + 1 =
            foreignVertexCount P.palette host.code at hcount
          have hn' : foreignVertexCount P.palette next.code + 1 = n := by
            omega
          rw [← hn']
          simp only [mul_add, mul_one]
          omega
  exact aux _ host rfl

/-- One constant depending only on the fixed family bounds all final
vertices, flags, and free circles by a linear function of host size. -/
theorem eliminateForeignLabels_structuralSize_linear
    {d : ℕ} (P : Presentation d)
    (newLeft newRight : List (Statement.Signature P.K d))
    (family : FixedPaletteSubstitution P newLeft newRight)
    (bound : ℕ)
    (hbound : family.StructuralBound P newLeft newRight bound)
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight)) :
    structuralSize
        (eliminateForeignLabels P newLeft newRight family host).final.code ≤
      (bound + 1) * structuralSize host.code := by
  have hforeign := foreignVertexCount_le_vertexCount
    P.palette host.code
  have hvertex : host.code.shape.vertexCount ≤
      structuralSize host.code := by
    simp only [structuralSize]
    omega
  calc
    _ ≤ structuralSize host.code +
          bound * foreignVertexCount P.palette host.code :=
      eliminateForeignLabels_structuralSize_le
        P newLeft newRight family bound hbound host
    _ ≤ structuralSize host.code +
          bound * structuralSize host.code := by
      exact Nat.add_le_add_left
        (Nat.mul_le_mul_left bound (hforeign.trans hvertex)) _
    _ = (bound + 1) * structuralSize host.code := by
      ring

/-- The final code's structural table entries also grow linearly. -/
theorem eliminateForeignLabels_itemCount_linear
    {d : ℕ} (P : Presentation d)
    (newLeft newRight : List (Statement.Signature P.K d))
    (family : FixedPaletteSubstitution P newLeft newRight)
    (bound : ℕ)
    (hbound : family.StructuralBound P newLeft newRight bound)
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight)) :
    (eliminateForeignLabels P newLeft newRight family host).final.code.shape.itemCount ≤
      2 * ((bound + 1) * structuralSize host.code) := by
  exact (eliminateForeignLabels P newLeft newRight family host).final.itemCount_le_two_mul_structuralSize.trans
    (Nat.mul_le_mul_left 2
      (eliminateForeignLabels_structuralSize_linear
        P newLeft newRight family bound hbound host))

end Undec.Core.Holant.Bridge
