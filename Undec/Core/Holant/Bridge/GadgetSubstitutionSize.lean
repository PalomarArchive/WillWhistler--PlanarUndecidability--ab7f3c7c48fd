module

public import Undec.Core.Holant.Bridge.GadgetSubstitutionFamily

/-!
# Physical size accounting for fixed gadget substitution

One oriented insertion deletes one host vertex and keeps every gadget
vertex. A source-palette gadget introduces no new foreign labels, so the
foreign count drops by exactly one. These are the size invariants needed
to compile repeated substitution with a fixed finite gadget table.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Diagram

/-- A uniform vertex budget for one fixed family of realizations. Such a
budget can be read from any explicit finite table of replacement gadgets. -/
def FixedPaletteSubstitution.VertexBound
    {d : ℕ} (P : Presentation d)
    (newLeft newRight : List (Statement.Signature P.K d))
    (family : FixedPaletteSubstitution P newLeft newRight)
    (bound : ℕ) : Prop :=
  ∀ arity label
    (hvalid : PaletteLabelValid
      (P.palette.extend newLeft newRight) arity label)
    (hforeign : IsForeignLabel P.palette label),
    (family.realization arity label hvalid hforeign).gadget.shape.vertexCount ≤
      bound

/-- The size of the fixed gadget at one valid extended-palette label;
source-palette labels receive zero because they are never substituted. -/
noncomputable def FixedPaletteSubstitution.gadgetVerticesAt
    {d : ℕ} (P : Presentation d)
    (newLeft newRight : List (Statement.Signature P.K d))
    (family : FixedPaletteSubstitution P newLeft newRight)
    (side : Bool)
    (index : Fin (paletteSide
      (P.palette.extend newLeft newRight) side).length) : ℕ := by
  classical
  let label : Bool × ℕ := (side, index.val)
  if hforeign : IsForeignLabel P.palette label then
    exact (family.realization
      ((paletteSide (P.palette.extend newLeft newRight) side).get index).arity
      label ⟨index, rfl, rfl⟩ hforeign).gadget.shape.vertexCount
  else
    exact 0

/-- The finite list of possible replacement vertex counts. -/
noncomputable def FixedPaletteSubstitution.gadgetVertexCounts
    {d : ℕ} (P : Presentation d)
    (newLeft newRight : List (Statement.Signature P.K d))
    (family : FixedPaletteSubstitution P newLeft newRight) : List ℕ :=
  (List.ofFn (family.gadgetVerticesAt P newLeft newRight false)) ++
    List.ofFn (family.gadgetVerticesAt P newLeft newRight true)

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

/-- At most one foreign-label contribution comes from each physical
vertex. -/
theorem foreignVertexCount_le_vertexCount
    {K : Type} {d : ℕ} (palette : Palette K d)
    (code : LabelledCode (fun _ => Bool × ℕ)) :
    foreignVertexCount palette code ≤ code.shape.vertexCount := by
  simpa only [foreignVertexCount, encodedPaletteLabels_length] using
    (List.countP_le_length (l := encodedPaletteLabels code)
      (p := IsForeignWord palette))

/-- A fixed family over a finite extended palette has a uniform vertex
bound, obtained from its finite list of valid side-and-index labels. -/
theorem FixedPaletteSubstitution.exists_vertexBound
    {d : ℕ} (P : Presentation d)
    (newLeft newRight : List (Statement.Signature P.K d))
    (family : FixedPaletteSubstitution P newLeft newRight) :
    ∃ bound, family.VertexBound P newLeft newRight bound := by
  classical
  let counts := family.gadgetVertexCounts P newLeft newRight
  refine ⟨counts.foldr max 0, ?_⟩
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
  have hmem : family.gadgetVerticesAt P newLeft newRight
      side index ∈ counts := by
    cases side <;>
      simp [counts, FixedPaletteSubstitution.gadgetVertexCounts]
  have hle := le_foldr_max_of_mem counts _ hmem
  convert hle using 1
  simp [FixedPaletteSubstitution.gadgetVerticesAt,
    hforeign]

namespace ClosedPalettePlaneCode

variable {d : ℕ} (P : Presentation d)
variable (newLeft newRight : List (Statement.Signature P.K d))

/-- One physical insertion changes the vertex count by precisely the
number of gadget vertices minus the selected host vertex. -/
theorem replaceForeign_vertexCount_add_one
    (family : FixedPaletteSubstitution P newLeft newRight)
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight))
    (removed : Fin host.code.shape.vertexCount)
    (hforeign : IsForeignLabel P.palette
      (host.code.signatureCode removed)) :
    (host.replaceForeign P newLeft newRight family
        removed hforeign).code.shape.vertexCount + 1 =
      host.code.shape.vertexCount +
        (host.replacement P newLeft newRight family
          removed hforeign).gadget.shape.vertexCount := by
  let input := host.replacementInput P newLeft newRight
    family removed hforeign
  let replacement := host.replacement P newLeft newRight
    family removed hforeign
  have hshape :
      (host.replaceForeign P newLeft newRight family
        removed hforeign).code.shape.vertexCount =
        (host.code.shape.vertexCount - 1) +
          replacement.gadget.shape.vertexCount := by
    change
      (LabelledCode.insertOrientedDependent input).shape.vertexCount =
        (input.host.shape.vertexCount - 1) +
          input.gadget.shape.vertexCount
    rw [LabelledCode.insertOrientedDependent_shape]
    exact ShapeCode.substituteReversedBoundary_vertexCount
      input.host.shape input.hostWellFormed input.removed
      input.gadget.shape input.gadgetWellFormed input.interfaceEq
  have hpositive : 0 < host.code.shape.vertexCount := by
    exact Nat.lt_of_le_of_lt (Nat.zero_le removed.val) removed.isLt
  change (host.replaceForeign P newLeft newRight family
      removed hforeign).code.shape.vertexCount =
    (host.code.shape.vertexCount - 1) +
      (host.replacement P newLeft newRight family
        removed hforeign).gadget.shape.vertexCount at hshape
  omega

/-- The foreign count drops by exactly one, strengthening the strict
decrease used to justify the semantic recursion. -/
theorem replaceForeign_foreignCount_add_one
    (family : FixedPaletteSubstitution P newLeft newRight)
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight))
    (removed : Fin host.code.shape.vertexCount)
    (hforeign : IsForeignLabel P.palette
      (host.code.signatureCode removed)) :
    foreignVertexCount P.palette
        (host.replaceForeign P newLeft newRight
          family removed hforeign).code + 1 =
      foreignVertexCount P.palette host.code := by
  let input := host.replacementInput P newLeft newRight
    family removed hforeign
  let replacement := host.replacement P newLeft newRight
    family removed hforeign
  have hcount := foreignVertexCount_insertOrientedDependent
    P.palette input
  have hsource : PaletteSupported P.palette input.gadget :=
    replacement.plane.colorConsistent.1
  have hzero := foreignVertexCount_eq_zero_of_supported
    P.palette input.gadget hsource
  rw [hzero] at hcount
  change foreignVertexCount P.palette
      (host.replaceForeign P newLeft newRight
        family removed hforeign).code +
      (if IsForeignLabel P.palette
          (host.code.signatureCode removed) then 1 else 0) =
    foreignVertexCount P.palette host.code at hcount
  simpa only [ite_eq_left hforeign, Nat.add_zero] using hcount

/-- If every replacement has at most `bound` vertices, one physical
substitution increases the vertex count by at most `bound - 1`. -/
theorem replaceForeign_vertexCount_le
    (family : FixedPaletteSubstitution P newLeft newRight)
    (bound : ℕ)
    (hbound : family.VertexBound P newLeft newRight bound)
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight))
    (removed : Fin host.code.shape.vertexCount)
    (hforeign : IsForeignLabel P.palette
      (host.code.signatureCode removed)) :
    (host.replaceForeign P newLeft newRight family
        removed hforeign).code.shape.vertexCount ≤
      host.code.shape.vertexCount + bound - 1 := by
  have hrealization := hbound _ _
    (host.plane.colorConsistent.1 removed) hforeign
  have hcount := host.replaceForeign_vertexCount_add_one
    P newLeft newRight family removed hforeign
  change (host.replacement P newLeft newRight family
    removed hforeign).gadget.shape.vertexCount ≤ bound at hrealization
  omega

end ClosedPalettePlaneCode

/-- Every semantic replacement in a fixed family has a uniform vertex
budget. Consequently the final source-palette code has at most linearly
many vertices in the number of original foreign occurrences. -/
theorem eliminateForeignLabels_vertexCount_le
    {d : ℕ} (P : Presentation d)
    (newLeft newRight : List (Statement.Signature P.K d))
    (family : FixedPaletteSubstitution P newLeft newRight)
    (bound : ℕ)
    (hbound : family.VertexBound P newLeft newRight bound)
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight)) :
    (eliminateForeignLabels P newLeft newRight family host).final.code.shape.vertexCount ≤
      host.code.shape.vertexCount +
        bound * foreignVertexCount P.palette host.code := by
  classical
  have aux : ∀ n : ℕ,
      ∀ host : ClosedPalettePlaneCode
        (P.palette.extend newLeft newRight),
      foreignVertexCount P.palette host.code = n →
      (eliminateForeignLabels P newLeft newRight family host).final.code.shape.vertexCount ≤
        host.code.shape.vertexCount + bound * n := by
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
          change host.code.shape.vertexCount ≤
            host.code.shape.vertexCount + bound * n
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
          have hstep := host.replaceForeign_vertexCount_le
            P newLeft newRight family bound hbound removed hforeign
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
          change next.code.shape.vertexCount ≤
            host.code.shape.vertexCount + bound - 1 at hstep
          change foreignVertexCount P.palette next.code + 1 =
            foreignVertexCount P.palette host.code at hcount
          have hn' : foreignVertexCount P.palette next.code + 1 = n := by
            omega
          rw [← hn']
          simp only [mul_add, mul_one]
          omega
  exact aux _ host rfl

/-- A bound depending only on the fixed gadget family yields a linear
vertex bound in the original host size. -/
theorem eliminateForeignLabels_vertexCount_linear
    {d : ℕ} (P : Presentation d)
    (newLeft newRight : List (Statement.Signature P.K d))
    (family : FixedPaletteSubstitution P newLeft newRight)
    (bound : ℕ)
    (hbound : family.VertexBound P newLeft newRight bound)
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight)) :
    (eliminateForeignLabels P newLeft newRight family host).final.code.shape.vertexCount ≤
      (bound + 1) * host.code.shape.vertexCount := by
  calc
    _ ≤ host.code.shape.vertexCount +
          bound * foreignVertexCount P.palette host.code :=
      eliminateForeignLabels_vertexCount_le
        P newLeft newRight family bound hbound host
    _ ≤ host.code.shape.vertexCount +
          bound * host.code.shape.vertexCount := by
      exact Nat.add_le_add_left
        (Nat.mul_le_mul_left bound
          (foreignVertexCount_le_vertexCount P.palette host.code)) _
    _ = (bound + 1) * host.code.shape.vertexCount := by
      ring

end Undec.Core.Holant.Bridge
