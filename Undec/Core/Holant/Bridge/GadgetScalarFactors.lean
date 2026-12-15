module

public import Undec.Core.Holant.Bridge.GadgetFamilyLookup
public import Undec.Core.Holant.Bridge.FixedFiniteProductSize

/-!
# The finite correction-factor vocabulary

Every scalar accumulated during repeated substitution is the inverse
of one scalar stored in the fixed gadget table. The elimination result
records those factors in physical substitution order.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement

namespace FixedPaletteSubstitution

variable {d : ℕ} (P : Presentation d)
variable (newLeft newRight : List (Statement.Signature P.K d))
variable (family : FixedPaletteSubstitution P newLeft newRight)

/-- The finite set of exact correction factors available to the fixed
gadget family. Base-palette table entries contribute no factor. -/
noncomputable def inverseScalarWeights : Finset P.K := by
  classical
  exact ((tableData P newLeft newRight family).filterMap
    (fun data => data.map (fun pair => pair.2⁻¹))).toFinset

/-- The inverse scalar selected for a foreign host vertex belongs to
the finite correction vocabulary. -/
theorem replacement_inverseScalar_mem
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight))
    (removed : Fin host.code.shape.vertexCount)
    (hforeign : IsForeignLabel P.palette
      (host.code.signatureCode removed)) :
    (host.replacement P newLeft newRight
      family removed hforeign).scalar⁻¹ ∈
        family.inverseScalarWeights P newLeft newRight := by
  classical
  let gadget := host.replacement P newLeft newRight
    family removed hforeign
  let data := tableData P newLeft newRight family
  let index := (tableKeys P newLeft newRight).idxOf
    (host.code.signatureCode removed)
  have hlookup := lookupProgram_hostReplacement
    P newLeft newRight family host removed hforeign
  rw [lookupProgram_run] at hlookup
  change data[index]?.getD none =
    some (gadget.gadget, gadget.scalar) at hlookup
  have hentry : some (gadget.gadget, gadget.scalar) ∈ data := by
    cases hopt : data[index]? with
    | none => simp [hopt] at hlookup
    | some value =>
        have hvalue : value =
            some (gadget.gadget, gadget.scalar) := by
          simpa [hopt] using hlookup
        subst value
        exact List.mem_of_getElem? hopt
  have hfactor : gadget.scalar⁻¹ ∈ data.filterMap
      (fun entry => entry.map (fun pair => pair.2⁻¹)) := by
    exact List.mem_filterMap.mpr
      ⟨some (gadget.gadget, gadget.scalar), hentry, by simp⟩
  simpa only [inverseScalarWeights, List.mem_toFinset] using hfactor

end FixedPaletteSubstitution

/-- All correction factors in the repeated semantic substitution come
from the fixed finite set of inverses stored in the gadget table. -/
theorem eliminateForeignLabels_factors_mem
    {d : ℕ} (P : Presentation d)
    (newLeft newRight : List (Statement.Signature P.K d))
    (family : FixedPaletteSubstitution P newLeft newRight)
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight)) :
    ∀ factor ∈
      (eliminateForeignLabels P newLeft newRight family host).factors,
      factor ∈ family.inverseScalarWeights P newLeft newRight := by
  classical
  have aux : ∀ n : ℕ,
      ∀ host : ClosedPalettePlaneCode
        (P.palette.extend newLeft newRight),
      foreignVertexCount P.palette host.code = n →
      ∀ factor ∈
        (eliminateForeignLabels P newLeft newRight family host).factors,
        factor ∈ family.inverseScalarWeights P newLeft newRight := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro host hn factor hmem
        by_cases hzero : foreignVertexCount P.palette host.code = 0
        · have hfactors :
            (eliminateForeignLabels P newLeft newRight
              family host).factors = [] := by
            rw [eliminateForeignLabels.eq_1]
            simp [hzero]
          simp [hfactors] at hmem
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
          let replacement := host.replacement P newLeft newRight
            family removed hforeign
          have hlt : foreignVertexCount P.palette next.code < n := by
            have hstep := host.replaceForeign_count_lt
              P newLeft newRight family removed hforeign
            change foreignVertexCount P.palette next.code <
              foreignVertexCount P.palette host.code at hstep
            omega
          have hrec := ih _ hlt next rfl
          have hfactors :
              (eliminateForeignLabels P newLeft newRight
                family host).factors =
                  replacement.scalar⁻¹ ::
                    (eliminateForeignLabels P newLeft newRight
                      family next).factors := by
            rw [eliminateForeignLabels.eq_1]
            simp only [dite_eq_right hzero]
            rfl
          rw [hfactors] at hmem
          rcases List.mem_cons.mp hmem with rfl | htail
          · exact family.replacement_inverseScalar_mem
              P newLeft newRight host removed hforeign
          · exact hrec factor htail
  exact aux _ host rfl

/-- The fixed-field coordinate height theorem applies directly to the
accumulated correction product and its exact number of factors. -/
theorem eliminateForeignLabels_correction_coordinateBound
    {d : ℕ} (P : Presentation d)
    (newLeft newRight : List (Statement.Signature P.K d))
    (family : FixedPaletteSubstitution P newLeft newRight)
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight)) :
    let weights := family.inverseScalarWeights P newLeft newRight
    let values := P.heightValues weights
    let result := eliminateForeignLabels P newLeft newRight family host
    P.CoordinateBound
      ((commonDenominator values) ^
        (foreignVertexCount P.palette host.code + 1))
      (commonNumeratorBound values *
        (P.dimension * commonNumeratorBound values) ^
          foreignVertexCount P.palette host.code)
      result.correction := by
  let weights := family.inverseScalarWeights P newLeft newRight
  let result := eliminateForeignLabels P newLeft newRight family host
  have hbound := P.coordinateBound_listProd
    weights result.factors
      (eliminateForeignLabels_factors_mem
        P newLeft newRight family host)
  rw [result.factors_length] at hbound
  rw [←result.correction_eq_prod] at hbound
  exact hbound

/-- The correction's rational-coordinate word grows linearly in the
number of replaced vertices, with constants fixed by the gadget table. -/
theorem eliminateForeignLabels_correction_bitSize_le
    {d : ℕ} (P : Presentation d)
    (newLeft newRight : List (Statement.Signature P.K d))
    (family : FixedPaletteSubstitution P newLeft newRight)
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight)) :
    let weights := family.inverseScalarWeights P newLeft newRight
    let result := eliminateForeignLabels P newLeft newRight family host
    P.bitEncoding.size result.correction ≤
      4 * (2 + P.dimension *
        (5 + 2 * ((foreignVertexCount P.palette host.code + 1) *
          Nat.size (finiteProductHeightBase P weights) + 1))) := by
  let weights := family.inverseScalarWeights P newLeft newRight
  let result := eliminateForeignLabels P newLeft newRight family host
  have hsize := finiteProduct_bitSize_le
    P weights result.factors
      (eliminateForeignLabels_factors_mem
        P newLeft newRight family host)
  rw [result.factors_length] at hsize
  rw [←result.correction_eq_prod] at hsize
  exact hsize

/-- The challenge's public value encoding inherits the same linear
bound, up to its fixed coordinate-reserialization factor. -/
theorem eliminateForeignLabels_correction_valueBits_le
    {d : ℕ} (P : Presentation d)
    (newLeft newRight : List (Statement.Signature P.K d))
    (family : FixedPaletteSubstitution P newLeft newRight)
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight)) :
    let weights := family.inverseScalarWeights P newLeft newRight
    let result := eliminateForeignLabels P newLeft newRight family host
    (valueBitEncoding P).size result.correction ≤
      12 * (4 * (2 + P.dimension *
        (5 + 2 * ((foreignVertexCount P.palette host.code + 1) *
          Nat.size (finiteProductHeightBase P weights) + 1)))) := by
  let result := eliminateForeignLabels P newLeft newRight family host
  have hconvert :=
    valueBitEncoding_size_le_twelve_coordinateRatBitEncoding_size
      P result.correction
  rw [coordinateRatBitEncoding_eq_bitEncoding] at hconvert
  exact hconvert.trans
    (Nat.mul_le_mul_left 12
      (eliminateForeignLabels_correction_bitSize_le
        P newLeft newRight family host))

end Undec.Core.Holant.Bridge
