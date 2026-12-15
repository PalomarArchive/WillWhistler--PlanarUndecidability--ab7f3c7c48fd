module

public import Undec.Core.Holant.Source.CombinatorialComponents
public import Undec.Core.Holant.Source.EmbeddedDiagram

/-!
# Componentwise source predicates for embedded open diagrams

After the ordered boundary is collapsed to the distinguished outer vertex,
an embedded open diagram may still contain several closed components or no
darts at all.  This module lifts `MapCode.HasTotalGenus` to that general
source convention while retaining the existing connected
`EmbeddedShapeCode.HasGenus` API.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.EmbeddedShapeCode

/-- Structural embedding validity together with a declared sum of genera
over all nonempty boundary-closed map components. -/
def HasTotalGenus
    (code : EmbeddedShapeCode) (totalGenus : ℕ) : Prop :=
  code.WellFormed ∧
    code.toMapCode.HasTotalGenus totalGenus

/-- Componentwise outer-planarity of a possibly disconnected or empty
embedded open diagram. -/
def IsComponentwiseOuterPlane
    (code : EmbeddedShapeCode) : Prop :=
  code.HasTotalGenus 0

/-- The componentwise total-genus source predicate is decidable. -/
instance instDecidableHasTotalGenus
    (code : EmbeddedShapeCode) (totalGenus : ℕ) :
    Decidable (code.HasTotalGenus totalGenus) := by
  unfold HasTotalGenus
  infer_instance

/-- Componentwise outer-planarity is decidable. -/
instance instDecidableIsComponentwiseOuterPlane
    (code : EmbeddedShapeCode) :
    Decidable code.IsComponentwiseOuterPlane := by
  unfold IsComponentwiseOuterPlane
  infer_instance

/-- For a nonempty connected boundary-closed map, the componentwise and
connected embedded genus predicates agree. -/
theorem hasTotalGenus_iff_hasGenus_of_connected
    (code : EmbeddedShapeCode) (totalGenus : ℕ)
    (hconnected : code.toMapCode.Connected)
    (hnonempty : 0 < code.toMapCode.dartCount) :
    code.HasTotalGenus totalGenus ↔
      code.HasGenus totalGenus := by
  unfold HasTotalGenus EmbeddedShapeCode.HasGenus
  rw [MapCode.hasTotalGenus_iff_hasGenus_of_connected
    code.toMapCode totalGenus hconnected hnonempty]

/-- For a nonempty connected boundary-closed map, componentwise
outer-planarity agrees with the original connected outer-plane predicate. -/
theorem isComponentwiseOuterPlane_iff_isOuterPlane_of_connected
    (code : EmbeddedShapeCode)
    (hconnected : code.toMapCode.Connected)
    (hnonempty : 0 < code.toMapCode.dartCount) :
    code.IsComponentwiseOuterPlane ↔
      code.IsOuterPlane := by
  unfold IsComponentwiseOuterPlane HasTotalGenus
    EmbeddedShapeCode.IsOuterPlane
  constructor
  · rintro ⟨hwell, htotal⟩
    refine ⟨hwell, ?_⟩
    apply
      code.toMapCode.isPlane_iff_hasGenus_zero.mpr
    exact
      (MapCode.hasTotalGenus_iff_hasGenus_of_connected
        code.toMapCode 0 hconnected hnonempty).mp
          htotal
  · rintro ⟨hwell, hplane⟩
    refine ⟨hwell, ?_⟩
    apply
      (MapCode.hasTotalGenus_iff_hasGenus_of_connected
        code.toMapCode 0 hconnected hnonempty).mpr
    exact
      code.toMapCode.isPlane_iff_hasGenus_zero.mp
        hplane

end Undec.Core.Holant.Source.EmbeddedShapeCode
