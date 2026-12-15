module

public import Undec.Core.Holant.Source.MapOrderedVertexConnectivity
public import Undec.Core.Holant.Source.CanonicalMapPortConnectivity

/-!
# Physical vertex edges of an ordered map and its closed shape

An ordered map presentation preserves the pairing and all vertex
ports exactly. Its dart-based physical-edge relation is therefore
equivalent to the shape-code port-pairing relation used in oriented
substitution.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.MapOrderedShapePresentation

open Undec.Core.Holant.Diagram

variable {code : MapCode}
    (presentation : MapOrderedShapePresentation code)

theorem physicalVertexStep_iff_toShapeCode
    (hwell : code.WellFormed)
    (first second : Fin presentation.vertexCount) :
    presentation.PhysicalVertexStep first second ↔
      Undec.Core.Holant.Source.ShapeCode.PhysicalVertexStep
        presentation.toShapeCode first second := by
  constructor
  · rintro ⟨dart, hfirst, hsecond⟩
    have hfirstAttach :
        presentation.toShapeCode.attach dart = Sum.inl first := by
      change Sum.inl (presentation.vertexOf dart) = Sum.inl first
      rw [hfirst]
    have hsecondAttach :
        presentation.toShapeCode.attach (code.pairing dart) =
          Sum.inl second := by
      change Sum.inl (presentation.vertexOf (code.pairing dart)) =
        Sum.inl second
      rw [hsecond]
    obtain ⟨firstPort, hfirstPort⟩ :=
      (presentation.toShapeCode_wellFormed hwell).portFlag_complete
        first dart hfirstAttach
    obtain ⟨secondPort, hsecondPort⟩ :=
      (presentation.toShapeCode_wellFormed hwell).portFlag_complete
        second (code.pairing dart) hsecondAttach
    exact ⟨firstPort, secondPort, by
      rw [hfirstPort, hsecondPort]
      rfl⟩
  · rintro ⟨firstPort, secondPort, hpair⟩
    refine ⟨presentation.flagEquiv ⟨first, firstPort⟩,
      presentation.vertexOf_flagEquiv first firstPort, ?_⟩
    change presentation.vertexOf
        (presentation.toShapeCode.pairing
          (presentation.toShapeCode.portFlag first firstPort)) =
      second
    rw [hpair]
    exact presentation.vertexOf_flagEquiv second secondPort

end Undec.Core.Holant.Source.MapOrderedShapePresentation
