module

public import Undec.Core.Holant.Source.MapOrderedRowsCertificate
public import Undec.Core.Holant.Diagram.Encoding

/-!
# Raw shape fields of an ordered map presentation

The certified rows are literally the arity and numeric port tables of
the corresponding raw-backed closed shape. This equality allows the
physical nested-row writer to feed the existing shape machines.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

open Undec.Core.Holant.Diagram

theorem MapOrderedRowsCertificate.rawShape_arity
    {code : MapCode} (certificate : MapOrderedRowsCertificate code) :
    (RawShapeCode.ofShapeCode certificate.toPresentation.toShapeCode).arity =
      certificate.rows.map List.length := by
  simp [RawShapeCode.ofShapeCode,
    MapOrderedRowsCertificate.toPresentation,
    MapOrderedShapePresentation.toShapeCode,
    List.ofFn_getElem_eq_map]

theorem MapOrderedRowsCertificate.rawShape_portFlag
    {code : MapCode} (certificate : MapOrderedRowsCertificate code) :
    (RawShapeCode.ofShapeCode certificate.toPresentation.toShapeCode).portFlag =
      certificate.rows.map (List.map Fin.val) := by
  change
    (List.ofFn fun vertex : Fin certificate.rows.length =>
      (List.ofFn fun port : Fin (certificate.rows.get vertex).length =>
        certificate.toPresentation.flagEquiv ⟨vertex, port⟩).map Fin.val) =
      certificate.rows.map (List.map Fin.val)
  simp_rw [certificate.toPresentation_flagEquiv]
  simp only [List.ofFn_get]
  exact List.ofFn_getElem_eq_map certificate.rows (List.map Fin.val)

end Undec.Core.Holant.Source
