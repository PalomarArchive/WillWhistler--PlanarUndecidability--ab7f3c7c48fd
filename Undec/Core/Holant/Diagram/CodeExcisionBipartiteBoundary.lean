module

public import Undec.Core.Holant.Diagram.CodeVertexExcision
public import Undec.Core.Holant.Diagram.CodeGlueBipartite

/-!
# Colours at the cut legs of a closed bipartite shape

When a closed shape is cut at a vertex, each removed port becomes a new
boundary flag. Its old partner cannot be an old boundary flag, so it is a
port of a surviving vertex. Bipartiteness makes that vertex's colour
opposite to the removed vertex's colour.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.ShapeCode

/-- The side assigned to each surviving vertex after numeric excision. -/
def excisedVertexColour
    (code : ShapeCode) (removed : Fin code.vertexCount)
    (colour : Fin code.vertexCount → Bool) :
    Fin (code.vertexCount - 1) → Bool :=
  fun vertex => colour
    (((code.survivingVertexEquiv removed).symm vertex).val)

/-- Every new cut boundary of a closed bipartite shape reaches a vertex
of the opposite colour. -/
theorem exciseVertex_cutBoundaryEndColour
    (code : ShapeCode) (hwell : code.WellFormed)
    (removed : Fin code.vertexCount)
    (colour : Fin code.vertexCount → Bool)
    (hcolour : code.IsBipartite colour)
    (hclosed : code.boundaryCount = 0)
    (port : Fin (code.arity removed)) :
    (code.exciseVertex hwell removed).BoundaryEndColour
      (excisedVertexColour code removed colour)
      (Fin.natAdd code.boundaryCount port)
      (!colour removed) := by
  let partner := code.pairing (code.portFlag removed port)
  cases hatt : code.attach partner with
  | inr oldBoundary =>
      have impossible : Fin 0 := Fin.cast hclosed oldBoundary
      exact impossible.elim0
  | inl vertex =>
      obtain ⟨partnerPort, hpartner⟩ :=
        hwell.portFlag_complete vertex partner hatt
      have hpair : code.pairing (code.portFlag removed port) =
          code.portFlag vertex partnerPort := hpartner.symm
      have hopposite := hcolour removed port vertex partnerPort hpair
      have hvertex : vertex ≠ removed := by
        intro heq
        subst vertex
        exact hopposite rfl
      let survivor : Fin (code.vertexCount - 1) :=
        code.survivingVertexEquiv removed ⟨vertex, hvertex⟩
      have hsurvivor :
          (((code.survivingVertexEquiv removed).symm survivor).val) =
            vertex := by
        simp [survivor]
      let oldPort : Fin
          (code.arity
            (((code.survivingVertexEquiv removed).symm survivor).val)) :=
        Fin.cast (congrArg code.arity hsurvivor).symm partnerPort
      let newPort : Fin
          ((code.exciseVertex hwell removed).arity survivor) :=
        Fin.cast
          (code.exciseVertex_arity hwell removed survivor).symm
          oldPort
      refine ⟨survivor, newPort, ?_, ?_⟩
      · change (code.exciseVertex hwell removed).pairing
          ((code.exciseVertex hwell removed).boundaryFlag
            (Fin.natAdd code.boundaryCount port)) =
          (code.exciseVertex hwell removed).portFlag
            survivor newPort
        rw [code.exciseVertex_boundaryFlag_port,
          code.exciseVertex_portFlag]
        change code.pairing (code.portFlag removed port) =
          code.portFlag
            (((code.survivingVertexEquiv removed).symm survivor).val)
            oldPort
        convert hpair using 1
        clear_value survivor
        cases hsurvivor
        simpa [oldPort]
      · change colour
          (((code.survivingVertexEquiv removed).symm survivor).val) =
            !colour removed
        rw [hsurvivor]
        cases hremoved : colour removed <;>
          cases hsurviving : colour vertex <;>
          simp_all

end Undec.Core.Holant.Diagram.ShapeCode
