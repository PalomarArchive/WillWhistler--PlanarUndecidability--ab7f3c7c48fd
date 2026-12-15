module

public import Undec.Network.IntegerFiveCubic
public import Undec.Core.Holant.Problem.PlanarPottsRepresentativeIndex
public import Undec.Core.Holant.Source.MapCanonicalOrbitRows

/-! Numerical port layout for the signed Potts queries of Theorem 9.20. -/

@[expose] public section

namespace Undec.IntegerFiveValues

open Core.Holant.Problem Core.Holant.Source

/-- Number each port by its tag and its original dart. Tag zero is the
port at the original vertex. Tags one and two are the two internal wires. -/
def cubicQueryEdge {D : ℕ} (tag : Fin 3) (dart : Fin D) : Fin (3 * D) :=
  finProdFinEquiv (tag, dart)

@[simp] theorem cubicQueryEdge_val {D : ℕ} (tag : Fin 3) (dart : Fin D) :
    (cubicQueryEdge tag dart).val = tag.val * D + dart.val := by
  change dart.val + D * tag.val = _
  ac_rfl

/-- At the other endpoint of the same edge, the two internal ports have
opposite orders along the two parallel wires. -/
def cubicQueryWireRow (input : PlanarPottsInput) (dart : Fin input.val.dartCount) :
    Row (3 * input.val.dartCount) :=
  ⟨0, [cubicQueryEdge 1 dart, cubicQueryEdge 2 (input.val.pairing dart)]⟩

/-- One cubic constraint per original dart, and two binary equality
vertices per original edge. The original vertices are equality vertices
whose ports remain in their source cyclic orders. -/
noncomputable abbrev cubicQueryCode (label : ℕ) (input : PlanarPottsInput) : Code where
  edgeCount := 3 * input.val.dartCount
  left := (List.finRange input.val.dartCount).map fun d =>
    ⟨label, [cubicQueryEdge 0 d, cubicQueryEdge 1 d, cubicQueryEdge 2 d]⟩
  right := ((input.val.canonicalOrderedRowsCertificate input.property.1).rows.map fun row =>
      ⟨0, row.map (cubicQueryEdge 0)⟩) ++
    (List.finRange input.val.dartCount).map (cubicQueryWireRow input)
  legs := []

@[simp] theorem cubicQueryCode_closed (label : ℕ) (input : PlanarPottsInput) :
    (cubicQueryCode label input).legs = [] := rfl

end Undec.IntegerFiveValues
