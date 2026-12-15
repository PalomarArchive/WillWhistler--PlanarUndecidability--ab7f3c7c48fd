module

public import Undec.Core.Holant.Problem.PlanarThreeColouringOneWayConverterCore
public import Undec.Core.Holant.Problem.CountingOneInThreeNorEqv

/-!
# The finite colour kernel of a sector-propagating clause

Barbanchon, Figure 15, places a triangle `i,j,k` behind three one-way
converters. Its lower reference-pair connections force `i ≠ gray` and
`k ≠ black`; each converter sees one triangle colour and one external
signal colour. This file proves the exact finite colour law of that
network using the checked physical converter-core relation.

The three ordered reference pairs are boundary resources of the eventual
plane gadget. The theorem below is a semantic kernel, not a claim that
the seven-vertex converter cores can be embedded in the Figure 15
sector order. A physical `MapCode` and its ordered-sector certificate
remain necessary.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

/-- The terminal colour representing one source Boolean value in a
specified ordered `(black, gray)` frame. -/
def sectorClauseSignalColour (black gray : Fin 3) (bit : Bool) : Fin 3 :=
  if bit then thirdColour black gray else black

/-- The triangle, its two direct reference-colour guards, and the three
physical one-way converter terminal relations. -/
def SectorClauseTriangleValid
    (black gray : Fin 3) (bits : Fin 3 → Bool)
    (triangle : Fin 3 → Fin 3) : Prop :=
  triangle 0 ≠ triangle 1 ∧
  triangle 1 ≠ triangle 2 ∧
  triangle 2 ≠ triangle 0 ∧
  triangle 0 ≠ gray ∧
  triangle 2 ≠ black ∧
  (∀ port : Fin 3,
    OneWayConverterCoreRelation black gray
      (sectorClauseSignalColour black gray (bits port))
      (triangle port))

instance (black gray : Fin 3) (bits : Fin 3 → Bool)
    (triangle : Fin 3 → Fin 3) :
    Decidable (SectorClauseTriangleValid black gray bits triangle) := by
  unfold SectorClauseTriangleValid
  infer_instance

def SectorClauseTriangleFibre
    (black gray : Fin 3) (bits : Fin 3 → Bool) :=
  {triangle : Fin 3 → Fin 3 //
    SectorClauseTriangleValid black gray bits triangle}

instance (black gray : Fin 3) (bits : Fin 3 → Bool) :
    Fintype (SectorClauseTriangleFibre black gray bits) :=
  Subtype.fintype _

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- Exactly one triangle colouring survives each satisfying
one-in-three signal triple, for any distinct ordered palette pair;
there is no surviving triangle otherwise. -/
theorem sectorClauseTriangleFibre_card
    (black gray : Fin 3) (bits : Fin 3 → Bool) :
    Fintype.card (SectorClauseTriangleFibre black gray bits) =
      if black ≠ gray ∧ OneInThree (bits 0) (bits 1) (bits 2)
      then 1 else 0 := by
  fin_cases bits <;> fin_cases black <;> fin_cases gray <;> decide

end Undec.Core.Holant.Problem
