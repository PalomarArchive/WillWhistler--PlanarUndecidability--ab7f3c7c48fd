module

public import Undec.Core.Holant.Complexity.Structured.FixedNaturalPolynomialEval
public import Undec.Core.Holant.Complexity.Structured.PhysicalEncodingSize

/-! A polynomial number of physical markers for the rounds of an adaptive reduction. -/

@[expose] public section

namespace Undec.Recognition

open Undec.Core.Holant Undec.Core.Holant.Complexity Undec.Core.Holant.Complexity.Structured

/-- Emit one marker for each round of a fixed polynomial schedule on a raw bit word. -/
noncomputable def roundSchedule (p : Polynomial ℕ) :
    Program (List Bool) (List Unit) bitstringEncoding (listBitEncoding unitBitEncoding) :=
  unaryMarkers.comp ((fixedNaturalPolynomialEval p).comp (physicalEncodingSizeUnary bitstringEncoding))

@[simp] theorem roundSchedule_run (p : Polynomial ℕ) (input : List Bool) :
    (roundSchedule p).run input = List.replicate (p.eval input.length) () := by
  simp [roundSchedule, unaryMarkers]

end Undec.Recognition
