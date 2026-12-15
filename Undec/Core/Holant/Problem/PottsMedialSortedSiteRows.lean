module

public import Undec.Core.Holant.Problem.PottsMedialRawCode
public import Undec.Core.Holant.Problem.PlanarPottsRadialRepresentativeList
public import Mathlib.Tactic

/-!
# Source-paid ordering of medial site rows

The semantic row numbering in the medial raw code is exactly the
increasing list obtained by scanning the source pairing table and
retaining the smaller dart of each paired edge. This identifies the
row order with an already costed source-table scan.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.PottsMedial

open Undec.Core.Holant.Source

/-- The medial site number is the existing increasing source-edge
number, with the same lower-endpoint carrier. -/
theorem siteRowNumbering_eq_radial
    (code : MapCode) (hwell : code.WellFormed) :
    siteRowNumbering code hwell =
      Undec.Core.Holant.Problem.radialRepresentativeNumbering code hwell := by
  rfl

/-- Site row `i` is the `i`th smaller paired dart in the source's
numeric dart scan. -/
theorem siteRowLowerList_eq_scan
    (code : MapCode) (hwell : code.WellFormed) :
    ((List.finRange code.dartCount).filter
      (fun dart => decide (dart < code.pairing dart))) =
      List.ofFn (fun i : Fin code.edgeCount =>
        ((siteRowNumbering code hwell).symm i).val) := by
  rw [siteRowNumbering_eq_radial]
  exact Undec.Core.Holant.Problem.radialRepresentativeLowerList_eq_orderIso
    code hwell

/-- Looking up a representative in the scanned source table recovers
its medial site row number. -/
theorem siteRowLowerList_idxOf
    (code : MapCode) (hwell : code.WellFormed)
    (representative : Undec.Core.Holant.Source.FinitePairing.LowerEndpoint
      code.pairing) :
    (((List.finRange code.dartCount).filter
      (fun dart => decide (dart < code.pairing dart))).map Fin.val).idxOf
        representative.val.val =
      (siteRowNumbering code hwell representative).val := by
  rw [siteRowNumbering_eq_radial]
  exact Undec.Core.Holant.Problem.radialRepresentativeLowerList_idxOf
    code hwell representative

end Undec.Core.Holant.Problem.PottsMedial
