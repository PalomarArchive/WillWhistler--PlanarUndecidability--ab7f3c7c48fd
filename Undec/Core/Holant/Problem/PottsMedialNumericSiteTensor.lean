module

public import Undec.Core.Holant.Problem.PottsMedialNumericPortSchedule
public import Undec.Core.Holant.Problem.PottsMedialReversedSiteTensor

/-!
# Numeric medial site assignment and matrix entry

The numeric site schedule lists four width-`u` port blocks around
each source edge. Its successor blocks reverse strand order. This
file proves that a labeling of the medial wires, pulled back through
that schedule, is exactly the packed local site tensor assignment.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open Undec.Core.Holant.Source.FinitePairing
open Undec.Core.Holant.TwoUnitPlane

/-- The cable value carried by a medial site port. An own port reads
its source dart; a successor port reads that dart's vertex successor. -/
def pottsMedialPortCableValue
    {d u : ℕ} (code : MapCode)
    (label : Fin code.dartCount → (Fin u → Fin d))
    (port : PottsMedial.CablePort code u) : Fin d :=
  label (if port.1.2 then code.rotation port.1.1
    else port.1.1) port.2

/-- Pull a medial wire labeling back to the numeric four-block row of
one source-edge site. -/
noncomputable def pottsNumericSiteAssignment
    {d u : ℕ} (code : MapCode) (hwell : code.WellFormed)
    (representative : LowerEndpoint code.pairing)
    (label : Fin code.dartCount → (Fin u → Fin d)) :
    Fin (4 * u) → Fin d :=
  fun position =>
    pottsMedialPortCableValue code label
      (PottsMedial.siteCablePortEquiv code hwell u
        (representative, position))

/-- The numeric site row is the planar reversed-block packing of the
four cable labels used by the local medial matrix. -/
theorem pottsNumericSiteAssignment_eq_pack
    {d u : ℕ} (code : MapCode) (hwell : code.WellFormed)
    (representative : LowerEndpoint code.pairing)
    (label : Fin code.dartCount → (Fin u → Fin d)) :
    pottsNumericSiteAssignment code hwell representative label =
      pottsPackReversedSite
        (label representative.val)
        (label (code.rotation representative.val))
        (label (code.rotation (code.pairing representative.val)))
        (label (code.pairing representative.val)) := by
  funext position
  let e : Fin 4 × Fin u ≃ Fin (4 * u) := finProdFinEquiv
  obtain ⟨⟨side, strand⟩, rfl⟩ := e.surjective position
  fin_cases side
  · simp [pottsNumericSiteAssignment, pottsMedialPortCableValue,
      pottsPackReversedSite, pottsSiteCableBlock, e,
      PottsMedial.siteCablePortEquiv_side0]
  · simp [pottsNumericSiteAssignment, pottsMedialPortCableValue,
      pottsPackReversedSite, pottsSiteCableBlock, e,
      PottsMedial.siteCablePortEquiv_side1]
  · simp [pottsNumericSiteAssignment, pottsMedialPortCableValue,
      pottsPackReversedSite, pottsSiteCableBlock, e,
      PottsMedial.siteCablePortEquiv_side2]
  · simp [pottsNumericSiteAssignment, pottsMedialPortCableValue,
      pottsPackReversedSite, pottsSiteCableBlock, e,
      PottsMedial.siteCablePortEquiv_side3]

/-- The table read through the numeric site schedule is precisely the
local matrix entry in the proved medial contraction. -/
theorem pottsNumericSiteTensor_eq_edgePencil
    {K : Type} [Field K] (d u : ℕ)
    (input : PlanarPottsInput)
    (representative : LowerEndpoint input.val.pairing)
    (label : Fin input.val.dartCount → (Fin u → Fin d)) :
    pottsReversedSiteTensor (K := K) d u
      (pottsNumericSiteAssignment input.val input.property.1
        representative label) =
      matrixValue (F := K) (X := Fin u → Fin d)
        (1, (d : K) ^ u)
        (pottsMedialEdgeRow input label representative.val)
        (pottsMedialEdgeColumn input label representative.val) := by
  rw [pottsNumericSiteAssignment_eq_pack]
  exact pottsReversedSiteTensor_sourceEdge
    (K := K) d u input label representative.val

end Undec.Core.Holant.Problem
