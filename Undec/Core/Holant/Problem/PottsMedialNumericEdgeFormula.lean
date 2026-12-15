module

public import Undec.Core.Holant.Problem.PottsMedialRawCode
public import Undec.Core.Holant.Problem.PlanarPottsDartExpansionNumeric
public import Mathlib.Tactic

/-!
# Arithmetic names for the medial cable ports

The numeric writer uses a total arithmetic function on source dart,
role, and strand. These lemmas identify that function with the typed
port-to-edge equivalences used by the exact raw code.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.PottsMedial

open Undec.Core.Holant.Source
open Undec.Core.Holant.Statement

/-- Total numeric edge name for any natural indices. -/
def numericCableEdge (u dart role strand : ℕ) : ℕ :=
  (2 * dart + role) * u + strand

theorem cableEdgeEquiv_val
    (code : MapCode) (u : ℕ)
    (dart : Fin code.dartCount) (role : Bool) (strand : Fin u) :
    (cableEdgeEquiv code u ((dart, role), strand)).val =
      numericCableEdge u dart.val (if role then 1 else 0) strand.val := by
  cases role <;>
    simp [cableEdgeEquiv, numericCableEdge,
      finProdFinEquiv_apply_val, finTwoEquiv] <;>
    ring

theorem siteRowEdgeEquiv_side0_val
    (code : MapCode) (hwell : code.WellFormed) (u : ℕ)
    (representative : Undec.Core.Holant.Source.FinitePairing.LowerEndpoint
      code.pairing) (strand : Fin u) :
    (siteRowEdgeEquiv code hwell u
      (siteRowNumbering code hwell representative,
        finProdFinEquiv ((0 : Fin 4), strand))).val =
      numericCableEdge u representative.val.val 0 strand.val := by
  simp [siteRowEdgeEquiv, siteNumericEdgeEquiv,
    siteCablePortEquiv_side0, cableEdgeEquiv_val]

theorem siteRowEdgeEquiv_side1_val
    (code : MapCode) (hwell : code.WellFormed) (u : ℕ)
    (representative : Undec.Core.Holant.Source.FinitePairing.LowerEndpoint
      code.pairing) (strand : Fin u) :
    (siteRowEdgeEquiv code hwell u
      (siteRowNumbering code hwell representative,
        finProdFinEquiv ((1 : Fin 4), strand))).val =
      numericCableEdge u representative.val.val 1
        (Fin.rev strand).val := by
  simp [siteRowEdgeEquiv, siteNumericEdgeEquiv,
    siteCablePortEquiv_side1, cableEdgeEquiv_val]

theorem siteRowEdgeEquiv_side2_val
    (code : MapCode) (hwell : code.WellFormed) (u : ℕ)
    (representative : Undec.Core.Holant.Source.FinitePairing.LowerEndpoint
      code.pairing) (strand : Fin u) :
    (siteRowEdgeEquiv code hwell u
      (siteRowNumbering code hwell representative,
        finProdFinEquiv ((2 : Fin 4), strand))).val =
      numericCableEdge u (code.pairing representative.val).val 0
        strand.val := by
  simp [siteRowEdgeEquiv, siteNumericEdgeEquiv,
    siteCablePortEquiv_side2, cableEdgeEquiv_val]

theorem siteRowEdgeEquiv_side3_val
    (code : MapCode) (hwell : code.WellFormed) (u : ℕ)
    (representative : Undec.Core.Holant.Source.FinitePairing.LowerEndpoint
      code.pairing) (strand : Fin u) :
    (siteRowEdgeEquiv code hwell u
      (siteRowNumbering code hwell representative,
        finProdFinEquiv ((3 : Fin 4), strand))).val =
      numericCableEdge u (code.pairing representative.val).val 1
        (Fin.rev strand).val := by
  simp [siteRowEdgeEquiv, siteNumericEdgeEquiv,
    siteCablePortEquiv_side3, cableEdgeEquiv_val]

theorem turnRowEdgeEquiv_left_val
    (code : MapCode) (hwell : code.WellFormed) (u : ℕ)
    (dart : Fin code.dartCount) (strand : Fin u) :
    (turnRowEdgeEquiv code hwell u
      (finProdFinEquiv (dart, strand), 0)).val =
      numericCableEdge u dart.val 0 strand.val := by
  have hzero : finTwoEquiv (0 : Fin 2) = false := rfl
  simp [turnRowEdgeEquiv, turnNumericEdgeEquiv,
    turnCablePortEquiv, hzero, cableEdgeEquiv_val]

theorem turnRowEdgeEquiv_right_val
    (code : MapCode) (hwell : code.WellFormed) (u : ℕ)
    (dart : Fin code.dartCount) (strand : Fin u) :
    (turnRowEdgeEquiv code hwell u
      (finProdFinEquiv (dart, strand), 1)).val =
      numericCableEdge u
        ((code.rotationPermutation hwell).symm dart).val 1
        strand.val := by
  have hone : finTwoEquiv (1 : Fin 2) = true := rfl
  simp [turnRowEdgeEquiv, turnNumericEdgeEquiv,
    turnCablePortEquiv, hone, cableEdgeEquiv_val]

end Undec.Core.Holant.Problem.PottsMedial
