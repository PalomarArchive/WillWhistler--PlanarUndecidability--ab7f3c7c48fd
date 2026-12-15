module

public import Undec.Core.Holant.Problem.PottsMedialPhysicalValue
public import Undec.Core.Holant.Statement.RawCodeSizeUpper
public import Undec.Core.Holant.Problem.PlanarPottsAnchor

/-!
# Size of the numeric medial query

The source pays for every site and turn row and for both endpoints of
every cable edge. This is the public word-size step before a standard
TM2 printer for the raw code.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.PottsMedial

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Problem

/-- Exact structural upper bound for the encoded medial raw code. -/
theorem rawCode_wordLength_le_structure
    {d : ℕ} (P : Presentation d) (u : ℕ)
    (R : DirectPaletteResources P u)
    (input : PlanarPottsInput) :
    (encodeRawCode (rawCode P u R input)).length ≤
      9 + ((input.val.dartCount * 2) * u) +
        (7 + max R.siteLabel.val R.turnLabel.val) *
          (input.val.edgeCount + input.val.dartCount * u) +
        (((input.val.dartCount * 2) * u) + 1) *
          (((input.val.dartCount * 2) * u) +
            ((input.val.dartCount * 2) * u)) := by
  let code := rawCode P u R input
  have hwell := rawCode_wellFormed P u R input
  have hleftLabel :
      ∀ row ∈ code.left,
        row.label ≤ max R.siteLabel.val R.turnLabel.val := by
    intro row hrow
    change row ∈ rowsFromEquiv R.siteLabel.val
      (siteRowEdgeEquiv input.val input.property.1 u) at hrow
    rw [rowsFromEquiv_label R.siteLabel.val
      (siteRowEdgeEquiv input.val input.property.1 u)
      row hrow]
    exact le_max_left _ _
  have hrightLabel :
      ∀ row ∈ code.right,
        row.label ≤ max R.siteLabel.val R.turnLabel.val := by
    intro row hrow
    change row ∈ rowsFromEquiv R.turnLabel.val
      (turnRowEdgeEquiv input.val input.property.1 u) at hrow
    rw [rowsFromEquiv_label R.turnLabel.val
      (turnRowEdgeEquiv input.val input.property.1 u)
      row hrow]
    exact le_max_right _ _
  have hstructure := encodeRawCode_length_le_structure
    code (max R.siteLabel.val R.turnLabel.val)
    hleftLabel hrightLabel
  have hleftPorts :
      (sidePorts code.left).length = code.edgeCount :=
    sidePorts_length_of_count_one code.left hwell.2.2.1
  have hrightPorts :
      (sidePorts code.right).length = code.edgeCount :=
    sidePorts_length_of_count_one code.right hwell.2.2.2
  rw [hleftPorts, hrightPorts] at hstructure
  simpa only [code, rawCode, rowsFromEquiv_length]
    using hstructure

/-- For fixed cable width and fixed palette labels, the raw query
word has a quadratic source-length bound. -/
theorem rawCode_wordLength_le_sourcePolynomial
    {d : ℕ} (P : Presentation d) (u : ℕ)
    (R : DirectPaletteResources P u)
    (input : PlanarPottsInput) :
    (encodeRawCode (rawCode P u R input)).length ≤
      let L := (encodePlanarPottsInput input).length
      let C := (L * 2) * u
      9 + C +
        (7 + max R.siteLabel.val R.turnLabel.val) *
          (L + L * u) +
        (C + 1) * (C + C) := by
  let L := (encodePlanarPottsInput input).length
  let C := (L * 2) * u
  have hdart : input.val.dartCount ≤ L :=
    dartCount_le_encodePlanarPottsInput_length input
  have hedge : input.val.edgeCount ≤ L := by
    change input.val.dartCount / 2 ≤ L
    exact (Nat.div_le_self _ _).trans hdart
  have hwidth : input.val.dartCount * u ≤ L * u :=
    Nat.mul_le_mul_right u hdart
  have hcable :
      (input.val.dartCount * 2) * u ≤ C := by
    exact Nat.mul_le_mul_right u
      (Nat.mul_le_mul_right 2 hdart)
  have hrowTerm :
      (7 + max R.siteLabel.val R.turnLabel.val) *
          (input.val.edgeCount + input.val.dartCount * u) ≤
        (7 + max R.siteLabel.val R.turnLabel.val) *
          (L + L * u) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add hedge hwidth)
  have hportTerm :
      (((input.val.dartCount * 2) * u) + 1) *
          (((input.val.dartCount * 2) * u) +
            ((input.val.dartCount * 2) * u)) ≤
        (C + 1) * (C + C) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hstructure := rawCode_wordLength_le_structure
    P u R input
  have htarget :
      (encodeRawCode (rawCode P u R input)).length ≤
        9 + C +
          (7 + max R.siteLabel.val R.turnLabel.val) *
            (L + L * u) +
          (C + 1) * (C + C) := by
    omega
  simpa only [L, C] using htarget

/-- A fixed polynomial that pays for one bracketed medial query. -/
noncomputable def rawCodeSingletonQueryPolynomial
    {d : ℕ} (P : Presentation d) (u : ℕ)
    (R : DirectPaletteResources P u) : Polynomial ℕ :=
  Polynomial.C 12 +
    Polynomial.C (2 * u) * Polynomial.X +
    Polynomial.C (7 + max R.siteLabel.val R.turnLabel.val) *
      (Polynomial.X + Polynomial.C u * Polynomial.X) +
    (Polynomial.C (2 * u) * Polynomial.X + 1) *
      (Polynomial.C (2 * u) * Polynomial.X +
        Polynomial.C (2 * u) * Polynomial.X)

/-- The exact singleton query encoding obeys the polynomial bound
used by the finite-query interface. -/
theorem rawCode_singletonWordLength_le_polynomial
    {d : ℕ} (P : Presentation d) (u : ℕ)
    (R : DirectPaletteResources P u)
    (input : PlanarPottsInput) :
    (encodeList encodeRawCode [rawCode P u R input]).length ≤
      (rawCodeSingletonQueryPolynomial P u R).eval
        (encodePlanarPottsInput input).length := by
  let L := (encodePlanarPottsInput input).length
  have hraw := rawCode_wordLength_le_sourcePolynomial
    P u R input
  have hlist :
      (encodeList encodeRawCode [rawCode P u R input]).length =
        3 + (encodeRawCode (rawCode P u R input)).length := by
    simp [encodeList]
    omega
  rw [hlist]
  simp only [rawCodeSingletonQueryPolynomial,
    Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one]
  dsimp only at hraw
  nlinarith [hraw]

end Undec.Core.Holant.Problem.PottsMedial
