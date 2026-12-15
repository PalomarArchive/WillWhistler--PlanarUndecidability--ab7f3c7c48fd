module

public import Undec.Core.Holant.Bridge.PottsPositiveIntegerPoint
public import Undec.Core.Holant.Statement.FieldArithmeticProgram

/-!
# Potts source presentations over an existing exact field

A physical cable query may use a `d`-state palette while its Potts
source has `q` states. Retargeting the presentation changes the spin
domain and finite palette but retains the exact coefficient field,
rational coordinates, and output encoding. This does not construct a
gadget or a reduction between the two palettes.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Problem

/-- The `q`-state Potts palette at weight `v`, represented in the exact
field and coordinate basis already supplied by `P`. -/
noncomputable def pottsRetargetPresentation
    {d : ℕ} (P : Presentation d) (q : ℕ) (v : P.K) :
    Presentation q where
  K := P.K
  field := P.field
  algebra := P.algebra
  dimension := P.dimension
  coordinates := P.coordinates
  intoQbar := P.intoQbar
  palette := Potts.qFixedPalette q v

@[simp] theorem pottsRetargetPresentation_palette
    {d : ℕ} (P : Presentation d) (q : ℕ) (v : P.K) :
    (pottsRetargetPresentation P q v).palette =
      Potts.qFixedPalette q v := rfl

@[simp] theorem pottsRetargetPresentation_encodeValue
    {d : ℕ} (P : Presentation d) (q : ℕ) (v value : P.K) :
    encodeValue (pottsRetargetPresentation P q v) value =
      encodeValue P value := rfl

@[simp] theorem pottsRetargetPresentation_bitEncoding_encode
    {d : ℕ} (P : Presentation d) (q : ℕ) (v value : P.K) :
    (pottsRetargetPresentation P q v).bitEncoding.encode value =
      P.bitEncoding.encode value := rfl

/-- The hard fixed Potts point is available in the source presentation
over the target palette's exact coefficient field. -/
theorem planarPositivePottsPointSharpPComplete_retarget
    {d : ℕ} (P : Presentation d) (q : ℕ) (hq : 4 ≤ q) :
    PlanarPottsPointSharpPComplete
      (pottsRetargetPresentation P q (1 : P.K)) (1 : P.K) :=
  planarPositivePottsPointSharpPComplete hq
    (pottsRetargetPresentation P q (1 : P.K))

/-- A positive-width cable on a domain with at least two states has a
Potts source of at least four spins, in the same exact field. -/
theorem planarCablePottsPointSharpPComplete
    {d : ℕ} (P : Presentation d) (u : ℕ)
    (hd : 2 ≤ d) (hu : 1 ≤ u) :
    PlanarPottsPointSharpPComplete
      (pottsRetargetPresentation P (d ^ (2 * u)) (1 : P.K))
      (1 : P.K) := by
  have htwo : 2 ≤ 2 * u := by omega
  have hbase : 4 ≤ d ^ 2 := by nlinarith
  have hpow : d ^ 2 ≤ d ^ (2 * u) :=
    Nat.pow_le_pow_right (by omega) htwo
  exact planarPositivePottsPointSharpPComplete_retarget
    P (d ^ (2 * u)) (hbase.trans hpow)

/-- The partition-loop diagonal point uses the same exact coefficient
field as the original palette, despite its `n²`-state source domain. -/
theorem planarPartitionLoopPottsPointSharpPComplete_retarget
    {d : ℕ} (P : Presentation d) (n : ℕ) (hn : 2 ≤ n) :
    PlanarPottsPointSharpPComplete
      (pottsRetargetPresentation P (n ^ 2) (n : P.K)) (n : P.K) := by
  have hq : 4 ≤ n ^ 2 := by nlinarith
  exact planarPositiveIntegerPottsPointSharpPComplete hq
    (pottsRetargetPresentation P (n ^ 2) (n : P.K))
    n (by omega)

end Undec.Core.Holant.Bridge
