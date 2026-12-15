module

public import Undec.Core.Holant.Complexity.Structured.IntegerAddition
public import Mathlib.Tactic

/-!
# Binary arithmetic for one diagonal colour-recovery term

The chromatic signed sum uses the exponent
`V - (R + (m-h) - e)/2` and sign `(-1)^(m-h)` for digit index `h`
and shifted coefficient index `e`. These programs realize that
arithmetic with the existing standard-TM2 binary operations. The
power of three is supplied by a separate source-paid framed-marker
program; no binary exponent is expanded without its source frames.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "I" => intBitEncoding
local notation "NN" => prodBitEncoding N N
local notation "NNNN" => prodBitEncoding NN NN
local notation "Input" => prodBitEncoding NNNN N

/-- Pure specification of the natural exponent for a single shifted
rank-digit coefficient. The truncation makes it total on arbitrary
binary inputs. -/
def diagonalColourExponent
    (m V R h exponent : ℕ) : ℕ :=
  V - (R + (m - h) - exponent) / 2

/-- Binary subtraction, addition, division by two and final
subtraction implementing the displayed exponent. Input layout is
`(((m,h),(R,e)),V)`. -/
noncomputable def diagonalColourExponentProgram :
    Program (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) ℕ Input N := by
  let packet : Program _ ((ℕ × ℕ) × (ℕ × ℕ)) Input NNNN :=
    projectFirst NNNN N
  let vertex : Program _ ℕ Input N :=
    projectSecond NNNN N
  let mh : Program _ (ℕ × ℕ) Input NN :=
    (projectFirst NN NN).comp packet
  let re : Program _ (ℕ × ℕ) Input NN :=
    (projectSecond NN NN).comp packet
  let m : Program _ ℕ Input N :=
    (projectFirst N N).comp mh
  let h : Program _ ℕ Input N :=
    (projectSecond N N).comp mh
  let rank : Program _ ℕ Input N :=
    (projectFirst N N).comp re
  let exponent : Program _ ℕ Input N :=
    (projectSecond N N).comp re
  let selectedSize := subtract.comp (m.fanout h)
  let numerator := add.comp (rank.fanout selectedSize)
  let adjusted := subtract.comp (numerator.fanout exponent)
  let half := divTwo.comp adjusted
  exact subtract.comp (vertex.fanout half)

@[simp] theorem diagonalColourExponentProgram_run
    (m V R h exponent : ℕ) :
    diagonalColourExponentProgram.run
      (((m, h), (R, exponent)), V) =
        diagonalColourExponent m V R h exponent := by
  simp [diagonalColourExponentProgram, diagonalColourExponent]

/-- The negative sign is determined by parity of the original
selected edge-set size `m-h`. -/
noncomputable def diagonalColourSignProgram :
    Program (ℕ × ℕ) ℤ NN I :=
  (ofFiniteDomain boolBitEncoding I
    (fun odd => if odd then (-1 : ℤ) else 1)).comp
      (parity.comp subtract)

@[simp] theorem diagonalColourSignProgram_run
    (m h : ℕ) :
    diagonalColourSignProgram.run (m, h) =
      (-1 : ℤ) ^ (m - h) := by
  change (if decide ((m - h) % 2 = 1) then (-1 : ℤ) else 1) = _
  rw [neg_one_pow_eq_pow_mod_two]
  have hmod : (m - h) % 2 = 0 ∨ (m - h) % 2 = 1 := by omega
  rcases hmod with hzero | hone
  · simp [hzero]
  · simp [hone]

/-- The power exponent is at most the supplied vertex count, even on
arbitrary malformed indices. This is the bound needed to use source
dart markers as the physical budget for `3^e`. -/
theorem diagonalColourExponent_le_vertexCount
    (m V R h exponent : ℕ) :
    diagonalColourExponent m V R h exponent ≤ V := by
  simp [diagonalColourExponent]

end Undec.Core.Holant.Problem
