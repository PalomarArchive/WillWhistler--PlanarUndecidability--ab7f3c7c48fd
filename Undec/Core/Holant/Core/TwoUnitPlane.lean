module

public import Mathlib

/-!
# The two-unit Temperley–Lieb plane

Coordinates `(a, b)` represent `a I + b e`, where `I` is the vertical
unit, `e` is the horizontal unit and `e * e = δ e`. The vertical and
horizontal products are distinct. Quarter-turn exchanges their two
coordinates, and the vertical product is diagonalized by the two
characters `a` and `a + δ b`.

This module proves the algebraic formulas used by the two-unit-plane
rigidity argument. Connecting these coordinates to the physical cup-cap
operator of a palette is a separate geometric step.
-/

@[expose] public section

namespace Undec.Core.Holant.TwoUnitPlane

variable {F : Type} [Field F]

/-- Vertical stacking in the basis `(I, e)`. -/
def vertical (δ : F) (x y : F × F) : F × F :=
  (x.1 * y.1, x.1 * y.2 + x.2 * y.1 + δ * x.2 * y.2)

/-- Quarter-turn restricted to the two-unit plane. It exchanges `I`
and `e`, so its square is the identity on this plane. -/
def quarterTurn (x : F × F) : F × F := (x.2, x.1)

/-- Horizontal stacking is vertical stacking conjugated by quarter-turn. -/
def horizontal (δ : F) (x y : F × F) : F × F :=
  quarterTurn (vertical δ (quarterTurn x) (quarterTurn y))

/-- The vertical unit `I`. -/
def identity : F × F := (1, 0)

/-- The horizontal unit and cup-cap `e`. -/
def cup : F × F := (0, 1)

omit [Field F] in
@[simp] theorem quarterTurn_quarterTurn (x : F × F) :
    quarterTurn (quarterTurn x) = x := by
  cases x
  rfl

omit [Field F] in
theorem quarterTurn_injective :
    Function.Injective (quarterTurn : F × F → F × F) := by
  intro x y h
  exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)

@[simp] theorem quarterTurn_identity :
    quarterTurn (identity : F × F) = cup := rfl

@[simp] theorem quarterTurn_cup :
    quarterTurn (cup : F × F) = identity := rfl

theorem vertical_formula (δ : F) (x y : F × F) :
    vertical δ x y =
      (x.1 * y.1, x.1 * y.2 + x.2 * y.1 + δ * x.2 * y.2) := rfl

theorem horizontal_formula (δ : F) (x y : F × F) :
    horizontal δ x y =
      (δ * x.1 * y.1 + x.1 * y.2 + x.2 * y.1,
        x.2 * y.2) := by
  ext
  · simp only [horizontal, vertical, quarterTurn]
    ring
  · rfl

theorem vertical_assoc (δ : F) (x y z : F × F) :
    vertical δ (vertical δ x y) z =
      vertical δ x (vertical δ y z) := by
  ext <;> simp [vertical] <;> ring

theorem vertical_comm (δ : F) (x y : F × F) :
    vertical δ x y = vertical δ y x := by
  ext <;> simp [vertical] <;> ring

@[simp] theorem vertical_identity_left (δ : F) (x : F × F) :
    vertical δ identity x = x := by
  ext <;> simp [vertical, identity]

@[simp] theorem vertical_identity_right (δ : F) (x : F × F) :
    vertical δ x identity = x := by
  rw [vertical_comm, vertical_identity_left]

theorem vertical_cup_cup (δ : F) :
    vertical δ (cup : F × F) cup = (0, δ) := by
  simp [vertical, cup]

@[simp] theorem quarterTurn_horizontal (δ : F) (x y : F × F) :
    quarterTurn (horizontal δ x y) =
      vertical δ (quarterTurn x) (quarterTurn y) := by
  simp [horizontal]

theorem horizontal_assoc (δ : F) (x y z : F × F) :
    horizontal δ (horizontal δ x y) z =
      horizontal δ x (horizontal δ y z) := by
  apply quarterTurn_injective
  simp only [quarterTurn_horizontal]
  exact vertical_assoc δ (quarterTurn x) (quarterTurn y) (quarterTurn z)

theorem horizontal_comm (δ : F) (x y : F × F) :
    horizontal δ x y = horizontal δ y x := by
  simp [horizontal, vertical_comm]

@[simp] theorem horizontal_cup_left (δ : F) (x : F × F) :
    horizontal δ cup x = x := by
  apply quarterTurn_injective
  simp [horizontal, vertical_identity_left]

@[simp] theorem horizontal_cup_right (δ : F) (x : F × F) :
    horizontal δ x cup = x := by
  rw [horizontal_comm, horizontal_cup_left]

/-- The eigenvalue on the complement of the cup-cap line. -/
def baseCharacter (x : F × F) : F := x.1

/-- The eigenvalue on the cup-cap line. -/
def cupCharacter (δ : F) (x : F × F) : F := x.1 + δ * x.2

@[simp] theorem baseCharacter_vertical (δ : F) (x y : F × F) :
    baseCharacter (vertical δ x y) =
      baseCharacter x * baseCharacter y := rfl

theorem cupCharacter_vertical (δ : F) (x y : F × F) :
    cupCharacter δ (vertical δ x y) =
      cupCharacter δ x * cupCharacter δ y := by
  simp [cupCharacter, vertical]
  ring

/-- The two vertical eigenvalue characters as a linear coordinate map. -/
def spectralLinear (δ : F) : (F × F) →ₗ[F] (Fin 2 → F) where
  toFun x i := if i = 0 then baseCharacter x else cupCharacter δ x
  map_add' := by
    intro x y
    funext i
    fin_cases i <;> simp [baseCharacter, cupCharacter] <;> ring
  map_smul' := by
    intro scalar x
    funext i
    fin_cases i <;> simp [baseCharacter, cupCharacter] <;> ring

@[simp] theorem spectralLinear_zero (δ : F) (x : F × F) :
    spectralLinear δ x 0 = baseCharacter x := by
  simp [spectralLinear]

@[simp] theorem spectralLinear_one (δ : F) (x : F × F) :
    spectralLinear δ x 1 = cupCharacter δ x := by
  simp [spectralLinear]

/-- Vertical stacking becomes pointwise multiplication of the two
eigenvalue coordinates. -/
theorem spectralLinear_vertical (δ : F) (x y : F × F) :
    spectralLinear δ (vertical δ x y) =
      spectralLinear δ x * spectralLinear δ y := by
  funext i
  fin_cases i
  · exact baseCharacter_vertical δ x y
  · exact cupCharacter_vertical δ x y

/-- A nonzero loop value makes the two eigenvalue coordinates faithful. -/
theorem spectralLinear_injective (δ : F) (hδ : δ ≠ 0) :
    Function.Injective (spectralLinear δ) := by
  intro x y h
  have hbase : x.1 = y.1 := by
    have h0 := congrFun h (0 : Fin 2)
    simpa only [spectralLinear_zero, baseCharacter] using h0
  have hcup : x.1 + δ * x.2 = y.1 + δ * y.2 := by
    have h1 := congrFun h (1 : Fin 2)
    simpa only [spectralLinear_one, cupCharacter] using h1
  apply Prod.ext hbase
  have hmul : δ * x.2 = δ * y.2 := by
    rw [hbase] at hcup
    exact add_left_cancel hcup
  exact mul_left_cancel₀ hδ hmul

theorem spectralLinear_surjective (δ : F) (hδ : δ ≠ 0) :
    Function.Surjective (spectralLinear δ) := by
  intro values
  refine ⟨(values 0, (values 1 - values 0) / δ), ?_⟩
  funext i
  fin_cases i
  · simp [spectralLinear, baseCharacter]
  · change values 0 + δ * ((values 1 - values 0) / δ) = values 1
    field_simp
    ring

/-- The two eigenvalues give a linear equivalence whenever the loop
value is nonzero. -/
noncomputable def spectralEquiv (δ : F) (hδ : δ ≠ 0) :
    (F × F) ≃ₗ[F] (Fin 2 → F) :=
  LinearEquiv.ofBijective (spectralLinear δ)
    ⟨spectralLinear_injective δ hδ,
      spectralLinear_surjective δ hδ⟩

/-- Ratio of the two vertical eigenvalues, on the chart `a ≠ 0`. -/
def spectralRatio (δ : F) (x : F × F) : F :=
  cupCharacter δ x / baseCharacter x

theorem spectralRatio_vertical (δ : F) (x y : F × F) :
    spectralRatio δ (vertical δ x y) =
      spectralRatio δ x * spectralRatio δ y := by
  rw [spectralRatio, spectralRatio, spectralRatio,
    baseCharacter_vertical, cupCharacter_vertical]
  field_simp

/-- Quarter-turn acts on the spectral chart by a Möbius involution. -/
def mobius (δ r : F) : F :=
  (r + δ ^ 2 - 1) / (r - 1)

theorem mobius_involutive_on_chart (δ r : F)
    (hδ : δ ≠ 0) (hr : r ≠ 1) :
    mobius δ (mobius δ r) = r := by
  have hden : r - 1 ≠ 0 := sub_ne_zero.mpr hr
  have hstep : mobius δ r - 1 = δ ^ 2 / (r - 1) := by
    unfold mobius
    field_simp
    ring
  have hstep_ne : mobius δ r - 1 ≠ 0 := by
    rw [hstep]
    exact div_ne_zero (pow_ne_zero 2 hδ) hden
  unfold mobius
  field_simp
  ring

theorem spectralRatio_sub_one (δ : F) (x : F × F)
    (ha : x.1 ≠ 0) :
    spectralRatio δ x - 1 = δ * x.2 / x.1 := by
  simp only [spectralRatio, cupCharacter, baseCharacter]
  field_simp
  ring

theorem spectralRatio_quarterTurn (δ : F) (x : F × F)
    (hδ : δ ≠ 0) (ha : x.1 ≠ 0) (hb : x.2 ≠ 0) :
    spectralRatio δ (quarterTurn x) =
      mobius δ (spectralRatio δ x) := by
  have hsub := spectralRatio_sub_one δ x ha
  have hsub_nonzero : spectralRatio δ x - 1 ≠ 0 := by
    rw [hsub]
    exact div_ne_zero (mul_ne_zero hδ hb) ha
  unfold mobius
  rw [hsub]
  simp only [spectralRatio, cupCharacter, baseCharacter, quarterTurn]
  field_simp
  ring

end Undec.Core.Holant.TwoUnitPlane
