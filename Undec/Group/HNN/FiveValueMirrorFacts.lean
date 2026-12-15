module

public import Undec.Group.HNN.FiveValueReflection

/-! Exact generator orders and reflection on the degree groups. -/

@[expose] public section

namespace Undec.FiveValues.Reflection

open SmallPresentationStatements (FP)

noncomputable section

variable {n m : ℕ} (P : FP n m)
  (hn : ∀ i, TwoLetters.displayed P i ≠ 1) (hi : Function.Injective (TwoLetters.displayed P))

local notation "d" => ThreeInvolutions.PresentationData P hn hi
local notation "t₀" => ThreeInvolutions.letters d
local notation "D" => DegreeGroup P hn hi
local notation "H" => degreeSubgroup P hn hi
local notation "t" => DihedralCoordinate.letters t₀
local notation "turn" => (SemidirectProduct.inr ReflectionTriples.reflection : AmbientGroup P hn hi)

/-- The three generators of the inner dihedral lift are involutions. -/
theorem inner_letters_orderOf (i : Fin 3) : orderOf (t i) = 2 := by
  apply DihedralCoordinate.letters_orderOf t₀ (ThreeInvolutions.letters_square d) _ i
  intro he
  have projected := congrArg (fun g : ThreeInvolutions.Ambient d => g.right) he
  exact Stems.marker_ne_one projected

theorem innerWindow_eq_one [Group.IsPerfect P.Group] : innerWindow P hn hi (1 : P.Group) = 1 := by
  rw [innerWindow, map_one, CoordinateLift.windowWord_one]

/-- The two distinguished generators have exact orders two and three. -/
theorem degreeAlphabet_orderOf : orderOf (degreeAlphabet P hn hi 0) = 2 ∧
    orderOf (degreeAlphabet P hn hi 1) = 3 := by
  constructor
  · let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    apply orderOf_eq_prime (degreeAlphabet_zero_square P hn hi)
    intro eq
    have first := congrArg (fun g : D => g.val.left (1 : ReflectionTriples.D)) eq
    change t 0 = 1 at first
    have second := congrArg (fun g : DihedralCoordinate.Carrier t₀ => g.val.right) first
    exact (by decide : (DihedralGroup.sr 3 : DihedralCoordinate.D) ≠ 1) second
  · let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    apply orderOf_eq_prime (degreeAlphabet_one_cube P hn hi)
    intro eq
    have first := congrArg (fun g : D => g.val.right 0) eq
    exact (by decide : ReflectionTriples.rotation 0 ≠ 0) first

private theorem turn_mul_self : turn * turn = 1 := by
  have square : ReflectionTriples.reflection * ReflectionTriples.reflection = 1 := by
    ext i
    fin_cases i <;> decide
  rw [← map_mul, square, map_one]

/-- Conjugation by the outer reflection preserves the degree group. -/
def degreeMirror : MulAut D := by
  let normal : (D).Normal := by unfold DegreeGroup; infer_instance
  let act (g : D) : D := ⟨turn * g.val * turn⁻¹, Subgroup.Normal.conj_mem normal _ g.property turn⟩
  have twice (g : D) : act (act g) = g := by
    apply Subtype.ext
    change turn * (turn * g.val * turn⁻¹) * turn⁻¹ = g.val
    calc
      _ = (turn * turn) * g.val * (turn * turn)⁻¹ := by simp only [mul_inv_rev, mul_assoc]
      _ = _ := by rw [turn_mul_self, one_mul, inv_one, mul_one]
  refine ⟨⟨act, act, twice, twice⟩, fun x y => ?_⟩
  exact Subtype.ext ((ReflectionTriples.mirror (DihedralCoordinate.Carrier t₀)).map_mul x.val y.val)

theorem degreeMirror_val (g : D) : (degreeMirror P hn hi g).val =
    ReflectionTriples.mirror (DihedralCoordinate.Carrier t₀) g.val := rfl

theorem degreeMirror_involutive : Function.Involutive (degreeMirror P hn hi) :=
  (degreeMirror P hn hi).left_inv

theorem degreeMirror_zero : degreeMirror P hn hi (degreeAlphabet P hn hi 0) = degreeAlphabet P hn hi 0 :=
  Subtype.ext (ReflectionTriples.mirror_zero t)

theorem degreeMirror_one : degreeMirror P hn hi (degreeAlphabet P hn hi 1) = (degreeAlphabet P hn hi 1)⁻¹ :=
  Subtype.ext (ReflectionTriples.mirror_one t)

theorem degreeMirror_mem {g : D} (mem : g ∈ H) : degreeMirror P hn hi g ∈ H := by
  change turn * g.val * turn⁻¹ ∈ ambientSubgroup P hn hi
  exact Subgroup.Normal.conj_mem (inferInstance : (ambientSubgroup P hn hi).Normal) _ mem turn

/-- The mirror restricts to the normal finite-index subgroup carrying the counts. -/
def subgroupMirror : MulAut H := by
  let act (x : H) : H := ⟨degreeMirror P hn hi x.val, degreeMirror_mem P hn hi x.property⟩
  have twice (x : H) : act (act x) = x := Subtype.ext (degreeMirror_involutive P hn hi x.val)
  exact ⟨⟨act, act, twice, twice⟩, fun x y => Subtype.ext ((degreeMirror P hn hi).map_mul x.val y.val)⟩

theorem degreeToAmbient_subgroupMirror (x : H) :
    degreeToAmbient P hn hi (subgroupMirror P hn hi x) =
      RegularCoordinate.conjugate (innerSubgroup P hn hi) turn (degreeToAmbient P hn hi x) :=
  Subtype.ext rfl

theorem degreeQuasimorphism_mirror (x : H) : degreeQuasimorphism P hn hi (subgroupMirror P hn hi x) =
    -degreeQuasimorphism P hn hi x := by
  rw [degreeQuasimorphism, Quasimorphism.pullback_apply, degreeToAmbient_subgroupMirror]
  exact ambientCount_mirror P hn hi (degreeToAmbient P hn hi x)

/-- Reversal on any literal word reading in the subgroup preserves its signed count. -/
theorem read_reverse_count (word : List (Fin 3)) (mem : read P hn hi word ∈ H) :
    ∃ reversed : read P hn hi word.reverse ∈ H,
      degreeQuasimorphism P hn hi ⟨read P hn hi word.reverse, reversed⟩ =
        degreeQuasimorphism P hn hi ⟨read P hn hi word, mem⟩ := by
  have eq : read P hn hi word.reverse = (degreeMirror P hn hi (read P hn hi word))⁻¹ :=
    Subtype.ext (read_reverse P hn hi word)
  have reversed : read P hn hi word.reverse ∈ H := eq ▸ (H).inv_mem (degreeMirror_mem P hn hi mem)
  let x : H := ⟨read P hn hi word, mem⟩
  have inside : (⟨read P hn hi word.reverse, reversed⟩ : H) = (subgroupMirror P hn hi x)⁻¹ := Subtype.ext eq
  refine ⟨reversed, ?_⟩
  rw [inside, (degreeQuasimorphism_homogeneous P hn hi).antisymmetric, degreeQuasimorphism_mirror, neg_neg]

end

end Undec.FiveValues.Reflection
