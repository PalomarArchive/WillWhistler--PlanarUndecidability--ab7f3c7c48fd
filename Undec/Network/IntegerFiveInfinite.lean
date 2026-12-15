module

public import Undec.Network.IntegerFiveStar
public import Undec.Network.IntegerFiveStarPowers
public import Undec.Network.OpenProduct
public import Undec.Network.OpenRotation

/-! Planar chains of cubic stars give infinitely many projective values. -/

@[expose] public section

namespace Undec.IntegerFiveValues

open scoped BigOperators Matrix

private abbrev StarMatrix := Matrix (Fin 5 × Fin 5) (Fin 5 × Fin 5) Qbar

/-- Read the output pair against the reversed input pair on the cyclic boundary. -/
abbrev cubicStarRead (M : Matrix (Fin 5 × Fin 5) (Fin 5 × Fin 5) Qbar) (a : Fin 4 → Fin 5) : Qbar :=
  M (a 0, a 1) (a 3, a 2)

local notation "readStar" => cubicStarRead

private theorem readStar_mul (A B : StarMatrix) (a : Fin 4 → Fin 5) :
    (∑ x : Fin 5, ∑ y : Fin 5, readStar A ![a 0, a 1, x, y] * readStar B ![y, x, a 2, a 3]) =
      readStar (A * B) a := by
  rw [cubicStarRead, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

private theorem cubicStar_realizes_matrix {p : Palette Qbar 5} (mode : p.equalities = true)
    (right : p.right = []) (j : Fin p.left.length) (signature : p.left.get j = cubicTensor Qbar) :
    (cubicStarCode j.val).Realizes p (readStar cubicStarMatrix) := by
  apply (cubicStarCode_realizes mode right j signature).congr
  intro a
  rw [cubicStarRead, cubicStarMatrix_apply]
  apply Finset.sum_congr rfl
  intro u _
  rw [Fin.prod_univ_four]
  ring

private abbrev stackStars (c d : Code) (label : ℕ) : Code :=
  (((((c.product d).rotateBoundary 5).closeBoundaryTail 6 label).rotateBoundary 1).closeBoundaryTail
    4 label).rotateBoundary 2

private theorem stack_realizes {p : Palette Qbar 5} (mode : p.equalities = true) {c d : Code}
    {A B : StarMatrix} (first : c.Realizes p (readStar A)) (second : d.Realizes p (readStar B)) :
    (stackStars c d p.right.length).Realizes p (readStar (A * B)) := by
  have h₀ := (first.product second).rotate 5
  have h₁ := (h₀.closeImplicitEquality (n := 6) (m := 2) mode (by decide)).rotate 1
  have h₂ := (h₁.closeImplicitEquality (n := 4) (m := 2) mode (by decide)).rotate 2
  refine h₂.congr fun a => ?_
  rw [← readStar_mul]
  let state (x y : Fin 5) : Fin 8 → Fin 5 :=
    (Fin.append (m := 6) (n := 2)
      ((Fin.append (m := 4) (n := 2) (a ∘ (Code.boundaryShift 4 2).symm) (fun _ => x)) ∘
        (Code.boundaryShift 6 1).symm) (fun _ => y)) ∘ (Code.boundaryShift 8 5).symm
  change (∑ x : Fin 5, ∑ y : Fin 5, readStar A (state x y ∘ Fin.castAdd 4) *
    readStar B (state x y ∘ Fin.natAdd 4)) = _
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  have left : state x y ∘ Fin.castAdd 4 = ![a 0, a 1, x, y] := by funext i; fin_cases i <;> rfl
  have right : state x y ∘ Fin.natAdd 4 = ![y, x, a 2, a 3] := by funext i; fin_cases i <;> rfl
  rw [left, right]

/-- Every positive power of the star's transfer matrix is the table of
a four-leg planar gadget over the cubic constraint and equalities. -/
theorem exists_cubicStar_power {p : Palette Qbar 5} (mode : p.equalities = true) (right : p.right = [])
    (j : Fin p.left.length) (signature : p.left.get j = cubicTensor Qbar) (k : ℕ) :
    ∃ c : Code, c.Realizes p (readStar (cubicStarMatrix ^ (k + 1))) := by
  induction k with
  | zero => exact ⟨_, by simpa using cubicStar_realizes_matrix mode right j signature⟩
  | succ k ih =>
      obtain ⟨c, hc⟩ := ih
      exact ⟨_, by simpa only [pow_succ _ (k + 1)] using
        stack_realizes mode hc (cubicStar_realizes_matrix mode right j signature)⟩

/-- Any all-equality structural palette containing the signed cubic has
infinite type, irrespective of its other constraints. -/
theorem not_finiteType_of_cubic {p : Palette Qbar 5} (mode : p.equalities = true) (right : p.right = [])
    (j : Fin p.left.length) (signature : p.left.get j = cubicTensor Qbar) : ¬p.FiniteType := by
  classical
  intro finite
  obtain ⟨T, finiteT, cover⟩ := finite 4 (by decide)
  choose c realizes using exists_cubicStar_power mode right j signature
  have representatives (k : ℕ) : ∃ r ∈ T, ∃ γ : Qbar,
      ∀ a : Fin 4 → Fin 5, readStar (cubicStarMatrix ^ (k + 1)) a = γ * r a := by
    let h := realizes k
    obtain ⟨r, mem, γ, eq⟩ := cover (c k) h.width h.wellFormed h.plane
    refine ⟨r, mem, γ, fun a => ?_⟩
    have same : (fun i => a (i.cast h.width)) ∘ (finCongr h.width).symm = a :=
      funext fun i => congrArg a ((finCongr h.width).apply_symm_apply i)
    rw [← eq, h.value, same]
  choose r mem γ eq using representatives
  let _ : Finite T := finiteT
  let select (k : ℕ) : T := ⟨r k, mem k⟩
  apply not_injective_infinite_finite select
  intro m n collide
  by_contra different
  have same : r m = r n := congrArg Subtype.val collide
  have entry (k : ℕ) (row col : Fin 5 × Fin 5) :
      (cubicStarMatrix ^ (k + 1)) row col = γ k * r k ![row.1, row.2, col.2, col.1] :=
    eq k ![row.1, row.2, col.2, col.1]
  have gammaNe : γ n ≠ 0 := by
    intro zero
    apply cubicStarMatrix_pow_nonproportional (m := n + 1) (n := 0) (by omega) 0
    ext row col
    rw [Matrix.smul_apply, smul_eq_mul, zero_mul, entry, zero, zero_mul]
  apply cubicStarMatrix_pow_nonproportional (m := m + 1) (n := n + 1) (by omega) (γ m / γ n)
  ext row col
  rw [Matrix.smul_apply, smul_eq_mul, entry, entry, same]
  field_simp

end Undec.IntegerFiveValues
