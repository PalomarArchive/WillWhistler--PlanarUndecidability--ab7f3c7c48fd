module

public import Undec.Medial.LoopChains
public import Undec.Medial.WireStackAlgebra

/-! Actual four-port chains for a nonsingular symmetric wire. -/

@[expose] public section

namespace Undec.Medial

open Core.Holant.TwoUnitPlane
open scoped BigOperators Matrix

private def stackSumIndices (q : ℕ) :
    (Fin q × Fin q) × (Fin q × Fin q) ≃ (Fin 2 → Fin q) × (Fin 2 → Fin q) where
  toFun p := (![p.2.2, p.1.2], ![p.2.1, p.1.1])
  invFun p := ((p.2 1,p.1 1),(p.2 0,p.1 0))
  left_inv _ := rfl
  right_inv p := by
    apply Prod.ext <;> funext i <;> fin_cases i <;> rfl

/-- Two planar gadgets can be joined across their consecutive pairs of
ports, with two copies of the listed wire. -/
theorem stackWire {K : Type} [CommSemiring K] {q : ℕ} {p : Palette K q} {c d : Code}
    {F G : (Fin 4 → Fin q) → K} (hc : c.Realizes p F) (hd : d.Realizes p G)
    (B : Matrix (Fin q) (Fin q) K) (symmetric : B.transpose = B)
    (j : Fin p.right.length) (hj : p.right.get j = matrixWire B) :
    (stackCode 1 c d j.val).Realizes p (wiredComposite B F G) := by
  let W : (Fin 2 → Fin q) → K := (matrixWire B).table
  have h₀ := (hc.product hd).rotate 5
  have h₁ := (h₀.close (n := 6) j W hj).rotate 1
  have h₂ := (h₁.close (n := 4) j W hj).rotate 2
  refine h₂.congr (fun a => ?_)
  let state (s t : Fin 2 → Fin q) : Fin 8 → Fin q :=
    (Fin.append (m := 6) (n := 2)
      ((Fin.append (m := 4) (n := 2) (a ∘ (Code.boundaryShift 4 2).symm) s) ∘
        (Code.boundaryShift 6 1).symm) t) ∘ (Code.boundaryShift 8 5).symm
  let f (s t : Fin 2 → Fin q) :=
    F (state s t ∘ Fin.castAdd 4) * G (state s t ∘ Fin.natAdd 4) * B (t 1) (t 0) * B (s 1) (s 0)
  change (∑ s : Fin 2 → Fin q, (∑ t : Fin 2 → Fin q,
    F (state s t ∘ Fin.castAdd 4) * G (state s t ∘ Fin.natAdd 4) * B (t 1) (t 0)) * B (s 1) (s 0)) = _
  rw [wiredComposite_sum]
  calc
    _ = ∑ st : (Fin 2 → Fin q) × (Fin 2 → Fin q), f st.1 st.2 := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun s _ => Finset.sum_mul _ _ _
    _ = ∑ uv : (Fin q × Fin q) × (Fin q × Fin q),
        f (stackSumIndices q uv).1 (stackSumIndices q uv).2 :=
      (Equiv.sum_comp (stackSumIndices q) (fun st => f st.1 st.2)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      have left : state ![v.2, u.2] ![v.1, u.1] ∘ Fin.castAdd 4 = ![a 0,a 1,v.2,v.1] := by
        funext i
        fin_cases i <;> rfl
      have right : state ![v.2, u.2] ![v.1, u.1] ∘ Fin.natAdd 4 = ![u.1,u.2,a 2,a 3] := by
        funext i
        fin_cases i <;> rfl
      have sym (x y : Fin q) : B x y = B y x := congrFun (congrFun symmetric y) x
      change F (state ![v.2,u.2] ![v.1,u.1] ∘ Fin.castAdd 4) *
        G (state ![v.2,u.2] ![v.1,u.1] ∘ Fin.natAdd 4) * B u.1 v.1 * B u.2 v.2 = _
      rw [left, right, sym u.1 v.1, sym u.2 v.2]
      ac_rfl

private theorem not_finiteType_of_normalizedPowers {q : ℕ} (domain : 2 ≤ q) (p : Palette Qbar q)
    (B : Matrix (Fin q) (Fin q) Qbar)
    (family : ∀ k : ℕ, ∃ (c : Code) (V : (Fin 4 → Fin q) → Qbar) (s : Qbar),
      s ≠ 0 ∧ c.Realizes p V ∧ normalizeBoundary B V = s • (matrixValue (X := Fin q) (1,1)) ^ (k + 1)) :
    ¬p.FiniteType := by
  classical
  intro finite
  obtain ⟨choices, hfinite, cover⟩ := finite 4 (by decide)
  choose c tensor scalar hscalar realizes powers using family
  have existsRep (k : ℕ) : ∃ r ∈ choices, ∃ g : Qbar, ∀ a, tensor k a = g * r a := by
    let h := realizes k
    obtain ⟨r, hr, g, hg⟩ := cover (c k) h.width h.wellFormed h.plane
    refine ⟨r, hr, g, fun a => ?_⟩
    have read : (fun i => a (i.cast h.width)) ∘ (finCongr h.width).symm = a :=
      funext fun i => congrArg a ((finCongr h.width).apply_symm_apply i)
    exact (congrArg (tensor k) read).symm.trans ((h.value _).symm.trans (hg a))
  choose rep hrep γ entries using existsRep
  let : Finite choices := hfinite
  let pick (k : ℕ) : choices := ⟨rep k, hrep k⟩
  let M : Matrix (Fin q × Fin q) (Fin q × Fin q) Qbar := matrixValue (1,1)
  have compare (k : ℕ) : scalar k • M ^ (k + 1) = γ k • normalizeBoundary B (rep k) :=
    (powers k).symm.trans ((congrArg (normalizeBoundary B) (funext (entries k))).trans
      (normalizeBoundary_scale B (γ k) (rep k)))
  have nzγ (k : ℕ) : γ k ≠ 0 := by
    intro zero
    have value := compare k
    rw [zero, zero_smul] at value
    have zeroPower : M ^ (k + 1) = 0 := (smul_eq_zero.mp value).resolve_left (hscalar k)
    exact loopPower_nonproportional domain (m := k + 1) (n := k + 2) (by omega) (0 : Qbar)
      (zeroPower.trans (zero_smul _ _).symm)
  apply not_injective_infinite_finite pick
  intro m n equal
  by_contra diff
  have same : rep m = rep n := congrArg Subtype.val equal
  apply loopPower_nonproportional domain (m := m + 1) (n := n + 1) (by omega)
    ((γ m / γ n) * (scalar n / scalar m))
  ext u v
  have hm := congrArg (fun A : Matrix _ _ Qbar => A u v) (compare m)
  have hn := congrArg (fun A : Matrix _ _ Qbar => A u v) (compare n)
  rw [same] at hm
  change (M ^ (m + 1)) u v = ((γ m / γ n) * (scalar n / scalar m)) * (M ^ (n + 1)) u v
  simp only [Matrix.smul_apply, smul_eq_mul] at hm hn
  field_simp [nzγ n, hscalar m]
  linear_combination γ n * hm - γ m * hn

/-- The chains of any nonzero inverse-loop cap are projectively distinct
at four ports. -/
theorem inverseWire_not_finiteType {q : ℕ} (domain : 2 ≤ q) {p : Palette Qbar q}
    (B : Matrix (Fin q) (Fin q) Qbar) (symmetric : B.transpose = B) (invertible : IsUnit B.det)
    (j : Fin p.right.length) (hj : p.right.get j = matrixWire B) {c : Code} {s : Qbar}
    (nonzero : s ≠ 0) (cap : c.Realizes p (fun a => s * (inverseLoopTensor B).table a)) : ¬p.FiniteType := by
  apply not_finiteType_of_normalizedPowers domain p B
  let M : Matrix (Fin q × Fin q) (Fin q × Fin q) Qbar := matrixValue (1,1)
  let H (a : Fin 4 → Fin q) := s * (inverseLoopTensor B).table a
  have hCap : c.Realizes p H := cap
  have one : normalizeBoundary B H = s • M :=
    (normalizeBoundary_scale B s (inverseLoopTensor B).table).trans
      (congrArg (s • ·) (normalizeBoundary_inverseLoop B symmetric invertible))
  intro k
  induction k with
  | zero =>
    refine ⟨c, H, s, nonzero, hCap, ?_⟩
    change normalizeBoundary B H = s • M ^ (0 + 1)
    rw [Nat.zero_add, pow_one]
    exact one
  | succ k ih =>
    obtain ⟨d, F, t, nz, hd, value⟩ := ih
    refine ⟨stackCode 1 d c j.val, _, t * s, mul_ne_zero nz nonzero, stackWire hd hCap B symmetric j hj, ?_⟩
    change normalizeBoundary B (wiredComposite B F H) = (t * s) • M ^ (k + 1 + 1)
    change normalizeBoundary B F = t • M ^ (k + 1) at value
    rw [normalizeBoundary_composite, value, one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_succ]

end Undec.Medial
