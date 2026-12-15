module

public import Undec.Network.SettingPresentations

/-! Exact values in the coefficient rings used for recognition. -/

@[expose] public section

namespace Undec.Recognition

/-- Evaluation of integer pairs is injective at a root with non-linear minimal polynomial. -/
theorem quadraticEval_injective {a b : ℤ} (i : Qbar) (degree : (minpoly ℚ i).natDegree ≠ 1)
    (f : QuadraticAlgebra ℤ a b →+* Qbar)
    (eval : ∀ z, f z = (z.re : Qbar) + (z.im : Qbar) * i) : Function.Injective f := by
  have eqZero (z : QuadraticAlgebra ℤ a b) (hz : f z = 0) : z = 0 := by
    obtain ⟨r, s⟩ := z
    rw [eval] at hz
    change (r : Qbar) + (s : Qbar) * i = 0 at hz
    have hs : s = 0 := by
      by_contra hs
      have root : i = algebraMap ℚ Qbar (-(r : ℚ) / (s : ℚ)) := by
        rw [map_div₀, map_neg, map_intCast, map_intCast]
        apply (eq_div_iff (Int.cast_ne_zero.mpr hs)).mpr
        linear_combination hz
      exact degree (by rw [root, minpoly.eq_X_sub_C, Polynomial.natDegree_X_sub_C])
    subst s
    have hr : r = 0 := by simpa using hz
    subst r
    rfl
  intro z w same
  apply sub_eq_zero.mp
  exact eqZero (z - w) (by rw [map_sub, same, sub_self])

/-- The integer pairs representing `a + bω` with `ω² = -1 - ω`. -/
abbrev Eisenstein := QuadraticAlgebra ℤ (-1) (-1)

namespace Eisenstein

theorem mul_mk (a b c d : ℤ) :
    (⟨a, b⟩ : Eisenstein) * ⟨c, d⟩ = ⟨a * c - b * d, a * d + b * c - b * d⟩ := by
  ext <;> simp <;> ring

theorem cubeRoot_mul_self (ω : Qbar) (hω : IsPrimitiveRoot ω 3) :
    ω * ω = -1 - ω := by
  have hprod : (ω - 1) * (ω * ω + ω + 1) = 0 := by
    calc
      _ = ω ^ 3 - 1 := by ring
      _ = 0 := sub_eq_zero.mpr hω.pow_eq_one
  have hz := (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr (hω.ne_one (by decide)))
  linear_combination hz

/-- Interpret a pair in the algebraic numbers by evaluating at a primitive cube root. -/
noncomputable def embed (ω : Qbar) (hω : IsPrimitiveRoot ω 3) : Eisenstein →+* Qbar :=
  (QuadraticAlgebra.lift (R := ℤ) (a := -1) (b := -1)
    ⟨ω, by simpa [sub_eq_add_neg] using cubeRoot_mul_self ω hω⟩).toRingHom

theorem embed_apply (ω : Qbar) (hω : IsPrimitiveRoot ω 3) (z : Eisenstein) :
    embed ω hω z = (z.re : Qbar) + (z.im : Qbar) * ω := by
  change z.re • (1 : Qbar) + z.im • ω = _
  simp [zsmul_eq_mul]

theorem embed_injective (ω : Qbar) (hω : IsPrimitiveRoot ω 3) :
    Function.Injective (embed ω hω) := by
  apply quadraticEval_injective ω _ (embed ω hω) (embed_apply ω hω)
  have degree : (minpoly ℚ ω).natDegree = 2 := by
    rw [← hω.minpoly_eq_cyclotomic_of_irreducible
      (Polynomial.cyclotomic.irreducible_rat (by decide)), Polynomial.natDegree_cyclotomic]
    decide
  simp [degree]

theorem embed_eq_zero (ω : Qbar) (hω : IsPrimitiveRoot ω 3) (z : Eisenstein) :
    embed ω hω z = 0 ↔ z = 0 :=
  ⟨fun h => embed_injective ω hω (h.trans (map_zero _).symm), fun h => h.symm ▸ map_zero _⟩

/-- Entries of the five-value setting in the integer pair representation. -/
def entries : List Eisenstein :=
  [0, 1, -1, ⟨0, 1⟩, ⟨0, -1⟩, ⟨-1, -1⟩, ⟨1, 1⟩]

theorem map_entries (ω : Qbar) (hω : IsPrimitiveRoot ω 3) :
    entries.map (embed ω hω) = (cspSetting ω).entries := by
  have hroot : ω ^ 2 = -1 - ω := by simpa [pow_two] using cubeRoot_mul_self ω hω
  simp [entries, cspSetting, embed_apply, hroot, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
    sub_eq_add_neg, add_comm]

end Eisenstein

theorem bipartite_value_nat (c : SetCode) (net : Code) :
    holant (bipartiteSetting.palette c) net =
      ((holant (bipartiteSetting.paletteWithEntries [0, 1] c) net : ℕ) : Qbar) := by
  change _ = (Nat.castRingHom Qbar) _
  rw [← holant_map, bipartiteSetting.map_paletteWithEntries _ _ (by simp [bipartiteSetting])]

theorem holant_value_nat (c : SetCode) (net : Code) :
    holant (holantSetting.palette c) net =
      ((holant (holantSetting.paletteWithEntries [0, 1] c) net : ℕ) : Qbar) := by
  change _ = (Nat.castRingHom Qbar) _
  rw [← holant_map, holantSetting.map_paletteWithEntries _ _ (by simp [holantSetting])]

theorem csp_value_eisenstein (ω : Qbar) (hω : IsPrimitiveRoot ω 3) (c : SetCode) (net : Code) :
    holant ((cspSetting ω).palette c) net =
      Eisenstein.embed ω hω (holant ((cspSetting ω).paletteWithEntries Eisenstein.entries c) net) := by
  rw [← holant_map, (cspSetting ω).map_paletteWithEntries _ _ (Eisenstein.map_entries ω hω)]

end Undec.Recognition
