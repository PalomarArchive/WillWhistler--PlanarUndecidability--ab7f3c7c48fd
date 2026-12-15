module

public import Undec.Network.Reflection.WorkingField
public import Undec.Recognition.Counterexamples

/-! Exact counterexample tests for reflected planar Holant on three values. -/

@[expose] public section

namespace Undec.Recognition

/-- The integer pairs representing `a + bi` with `i² = -1`. -/
abbrev Gaussian := QuadraticAlgebra ℤ (-1) 0

namespace Gaussian

noncomputable def embed (i : Qbar) (hi : IsPrimitiveRoot i 4) : Gaussian →+* Qbar :=
  (QuadraticAlgebra.lift (R := ℤ) (a := -1) (b := 0)
    ⟨i, by simpa [pow_two] using fourthRoot_sq i hi⟩).toRingHom

theorem embed_apply (i : Qbar) (hi : IsPrimitiveRoot i 4) (z : Gaussian) :
    embed i hi z = (z.re : Qbar) + (z.im : Qbar) * i := by
  change z.re • (1 : Qbar) + z.im • i = _
  simp [zsmul_eq_mul]

theorem embed_injective (i : Qbar) (hi : IsPrimitiveRoot i 4) : Function.Injective (embed i hi) :=
  quadraticEval_injective i (by simp [minpoly_fourthRoot_natDegree i hi]) (embed i hi) (embed_apply i hi)

def entries : List Gaussian := [0, 1, -1, ⟨0, 1⟩, ⟨0, -1⟩]

theorem map_entries (i : Qbar) (hi : IsPrimitiveRoot i 4) :
    entries.map (embed i hi) = (reflectionHolantSetting i).entries := by
  simp [entries, reflectionHolantSetting, embed_apply, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

end Gaussian

theorem reflectionHolant_counterexampleTests (i : Qbar) (hi : IsPrimitiveRoot i 4) :
    CounterexampleTests (reflectionHolantSetting i) :=
  counterexampleTests (reflectionHolantSetting i) Gaussian.entries (Gaussian.embed i hi)
    (Gaussian.embed_injective i hi) (Gaussian.map_entries i hi)
    (quadraticAdd_primrec (-1) 0) (quadraticMul_primrec (-1) 0)

end Undec.Recognition
