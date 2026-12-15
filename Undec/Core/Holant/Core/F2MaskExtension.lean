module

public import Mathlib

/-!
# Extending a binary phase to edge masks

An additive parity phase on any binary linear subspace of edge
assignments is represented by one coefficient on each edge. This is the
linear-algebra step needed after proving that a planar Koszul phase is
additive on the allowed even-flow subspace. No planarity or complexity
claim is built into this statement.
-/

@[expose] public section

namespace Undec.Core.Holant.Core

variable {n : ℕ}

/-- Every additive function on a binary vector subspace is linear,
because the coefficient field has only zero and one. -/
def binaryAdditivePhaseLinear
    (S : Submodule (ZMod 2) (Fin n → ZMod 2))
    (phase : S → ZMod 2)
    (hadd : ∀ x y, phase (x + y) = phase x + phase y) :
    S →ₗ[ZMod 2] ZMod 2 where
  toFun := phase
  map_add' := hadd
  map_smul' := by
    intro scalar x
    fin_cases scalar
    · have hzero : phase 0 = 0 := by
        have h := hadd 0 0
        simpa using h
      change phase (0 • x) = (0 : ZMod 2) * phase x
      simpa only [zero_smul, zero_mul] using hzero
    · change phase (1 • x) = (1 : ZMod 2) * phase x
      simp only [one_smul, one_mul]

/-- A binary additive phase on a subspace can be represented by an
edge mask after extending its associated linear functional to the full
coordinate space. -/
theorem exists_binary_edgeMask
    (S : Submodule (ZMod 2) (Fin n → ZMod 2))
    (phase : S → ZMod 2)
    (hadd : ∀ x y, phase (x + y) = phase x + phase y) :
    ∃ mask : Fin n → ZMod 2,
      ∀ x : S, phase x =
        ∑ i : Fin n, mask i * x.val i := by
  let f := binaryAdditivePhaseLinear S phase hadd
  letI : DivisionRing (ZMod 2) := (ZMod.instField 2).toDivisionRing
  letI : AddCommGroup (ZMod 2) := (ZMod.instField 2).toDivisionRing.toAddCommGroup
  letI : Module (ZMod 2) (ZMod 2) :=
    @Semiring.toModule (ZMod 2) (ZMod.instField 2).toDivisionRing.toSemiring
  letI : Module (ZMod 2) (Fin n → ZMod 2) := inferInstance
  obtain ⟨g, hg⟩ := LinearMap.exists_extend f
  let b := Pi.basisFun (ZMod 2) (Fin n)
  refine ⟨fun i => g (b i), ?_⟩
  intro x
  have hx : g x.val = phase x := by
    have h := congrArg (fun h : S →ₗ[ZMod 2] ZMod 2 => h x) hg
    simpa [f, binaryAdditivePhaseLinear] using h
  calc
    phase x = g x.val := hx.symm
    _ = g (∑ i : Fin n, b.repr x.val i • b i) := by
      rw [b.sum_repr]
    _ = ∑ i : Fin n, g (b i) * x.val i := by
      simp only [map_sum, map_smul, b, Pi.basisFun_repr,
        smul_eq_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring

end Undec.Core.Holant.Core
