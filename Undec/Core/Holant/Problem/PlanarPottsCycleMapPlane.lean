module

public import Undec.Core.Holant.Problem.PlanarPottsCycleMapFaceOrbits
public import Undec.Core.Holant.Source.MapComponentReachability

/-!
# The direct cycle map is plane

When `next` has one orbit, its two-dart-per-edge map is connected:
face steps traverse all zero-side darts, and pairing joins each
one-side dart to its zero-side mate. The proved vertex and face
orbit counts then give Euler characteristic two.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open Undec.Core.Holant.Source.Permutation
open Equiv.Perm

theorem cycleMapCode_connected {n : ℕ}
    (next : Equiv.Perm (Fin n)) (base : Fin n)
    (htrans : ∀ edge : Fin n, next.SameCycle base edge) :
    (cycleMapCode next).Connected := by
  let code := cycleMapCode next
  let face := code.facePermutation (cycleMapCode_wellFormed next)
  have hfaceStep (dart : Fin code.dartCount) :
      Relation.EqvGen code.ComponentStep dart (face dart) := by
    apply Relation.EqvGen.trans dart (code.pairing dart) (face dart)
    · exact Relation.EqvGen.rel _ _ (Or.inr rfl)
    · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
  have hfacePower (power : ℕ) (dart : Fin code.dartCount) :
      Relation.EqvGen code.ComponentStep
        dart ((face ^ power) dart) := by
    induction power with
    | zero => exact Relation.EqvGen.refl _
    | succ power ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact Relation.EqvGen.trans dart ((face ^ power) dart)
          (face ((face ^ power) dart)) ih
          (hfaceStep ((face ^ power) dart))
  have hfaceConnected {first second : Fin code.dartCount}
      (hsame : face.SameCycle first second) :
      Relation.EqvGen code.ComponentStep first second := by
    obtain ⟨power, hpower⟩ := hsame.exists_nat_pow_eq
    rw [← hpower]
    exact hfacePower power first
  have hroot (dart : Fin code.dartCount) :
      Relation.EqvGen code.ComponentStep
        (cycleMapDartEquiv n (base, 0)) dart := by
    obtain ⟨⟨edge, side⟩, rfl⟩ :=
      (cycleMapDartEquiv n).surjective dart
    have hzero : Relation.EqvGen code.ComponentStep
        (cycleMapDartEquiv n (base, 0))
        (cycleMapDartEquiv n (edge, 0)) := by
      apply hfaceConnected
      exact cycleMapFace_sameCycle_zero next base edge (htrans edge)
    fin_cases side
    · exact hzero
    · apply Relation.EqvGen.trans
        (cycleMapDartEquiv n (base, 0))
        (cycleMapDartEquiv n (edge, 0))
        (cycleMapDartEquiv n (edge, 1)) hzero
      apply Relation.EqvGen.rel
      exact Or.inr (cycleMapCode_pairing_encode next edge 0)
  intro first second
  apply (code.mem_reachableFrom_iff_eqvGen
    (cycleMapCode_wellFormed next) first second).2
  exact Relation.EqvGen.trans first
    (cycleMapDartEquiv n (base, 0)) second
    (hroot first).symm (hroot second)

/-- A transitive successor gives a connected genus-zero code. -/
theorem cycleMapCode_isPlane {n : ℕ}
    (next : Equiv.Perm (Fin n)) (base : Fin n)
    (htrans : ∀ edge : Fin n, next.SameCycle base edge) :
    (cycleMapCode next).IsPlane := by
  refine ⟨cycleMapCode_wellFormed next, ?_,
    cycleMapCode_connected next base htrans, ?_⟩
  · have := base.isLt
    change 0 < n * 2
    omega
  · have hv := cycleMapCode_vertexCount next
    have hf := cycleMapCode_faceCount_two next base htrans
    have he : (cycleMapCode next).edgeCount = n := by
      simp [MapCode.edgeCount, cycleMapCode]
    change ((cycleMapCode next).vertexCount : ℤ) +
      (cycleMapCode next).faceCount -
      (cycleMapCode next).edgeCount = 2
    rw [hv, hf, he]
    omega

end Undec.Core.Holant.Problem
