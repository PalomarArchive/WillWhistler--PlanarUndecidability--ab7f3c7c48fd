module

public import Undec.Core.Holant.Bridge.ChallengePlanarity
public import Undec.Core.Holant.Source.OrbitCountBridge
/-!
# Exact orbit count comparison for challenge and integrated map codes

The challenge counts a permutation orbit by its least `2 * edge + side`
rank. The integrated map counts the same least dart by bounded iteration.
These proofs identify the two counts, including the empty dart set.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge
open Undec.Core.Holant.Statement
open Undec.Core.Holant.Source

private theorem sameOrbit_iff_sameCycle {α : Type} [Finite α]
    (perm : Equiv.Perm α) (x y : α) :
    SameOrbit perm x y ↔ perm.SameCycle x y := by
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨(n : ℤ), by simpa [zpow_natCast, Equiv.Perm.coe_pow] using hn⟩
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    exact ⟨n, by simpa [Equiv.Perm.coe_pow] using hn⟩

private theorem iterate_transport {α β : Type} (e : α ≃ β)
    (p : Equiv.Perm α) (x : α) (n : ℕ) :
    ((fun z => transportPerm e p z)^[n]) (e x) =
      e (((fun z => p z)^[n]) x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    simp [transportPerm]

private theorem sameOrbit_transport {α β : Type} (e : α ≃ β)
    (p : Equiv.Perm α) (x y : α) :
    SameOrbit (transportPerm e p) (e x) (e y) ↔
      SameOrbit p x y := by
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    apply e.injective
    simpa only [iterate_transport] using hn
  · rintro ⟨n, hn⟩
    exact ⟨n, by rw [iterate_transport, hn]⟩

private theorem sameCycle_transport {α β : Type} [Finite α] [Finite β]
    (e : α ≃ β) (p : Equiv.Perm α) (x y : α) :
    (transportPerm e p).SameCycle (e x) (e y) ↔
      p.SameCycle x y := by
  rw [← sameOrbit_iff_sameCycle, ← sameOrbit_iff_sameCycle]
  exact sameOrbit_transport e p x y

private theorem isOrbitMin_dartEquiv (code : RawCode)
    (perm : Equiv.Perm (Dart code)) (dart : Dart code) :
    MapCode.isOrbitMin (transportPerm (dartEquiv code) perm)
      (dartEquiv code dart) = true ↔
      ∀ target : Dart code,
        SameOrbit perm dart target → dartRank dart ≤ dartRank target := by
  rw [Permutation.isOrbitMin_iff_sameCycle_min
    (transportPerm (dartEquiv code) perm)
    (transportPerm (dartEquiv code) perm) (by intro x; rfl)]
  constructor
  · intro h target horbit
    have hcycle : (transportPerm (dartEquiv code) perm).SameCycle
        (dartEquiv code dart) (dartEquiv code target) :=
      (sameCycle_transport (dartEquiv code) perm dart target).2
        ((sameOrbit_iff_sameCycle perm dart target).1 horbit)
    have hle := h (dartEquiv code target) hcycle
    exact (by simpa only [Fin.le_def, dartEquiv_rank] using hle)
  · intro h target hcycle
    obtain ⟨y, rfl⟩ := (dartEquiv code).surjective target
    apply Fin.le_def.mpr
    rw [dartEquiv_rank, dartEquiv_rank]
    apply h
    exact (sameOrbit_iff_sameCycle perm dart y).2
      ((sameCycle_transport (dartEquiv code) perm dart y).1 hcycle)

/-- The integrated bounded orbit counter matches the challenge's minimal
dart count under the rank-preserving equivalence. -/
theorem countOrbits_dartEquiv (code : RawCode)
    (perm : Equiv.Perm (Dart code)) :
    MapCode.countOrbits (transportPerm (dartEquiv code) perm) =
      orbitCount code perm := by
  classical
  unfold MapCode.countOrbits orbitCount
  symm
  apply Finset.card_bij (fun dart _ => dartEquiv code dart)
  · intro dart hdart
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hdart ⊢
    exact (isOrbitMin_dartEquiv code perm dart).2 hdart
  · intro a _ b _ heq
    exact (dartEquiv code).injective heq
  · intro target htarget
    refine ⟨(dartEquiv code).symm target, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at htarget ⊢
      exact (isOrbitMin_dartEquiv code perm _).1
        (by simpa using htarget)
    · simp

theorem toMapCode_faceRotation_eq_transport (code : RawCode)
    (rotation : Equiv.Perm (Dart code)) :
    (toMapCode code rotation).faceRotation =
      transportPerm (dartEquiv code) (facePerm code rotation) := by
  funext target
  obtain ⟨dart, rfl⟩ := (dartEquiv code).surjective target
  simpa [transportPerm] using toMapCode_faceRotation_dart code rotation dart

/-- Faces are counted identically by the two finite orbit models. -/
theorem toMapCode_faceCount (code : RawCode)
    (rotation : Equiv.Perm (Dart code)) :
    (toMapCode code rotation).faceCount =
      orbitCount code (facePerm code rotation) := by
  unfold MapCode.faceCount
  rw [toMapCode_faceRotation_eq_transport]
  exact countOrbits_dartEquiv code (facePerm code rotation)

end Undec.Core.Holant.Bridge
