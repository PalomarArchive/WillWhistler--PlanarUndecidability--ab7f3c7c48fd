module

public import Undec.Core.Holant.Source.BipartiteDegreeTwoCompression
public import Undec.Core.Holant.Source.PermutationOrbitSum

/-!
# Trivalent expansion of a finite rotation system

Replace each source dart by a three-port vertex. The tail and head
ports form rotation-step edges, while the interaction ports retain
the source's paired edges. This neutral permutation model computes
the expanded face count before a numeric RawCode is attached.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.DartExpansion

open Undec.Core.Holant.Source
open Undec.Core.Holant.Source.Permutation

/-- Tail, interaction, and head flags of every source dart. -/
abbrev Flag (n : ℕ) := Fin n ⊕ (Fin n ⊕ Fin n)

def tail {n : ℕ} (dart : Fin n) : Flag n := .inl dart
def interaction {n : ℕ} (dart : Fin n) : Flag n := .inr (.inl dart)
def head {n : ℕ} (dart : Fin n) : Flag n := .inr (.inr dart)

/-- Three successive flags around each expanded source dart vertex. -/
def vertexRotation {n : ℕ} (rotation : Equiv.Perm (Fin n)) :
    Equiv.Perm (Flag n) where
  toFun
    | .inl dart => interaction dart
    | .inr (.inl dart) => head (rotation.symm dart)
    | .inr (.inr dart) => tail (rotation dart)
  invFun
    | .inl dart => head (rotation.symm dart)
    | .inr (.inl dart) => tail dart
    | .inr (.inr dart) => interaction (rotation dart)
  left_inv := by
    intro flag
    rcases flag with dart | dart | dart <;>
      simp [tail, interaction, head]
  right_inv := by
    intro flag
    rcases flag with dart | dart | dart <;>
      simp [tail, interaction, head]

/-- The rotation-step strands and retained paired edges. -/
def edgePairing {n : ℕ} (pairing : Equiv.Perm (Fin n))
    (hinvolutive : Function.Involutive pairing) :
    Equiv.Perm (Flag n) where
  toFun
    | .inl dart => head dart
    | .inr (.inl dart) => interaction (pairing dart)
    | .inr (.inr dart) => tail dart
  invFun
    | .inl dart => head dart
    | .inr (.inl dart) => interaction (pairing dart)
    | .inr (.inr dart) => tail dart
  left_inv := by
    intro flag
    rcases flag with dart | dart | dart
    · rfl
    · exact congrArg interaction (hinvolutive dart)
    · rfl
  right_inv := by
    intro flag
    rcases flag with dart | dart | dart
    · rfl
    · exact congrArg interaction (hinvolutive dart)
    · rfl

/-- The source rotation and pairing after trivalent dart expansion. -/
def system {n : ℕ} (rotation pairing : Equiv.Perm (Fin n))
    (hinvolutive : Function.Involutive pairing) :
    PermutationSystem (Flag n) where
  left := vertexRotation rotation
  right := edgePairing pairing hinvolutive

/-- The alternating face permutation on interaction and head flags. -/
def alternateFace {n : ℕ}
    (rotation pairing : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin n ⊕ Fin n) :=
  let bipartite := BipartiteDegreeTwo.system
    (Equiv.refl (Fin n)) 1 (rotation.symm * pairing)
  bipartite.left * bipartite.right

theorem alternateFace_interaction {n : ℕ}
    (rotation pairing : Equiv.Perm (Fin n)) (dart : Fin n) :
    alternateFace rotation pairing (.inl dart) =
      .inr (rotation.symm (pairing dart)) := by
  simpa only [alternateFace, Equiv.refl_apply,
    Equiv.Perm.mul_apply] using
    (BipartiteDegreeTwo.faceStep_inl
      (Equiv.refl (Fin n)) (1 : Equiv.Perm (Fin n))
      (rotation.symm * pairing) dart)

theorem alternateFace_head {n : ℕ}
    (rotation pairing : Equiv.Perm (Fin n)) (dart : Fin n) :
    alternateFace rotation pairing (.inr dart) = .inl dart := by
  simpa [alternateFace, Equiv.Perm.mul_apply] using
    (BipartiteDegreeTwo.faceStep_inr
      (Equiv.refl (Fin n)) (1 : Equiv.Perm (Fin n))
      (rotation.symm * pairing) dart)

/-- The expanded faces split into an internal cycle for each original
vertex and an alternating cycle for each original face. -/
theorem face_eq_sumCongr {n : ℕ}
    (rotation pairing : Equiv.Perm (Fin n))
    (hinvolutive : Function.Involutive pairing) :
    (system rotation pairing hinvolutive).left *
      (system rotation pairing hinvolutive).right =
      Equiv.Perm.sumCongr rotation
        (alternateFace rotation pairing) := by
  ext flag
  rcases flag with dart | dart | dart <;>
    simp [system, vertexRotation, edgePairing,
      alternateFace_interaction, alternateFace_head,
      Equiv.Perm.mul_apply, tail, head, interaction]

theorem alternateFace_orbitCount {n : ℕ}
    (rotation pairing : Equiv.Perm (Fin n)) :
    orbitCount (alternateFace rotation pairing) =
      orbitCount (rotation.symm * pairing) := by
  simpa [alternateFace, BipartiteDegreeTwo.compressedSystem,
    BipartiteDegreeTwo.compressedPairing] using
    (BipartiteDegreeTwo.faceOrbitCount_eq
      (Equiv.refl (Fin n)) (1 : Equiv.Perm (Fin n))
      (rotation.symm * pairing))

theorem reverseFace_orbitCount {n : ℕ}
    (rotation pairing : Equiv.Perm (Fin n))
    (hinvolutive : Function.Involutive pairing) :
    orbitCount (rotation.symm * pairing) =
      orbitCount (rotation * pairing) := by
  have hpairSquare : pairing * pairing = 1 := by
    ext dart
    simpa [Equiv.Perm.mul_apply] using
      congrArg Fin.val (hinvolutive dart)
  have hpairInv : pairing⁻¹ = pairing := by
    calc
      pairing⁻¹ = pairing⁻¹ * (pairing * pairing) := by
        rw [hpairSquare, mul_one]
      _ = pairing := by group
  have hconj :
      pairing * (rotation * pairing)⁻¹ * pairing⁻¹ =
        rotation.symm * pairing := by
    calc
      _ = pairing * (pairing⁻¹ * rotation⁻¹) * pairing⁻¹ := by
        rw [mul_inv_rev]
      _ = rotation⁻¹ * pairing⁻¹ := by group
      _ = rotation.symm * pairing := by rw [hpairInv]; rfl
  calc
    orbitCount (rotation.symm * pairing) =
        orbitCount
          (pairing * (rotation * pairing)⁻¹ * pairing⁻¹) := by
      rw [hconj]
    _ = orbitCount (rotation * pairing)⁻¹ :=
      orbitCount_conj _ _
    _ = orbitCount (rotation * pairing) := orbitCount_inv _

/-- A trivalent dart expansion adds precisely one face per source
vertex orbit and preserves every source face orbit. -/
theorem face_orbitCount {n : ℕ}
    (rotation pairing : Equiv.Perm (Fin n))
    (hinvolutive : Function.Involutive pairing) :
    orbitCount
        ((system rotation pairing hinvolutive).left *
          (system rotation pairing hinvolutive).right) =
      orbitCount rotation + orbitCount (rotation * pairing) := by
  rw [face_eq_sumCongr,
    orbitCount_sumCongr,
    alternateFace_orbitCount,
    reverseFace_orbitCount rotation pairing hinvolutive]

end Undec.Core.Holant.Source.DartExpansion
