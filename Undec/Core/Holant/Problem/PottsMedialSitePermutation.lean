module

public import Undec.Core.Holant.Problem.PottsMedialStateFactorization
public import Undec.Core.Holant.Source.PermutationOrbitSum
public import Undec.Core.Holant.Source.MapPermutations
public import Mathlib.Tactic

/-!
# The medial site rotation on source-dart ports

Each source dart has two site ports: its own cable and the cable at its
vertex successor. The four ports around an edge site follow the cyclic
order `(r,own), (r,next), (αr,own), (αr,next)`. Pairing an own port to
the next port at its vertex predecessor creates the medial wires.

The resulting face permutation splits into source-face cycles and
source-vertex cycles. This finite rotation statement is independent of
any signature palette or numerical port encoding.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.PottsMedial

open Undec.Core.Holant.Source
open Undec.Core.Holant.Source.Permutation

variable {α : Type*}

/-- Rotate the four ports at each source edge site. `false` is the own
port and `true` is the successor port. -/
def siteRotation (pairing : Equiv.Perm α)
    (hinvolutive : Function.Involutive pairing) :
    Equiv.Perm (α × Bool) where
  toFun
    | (dart, false) => (dart, true)
    | (dart, true) => (pairing dart, false)
  invFun
    | (dart, false) => (pairing dart, true)
    | (dart, true) => (dart, false)
  left_inv := by
    rintro ⟨dart, side⟩
    cases side <;> simp [hinvolutive dart]
  right_inv := by
    rintro ⟨dart, side⟩
    cases side <;> simp [hinvolutive dart]

/-- Pair site ports along the medial strands around source vertices. -/
def wirePairing (rotation : Equiv.Perm α) :
    Equiv.Perm (α × Bool) where
  toFun
    | (dart, false) => (rotation.symm dart, true)
    | (dart, true) => (rotation dart, false)
  invFun
    | (dart, false) => (rotation.symm dart, true)
    | (dart, true) => (rotation dart, false)
  left_inv := by
    rintro ⟨dart, side⟩
    cases side <;> simp
  right_inv := by
    rintro ⟨dart, side⟩
    cases side <;> simp

theorem wirePairing_involutive (rotation : Equiv.Perm α) :
    Function.Involutive (wirePairing rotation) := by
  rintro ⟨dart, side⟩
  cases side <;> simp [wirePairing]

theorem wirePairing_fixedPointFree
    (rotation : Equiv.Perm α) (port : α × Bool) :
    wirePairing rotation port ≠ port := by
  rcases port with ⟨dart, side⟩
  cases side <;> simp [wirePairing]

/-- A face step at an own port runs backwards along a source face. -/
theorem faceStep_own
    (rotation pairing : Equiv.Perm α)
    (hinvolutive : Function.Involutive pairing)
    (dart : α) :
    (siteRotation pairing hinvolutive * wirePairing rotation)
        (dart, false) =
      (pairing (rotation.symm dart), false) := by
  simp [Equiv.Perm.mul_apply, siteRotation, wirePairing]

/-- A face step at a successor port follows a source vertex. -/
theorem faceStep_next
    (rotation pairing : Equiv.Perm α)
    (hinvolutive : Function.Involutive pairing)
    (dart : α) :
    (siteRotation pairing hinvolutive * wirePairing rotation)
        (dart, true) =
      (rotation dart, true) := by
  simp [Equiv.Perm.mul_apply, siteRotation, wirePairing]

/-- The two Boolean port sides give a disjoint-sum presentation of
the medial face permutation. -/
theorem faceOrbitCount_split
    [Fintype α] [DecidableEq α]
    (rotation pairing : Equiv.Perm α)
    (hinvolutive : Function.Involutive pairing) :
    orbitCount (siteRotation pairing hinvolutive *
        wirePairing rotation) =
      orbitCount (pairing * rotation.symm) +
        orbitCount rotation := by
  let e : α × Bool ≃ α ⊕ α :=
    (Equiv.prodComm α Bool).trans (Equiv.boolProdEquivSum α)
  calc
    orbitCount (siteRotation pairing hinvolutive *
        wirePairing rotation) =
        orbitCount (Equiv.Perm.sumCongr
          (pairing * rotation.symm) rotation) := by
      apply orbitCount_conj_equiv e
      rintro ⟨dart, side⟩
      cases side
      · change e ((siteRotation pairing hinvolutive *
          wirePairing rotation) (dart, false)) =
          Sum.inl ((pairing * rotation.symm) dart)
        rw [faceStep_own]
        rfl
      · change e ((siteRotation pairing hinvolutive *
          wirePairing rotation) (dart, true)) =
          Sum.inr (rotation dart)
        rw [faceStep_next]
        rfl
    _ = _ := orbitCount_sumCongr _ _

/-- The own-port face cycles count the source faces, because they
traverse the same permutation in reverse. -/
theorem reverseFace_orbitCount
    [Fintype α] [DecidableEq α]
    (rotation pairing : Equiv.Perm α)
    (hinvolutive : Function.Involutive pairing) :
    orbitCount (pairing * rotation.symm) =
      orbitCount (rotation * pairing) := by
  have hpairInv : pairing⁻¹ = pairing := by
    ext dart
    have h := hinvolutive (pairing⁻¹ dart)
    simpa using h.symm
  calc
    orbitCount (pairing * rotation.symm) =
        orbitCount (rotation * pairing)⁻¹ := by
      congr 1
      ext dart
      simp [Equiv.Perm.mul_apply, hpairInv]
    _ = orbitCount (rotation * pairing) := orbitCount_inv _

/-- A medial site map has one face for each source face and each
source vertex, with no planarity assumption. -/
theorem faceOrbitCount
    [Fintype α] [DecidableEq α]
    (rotation pairing : Equiv.Perm α)
    (hinvolutive : Function.Involutive pairing) :
    orbitCount (siteRotation pairing hinvolutive *
        wirePairing rotation) =
      orbitCount (rotation * pairing) + orbitCount rotation := by
  calc
    orbitCount (siteRotation pairing hinvolutive *
        wirePairing rotation) =
        orbitCount (pairing * rotation.symm) +
          orbitCount rotation :=
      faceOrbitCount_split rotation pairing hinvolutive
    _ = _ := by rw [reverseFace_orbitCount rotation pairing hinvolutive]

end Undec.Core.Holant.Problem.PottsMedial
