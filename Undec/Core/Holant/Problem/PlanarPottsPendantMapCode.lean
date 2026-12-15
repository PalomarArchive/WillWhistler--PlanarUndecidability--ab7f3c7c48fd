module

public import Undec.Core.Holant.Problem.PlanarThreeColouringPendantExtension
public import Undec.Core.Holant.Source.MapPermutations
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Tactic

/-!
# Numbered dart tables for inserting a pendant edge

Given a map code and one old dart, append two fresh darts. The first is
inserted into the old dart's vertex rotation; the second forms a new
singleton vertex. They pair with one another. This file first establishes
the literal table construction and its fixed-point-free involution law.
Planarity and the official encoded reduction require the orbit-count and
component proofs supplied by later layers.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

/-- Inclusion of an old dart in the enlarged numeric carrier. -/
def pendantOldDart (code : MapCode) (dart : Fin code.dartCount) :
    Fin (code.dartCount + 2) :=
  Fin.castAdd 2 dart

/-- The new dart on the chosen old vertex. -/
def pendantRootDart (code : MapCode) : Fin (code.dartCount + 2) :=
  Fin.natAdd code.dartCount (0 : Fin 2)

/-- The new dart at the degree-one vertex. -/
def pendantLeafDart (code : MapCode) : Fin (code.dartCount + 2) :=
  Fin.natAdd code.dartCount (1 : Fin 2)

/-- Rotation before splicing the appended edge into an old vertex. -/
def appendedRotation (code : MapCode) :
    Fin (code.dartCount + 2) → Fin (code.dartCount + 2) :=
  fun dart => finSumFinEquiv
    ((finSumFinEquiv.symm dart).map code.rotation id)

/-- Pairing of the old edges and the new two-dart edge. -/
def appendedPairing (code : MapCode) :
    Fin (code.dartCount + 2) → Fin (code.dartCount + 2) :=
  fun dart => finSumFinEquiv
    ((finSumFinEquiv.symm dart).map code.pairing
      (Equiv.swap (0 : Fin 2) 1))

/-- Splice the root dart into the old rotation by exchanging the two
rotation targets. The expression is an executable finite-table function. -/
def pendantRotation (code : MapCode) (site : Fin code.dartCount) :
    Fin (code.dartCount + 2) → Fin (code.dartCount + 2) :=
  fun dart =>
    Equiv.swap
      (pendantOldDart code (code.rotation site))
      (pendantRootDart code)
      (appendedRotation code dart)

/-- The concrete enlarged map table; its two new darts are numbered
`dartCount` and `dartCount + 1`. -/
def pendantMapCode (code : MapCode) (site : Fin code.dartCount) : MapCode where
  dartCount := code.dartCount + 2
  rotation := pendantRotation code site
  pairing := appendedPairing code

@[simp]
theorem pendantMapCode_dartCount (code : MapCode) (site : Fin code.dartCount) :
    (pendantMapCode code site).dartCount = code.dartCount + 2 := rfl

@[simp]
theorem pendantMapCode_rotation (code : MapCode) (site : Fin code.dartCount)
    (dart : Fin (code.dartCount + 2)) :
    (pendantMapCode code site).rotation dart =
      pendantRotation code site dart := rfl

@[simp]
theorem pendantMapCode_pairing (code : MapCode) (site : Fin code.dartCount)
    (dart : Fin (code.dartCount + 2)) :
    (pendantMapCode code site).pairing dart =
      appendedPairing code dart := rfl

@[simp]
theorem appendedRotation_old (code : MapCode)
    (dart : Fin code.dartCount) :
    appendedRotation code (pendantOldDart code dart) =
      pendantOldDart code (code.rotation dart) := by
  simp [appendedRotation, pendantOldDart]

@[simp]
theorem appendedRotation_root (code : MapCode) :
    appendedRotation code (pendantRootDart code) =
      pendantRootDart code := by
  simp [appendedRotation, pendantRootDart]

@[simp]
theorem appendedRotation_leaf (code : MapCode) :
    appendedRotation code (pendantLeafDart code) =
      pendantLeafDart code := by
  simp [appendedRotation, pendantLeafDart]

@[simp]
theorem appendedPairing_old (code : MapCode)
    (dart : Fin code.dartCount) :
    appendedPairing code (pendantOldDart code dart) =
      pendantOldDart code (code.pairing dart) := by
  simp [appendedPairing, pendantOldDart]

@[simp]
theorem appendedPairing_root (code : MapCode) :
    appendedPairing code (pendantRootDart code) =
      pendantLeafDart code := by
  simp [appendedPairing, pendantRootDart, pendantLeafDart]

@[simp]
theorem appendedPairing_leaf (code : MapCode) :
    appendedPairing code (pendantLeafDart code) =
      pendantRootDart code := by
  simp [appendedPairing, pendantRootDart, pendantLeafDart]

/-- Every enlarged dart is old, the new root dart, or the new leaf dart. -/
theorem pendantDart_cases (code : MapCode)
    (dart : Fin (code.dartCount + 2)) :
    (∃ old : Fin code.dartCount, dart = pendantOldDart code old) ∨
      dart = pendantRootDart code ∨ dart = pendantLeafDart code := by
  have hback := finSumFinEquiv.apply_symm_apply dart
  cases hsplit : finSumFinEquiv.symm dart with
  | inl old =>
      left
      exact ⟨old, by simpa [pendantOldDart, hsplit] using hback.symm⟩
  | inr fresh =>
      fin_cases fresh
      · exact Or.inr (Or.inl (by
          simpa [pendantRootDart, hsplit] using hback.symm))
      · exact Or.inr (Or.inr (by
          simpa [pendantLeafDart, hsplit] using hback.symm))

/-- The appended pairing remains an involution. -/
theorem appendedPairing_involutive (code : MapCode)
    (hwell : code.WellFormed) :
    Function.Involutive (appendedPairing code) := by
  intro dart
  rcases pendantDart_cases code dart with ⟨old, rfl⟩ | rfl | rfl
  · simp [hwell.2.1 old]
  · simp
  · simp

/-- The appended pairing has no fixed dart. -/
theorem appendedPairing_fixedPointFree (code : MapCode)
    (hwell : code.WellFormed) (dart : Fin (code.dartCount + 2)) :
    appendedPairing code dart ≠ dart := by
  rcases pendantDart_cases code dart with ⟨old, rfl⟩ | rfl | rfl
  · intro heq
    rw [appendedPairing_old] at heq
    exact hwell.2.2 old
      ((Fin.castAdd_injective code.dartCount 2) heq)
  · rw [appendedPairing_root]
    intro heq
    have h : (1 : Fin 2) = 0 :=
      (Fin.natAdd_injective 2 code.dartCount) heq
    contradiction
  · rw [appendedPairing_leaf]
    intro heq
    have h : (0 : Fin 2) = 1 :=
      (Fin.natAdd_injective 2 code.dartCount) heq
    contradiction

/-- The appended rotation is a bijection whenever the old rotation is. -/
theorem appendedRotation_bijective (code : MapCode)
    (hwell : code.WellFormed) :
    Function.Bijective (appendedRotation code) := by
  let augmented : Fin (code.dartCount + 2) ≃ Fin (code.dartCount + 2) :=
    ((finSumFinEquiv : Fin code.dartCount ⊕ Fin 2 ≃
      Fin (code.dartCount + 2)).symm).trans
      ((Equiv.sumCongr
        (Equiv.ofBijective code.rotation hwell.1)
        (Equiv.refl (Fin 2))).trans
          (finSumFinEquiv : Fin code.dartCount ⊕ Fin 2 ≃
            Fin (code.dartCount + 2)))
  have hfun : augmented = appendedRotation code := by
    funext dart
    rfl
  rw [← hfun]
  exact augmented.bijective

/-- The spliced rotation is a bijection. -/
theorem pendantRotation_bijective (code : MapCode)
    (hwell : code.WellFormed) (site : Fin code.dartCount) :
    Function.Bijective (pendantRotation code site) := by
  change Function.Bijective
    ((Equiv.swap
      (pendantOldDart code (code.rotation site))
      (pendantRootDart code)) ∘ appendedRotation code)
  exact (Equiv.swap _ _).bijective.comp (appendedRotation_bijective code hwell)

/-- Appending and splicing one pendant edge preserves map well-formedness. -/
theorem pendantMapCode_wellFormed (code : MapCode)
    (hwell : code.WellFormed) (site : Fin code.dartCount) :
    (pendantMapCode code site).WellFormed :=
  ⟨pendantRotation_bijective code hwell site,
    appendedPairing_involutive code hwell,
    appendedPairing_fixedPointFree code hwell⟩

@[simp]
theorem pendantRotation_old_site (code : MapCode)
    (site : Fin code.dartCount) :
    pendantRotation code site (pendantOldDart code site) =
      pendantRootDart code := by
  simp [pendantRotation]

@[simp]
theorem pendantRotation_root (code : MapCode)
    (site : Fin code.dartCount) :
    pendantRotation code site (pendantRootDart code) =
      pendantOldDart code (code.rotation site) := by
  simp [pendantRotation]

@[simp]
theorem pendantRotation_leaf (code : MapCode)
    (site : Fin code.dartCount) :
    pendantRotation code site (pendantLeafDart code) =
      pendantLeafDart code := by
  simp only [pendantRotation, appendedRotation_leaf]
  apply Equiv.swap_apply_of_ne_of_ne
  · intro heq
    have h := congrArg
      (finSumFinEquiv : Fin code.dartCount ⊕ Fin 2 ≃
        Fin (code.dartCount + 2)).symm heq
    simp [pendantOldDart, pendantLeafDart] at h
  · simp [pendantRootDart, pendantLeafDart]

/-- Every other old rotation arrow is unchanged after the splice. -/
theorem pendantRotation_old_other (code : MapCode)
    (hwell : code.WellFormed) (site dart : Fin code.dartCount)
    (hother : dart ≠ site) :
    pendantRotation code site (pendantOldDart code dart) =
      pendantOldDart code (code.rotation dart) := by
  have hrotation : code.rotation dart ≠ code.rotation site :=
    fun heq => hother (hwell.1.1 heq)
  simp only [pendantRotation, appendedRotation_old]
  apply Equiv.swap_apply_of_ne_of_ne
  · exact (Fin.castAdd_injective code.dartCount 2).ne hrotation
  · intro heq
    have h := congrArg
      (finSumFinEquiv : Fin code.dartCount ⊕ Fin 2 ≃
        Fin (code.dartCount + 2)).symm heq
    simp [pendantOldDart, pendantRootDart] at h

end Undec.Core.Holant.Problem
