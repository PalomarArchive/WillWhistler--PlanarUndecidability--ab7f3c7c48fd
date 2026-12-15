module

public import Undec.Core.Holant.Problem.PottsMedialSiteEuler
public import Undec.Core.Holant.Source.BipartiteDegreeTwoCompression
public import Mathlib.Tactic

/-!
# Bipartite equality-turn subdivision of the medial graph

Insert one two-valent turn vertex on each medial wire. Site ports form
the left shore and turn ports the right shore. Suppressing the turn
vertices recovers the unsplit medial site system exactly, so the face
count and component count transport without a drawing argument.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.PottsMedial

open Undec.Core.Holant.Source
open Undec.Core.Holant.Source.Permutation

/-- Relabel the two endpoints of each medial wire by one source dart
and a Boolean endpoint choice. -/
def wirePortEquiv {α : Type*}
    (rotation : Equiv.Perm α) : Bool × α ≃ α × Bool where
  toFun
    | (false, dart) => (dart, false)
    | (true, dart) => (rotation.symm dart, true)
  invFun
    | (dart, false) => (false, dart)
    | (dart, true) => (true, rotation dart)
  left_inv := by
    rintro ⟨role, dart⟩
    cases role <;> simp
  right_inv := by
    rintro ⟨dart, role⟩
    cases role <;> simp

theorem wirePortEquiv_intertwines {α : Type*}
    (rotation : Equiv.Perm α) (position : Bool × α) :
    wirePortEquiv rotation
        ((prodIdentity (β := α)
          (Equiv.swap false true)) position) =
      wirePairing rotation (wirePortEquiv rotation position) := by
  rcases position with ⟨role, dart⟩
  cases role <;>
    simp [wirePortEquiv, prodIdentity, wirePairing]

private theorem boolFlip_orbitCount :
    orbitCount (Equiv.swap false true) = 1 := by
  have h := orbitCount_conj_equiv finTwoEquiv
    (by
      intro port
      fin_cases port <;> decide :
      ∀ port : Fin 2,
        finTwoEquiv (finRotate 2 port) =
          (Equiv.swap false true) (finTwoEquiv port))
  rw [orbitCount_finRotate] at h
  simpa using h.symm

/-- The wire involution has one two-cycle per source dart, hence one
turn vertex per source dart in the subdivided graph. -/
theorem wirePairing_orbitCount_eq_dartCount
    (code : MapCode) (hwell : code.WellFormed) :
    orbitCount (wirePairing
      (code.rotationPermutation hwell)) = code.dartCount := by
  have htransport := orbitCount_conj_equiv
    (wirePortEquiv (code.rotationPermutation hwell))
    (wirePortEquiv_intertwines
      (code.rotationPermutation hwell))
  rw [orbitCount_prodCongr_one, boolFlip_orbitCount] at htransport
  simpa using htransport.symm

/-- The bipartite degree-two expansion of the unsplit medial graph. -/
noncomputable def turnSystem
    (code : MapCode) (hwell : code.WellFormed) :
    PermutationSystem
      ((Fin code.dartCount × Bool) ⊕
        (Fin code.dartCount × Bool)) :=
  BipartiteDegreeTwo.system
    (Equiv.refl (Fin code.dartCount × Bool))
    (siteSystem code hwell).left
    (siteSystem code hwell).right

/-- Suppressing every turn vertex gives the original site system. -/
theorem turnSystem_compressed
    (code : MapCode) (hwell : code.WellFormed) :
    BipartiteDegreeTwo.compressedSystem
      (Equiv.refl (Fin code.dartCount × Bool))
      (siteSystem code hwell).left
      (siteSystem code hwell).right =
        siteSystem code hwell := by
  ext <;> rfl

/-- Degree-two subdivision preserves all medial face cycles. -/
theorem turnSystem_faceOrbitCount
    (code : MapCode) (hwell : code.WellFormed) :
    orbitCount ((turnSystem code hwell).left *
      (turnSystem code hwell).right) =
      orbitCount ((siteSystem code hwell).left *
        (siteSystem code hwell).right) := by
  rw [turnSystem, BipartiteDegreeTwo.faceOrbitCount_eq]
  rw [turnSystem_compressed]

/-- Degree-two subdivision preserves the number of connected
components. -/
theorem turnSystem_componentCount
    (code : MapCode) (hwell : code.WellFormed) :
    (turnSystem code hwell).componentCount =
      (siteSystem code hwell).componentCount := by
  rw [turnSystem, BipartiteDegreeTwo.componentCount_eq]
  rw [turnSystem_compressed]

/-- The bipartite turn system has one component for a public plane
source map. -/
theorem turnSystem_componentCount_eq_one
    (code : MapCode) (hplane : code.IsPlane) :
    (turnSystem code hplane.1).componentCount = 1 := by
  rw [turnSystem_componentCount]
  exact siteSystem_componentCount_eq_one code hplane

/-- With one turn on each medial wire, the bipartite graph has
`E_source + D_source` vertices, `2 D_source` edges, and the same faces
as the unsplit medial graph. Its Euler characteristic remains two. -/
theorem turnSystem_euler_eq_two
    (code : MapCode) (hplane : code.IsPlane) :
    (orbitCount (turnSystem code hplane.1).left : ℤ) -
      (2 * code.dartCount : ℤ) +
      (orbitCount
        ((turnSystem code hplane.1).left *
          (turnSystem code hplane.1).right) : ℤ) = 2 := by
  have hsite := siteSystem_euler_eq_two code hplane
  have hfaces := turnSystem_faceOrbitCount code hplane.1
  have hsites := siteRotation_orbitCount_eq_edgeCount
    code hplane.1
  have hturns := wirePairing_orbitCount_eq_dartCount
    code hplane.1
  have hturnVertex : orbitCount (turnSystem code hplane.1).left =
      orbitCount (siteSystem code hplane.1).left +
        orbitCount (siteSystem code hplane.1).right := by
    exact orbitCount_sumCongr _ _
  change
    orbitCount (siteSystem code hplane.1).right =
      code.dartCount at hturns
  omega

end Undec.Core.Holant.Problem.PottsMedial
