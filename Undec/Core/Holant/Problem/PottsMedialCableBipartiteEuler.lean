module

public import Undec.Core.Holant.Problem.PottsMedialCableEuler
public import Undec.Core.Holant.Source.BipartiteDegreeTwoCompression
public import Mathlib.Tactic

/-!
# Bipartite Euler certificate for medial cables

Inserting an equality-turn vertex on each medial wire gives a
bipartite site/turn system. Suppression recovers the cable site
system exactly, so the additional `D*u` turn vertices and `D*u`
edges cancel in Euler's equation.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.PottsMedial

open Undec.Core.Holant.Source
open Undec.Core.Holant.Source.Permutation

/-- The typed bipartite system underlying the numeric medial raw
code, with site ports on the left and binary turns on the right. -/
noncomputable def cableBipartiteSystem
    (code : MapCode) (hwell : code.WellFormed) (u : ℕ) :
    PermutationSystem
      (CablePort code u ⊕ CablePort code u) :=
  BipartiteDegreeTwo.system
    (Equiv.refl (CablePort code u))
    (cableSiteRotation code hwell u)
    (cableTurnRotation code hwell u)

/-- Suppressing the binary turns gives the cable site system. -/
theorem cableBipartiteSystem_compressed
    (code : MapCode) (hwell : code.WellFormed) (u : ℕ) :
    BipartiteDegreeTwo.compressedSystem
      (Equiv.refl (CablePort code u))
      (cableSiteRotation code hwell u)
      (cableTurnRotation code hwell u) =
        cableSiteSystem code hwell u := by
  ext <;> rfl

/-- Equality-turn subdivision preserves the cable-face count. -/
theorem cableBipartiteSystem_faceOrbitCount
    (code : MapCode) (hwell : code.WellFormed) (u : ℕ) :
    orbitCount ((cableBipartiteSystem code hwell u).left *
      (cableBipartiteSystem code hwell u).right) =
      orbitCount ((cableSiteSystem code hwell u).left *
        (cableSiteSystem code hwell u).right) := by
  rw [cableBipartiteSystem, BipartiteDegreeTwo.faceOrbitCount_eq]
  rw [cableBipartiteSystem_compressed]

/-- Equality-turn subdivision preserves connected components. -/
theorem cableBipartiteSystem_componentCount
    (code : MapCode) (hwell : code.WellFormed) (u : ℕ) :
    (cableBipartiteSystem code hwell u).componentCount =
      (cableSiteSystem code hwell u).componentCount := by
  rw [cableBipartiteSystem, BipartiteDegreeTwo.componentCount_eq]
  rw [cableBipartiteSystem_compressed]

/-- The bipartite code has one component at positive width. -/
theorem cableBipartiteSystem_componentCount_eq_one
    (code : MapCode) (hplane : code.IsPlane)
    (u : ℕ) (hu : 0 < u) :
    (cableBipartiteSystem code hplane.1 u).componentCount = 1 := by
  rw [cableBipartiteSystem_componentCount]
  exact cableSiteSystem_componentCount_eq_one code hplane u hu

/-- The site and turn vertex counts, `2D*u` incidence edges, and
the explicit cable-face count satisfy the planar Euler equation. -/
theorem cableBipartiteSystem_euler_eq_two
    (code : MapCode) (hplane : code.IsPlane) (n : ℕ) :
    (orbitCount
        (cableBipartiteSystem code hplane.1 (n + 1)).left : ℤ) -
      ((code.dartCount * 2) * (n + 1) : ℤ) +
      (orbitCount
        ((cableBipartiteSystem code hplane.1 (n + 1)).left *
          (cableBipartiteSystem code hplane.1 (n + 1)).right) : ℤ) = 2 := by
  have hsite := cableSiteSystem_euler_eq_two code hplane n
  have hfaces := cableBipartiteSystem_faceOrbitCount
    code hplane.1 (n + 1)
  have hsites := cableSiteRotation_orbitCount code hplane.1
    (n + 1) (by omega)
  have hturns := cableTurnRotation_orbitCount
    code hplane.1 (n + 1)
  have hturnVertex :
      orbitCount
          (cableBipartiteSystem code hplane.1 (n + 1)).left =
        orbitCount (cableSiteRotation code hplane.1 (n + 1)) +
          orbitCount (cableTurnRotation code hplane.1 (n + 1)) :=
    orbitCount_sumCongr _ _
  have hdouble :
      (((code.dartCount * 2) * (n + 1) : ℕ) : ℤ) =
        2 * ((code.dartCount * (n + 1) : ℕ) : ℤ) := by
    push_cast
    ring
  simp only [cableSiteSystem] at hsite
  rw [hsites] at hsite
  rw [hturnVertex, hfaces, hsites, hturns]
  change (code.edgeCount : ℤ) +
      (code.dartCount * (n + 1) : ℤ) -
      (code.dartCount : ℤ) * 2 * ((n : ℤ) + 1) +
      (orbitCount
        (cableSiteRotation code hplane.1 (n + 1) *
          cableTurnRotation code hplane.1 (n + 1)) : ℤ) = 2
  nlinarith [hsite]

end Undec.Core.Holant.Problem.PottsMedial
