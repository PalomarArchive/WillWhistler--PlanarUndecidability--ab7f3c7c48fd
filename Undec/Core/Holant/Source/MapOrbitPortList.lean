module

public import Undec.Core.Holant.Source.MapPermutations
public import Undec.Core.Holant.Source.PermutationOrbitQuotient
public import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-!
# Ordered ports of a finite-map vertex orbit

`Equiv.Perm.toList` enumerates a moved cycle in rotation order but
returns the empty list at a fixed point. A fixed point is still a
one-port graph vertex, so this wrapper inserts its singleton port.
The resulting list is nonempty, has no duplicate darts, contains
exactly one rotation orbit, and its cyclic successor is the rotation.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.MapCode

open Undec.Core.Holant.Source.Permutation

/-- The port list of the vertex containing `seed`, starting at that
dart and following the map's rotation. -/
def orbitPortList {n : ℕ}
    (rotation : Equiv.Perm (Fin n)) (seed : Fin n) : List (Fin n) :=
  if rotation seed = seed then [seed] else rotation.toList seed

theorem orbitPortList_nonempty {n : ℕ}
    (rotation : Equiv.Perm (Fin n)) (seed : Fin n) :
    (orbitPortList rotation seed).length > 0 := by
  by_cases hfixed : rotation seed = seed
  · simp [orbitPortList, hfixed]
  · have hsupport : seed ∈ rotation.support :=
      Equiv.Perm.mem_support.mpr hfixed
    simpa [orbitPortList, hfixed] using
      Equiv.Perm.length_toList_pos_of_mem_support rotation seed hsupport

theorem orbitPortList_nodup {n : ℕ}
    (rotation : Equiv.Perm (Fin n)) (seed : Fin n) :
    (orbitPortList rotation seed).Nodup := by
  by_cases hfixed : rotation seed = seed
  · simp [orbitPortList, hfixed]
  · simpa [orbitPortList, hfixed] using
      Equiv.Perm.nodup_toList rotation seed

theorem mem_orbitPortList_iff_sameCycle {n : ℕ}
    (rotation : Equiv.Perm (Fin n))
    (seed target : Fin n) :
    target ∈ orbitPortList rotation seed ↔
      rotation.SameCycle seed target := by
  by_cases hfixed : rotation seed = seed
  · simp only [orbitPortList, hfixed, ↓reduceIte, List.mem_singleton]
    constructor
    · intro h
      subst target
      exact Equiv.Perm.SameCycle.refl rotation seed
    · intro hsame
      exact Permutation.sameCycle_eq_of_fixed hsame hfixed
  · have hsupport : seed ∈ rotation.support :=
      Equiv.Perm.mem_support.mpr hfixed
    simp [orbitPortList, hfixed,
      Equiv.Perm.mem_toList_iff, hsupport]

theorem orbitPortList_next_eq_rotation {n : ℕ}
    (rotation : Equiv.Perm (Fin n))
    (seed target : Fin n)
    (hmem : target ∈ orbitPortList rotation seed) :
    (orbitPortList rotation seed).next target hmem =
      rotation target := by
  by_cases hfixed : rotation seed = seed
  · have htarget : target = seed := by
      simpa [orbitPortList, hfixed] using hmem
    subst target
    simpa [orbitPortList, hfixed] using
      (List.next_singleton seed seed (by simp))
  · have hmem' : target ∈ rotation.toList seed := by
      simpa [orbitPortList, hfixed] using hmem
    simpa [orbitPortList, hfixed] using
      Equiv.Perm.next_toList_eq_apply rotation seed target hmem'

end Undec.Core.Holant.Source.MapCode
