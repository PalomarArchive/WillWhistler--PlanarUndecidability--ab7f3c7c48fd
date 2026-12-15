module

public import Undec.Core.Holant.Source.CombinatorialMap

/-!
# Components and total genus of finite combinatorial maps

The connected `MapCode.HasGenus` convention is appropriate when one map
component represents one closed orientable surface.  General planar CSP and
Holant instances may be disconnected, including the empty instance.  For
those sources the correct rotation-system invariant is

`V - E + F = 2 * componentCount - 2 * totalGenus`.

This module defines component representatives by bounded reachability and
uses that invariant without changing the connected API.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.MapCode

/-- A dart is the least-numbered dart in its rotation/pairing connected
component. -/
def IsComponentMinimum (code : MapCode)
    (dart : Fin code.dartCount) : Prop :=
  ∀ target,
    target ∈ code.reachableFrom dart →
      dart.val ≤ target.val

/-- Component-minimum selection is decidable by bounded reachability. -/
instance instDecidableIsComponentMinimum
    (code : MapCode) (dart : Fin code.dartCount) :
    Decidable (code.IsComponentMinimum dart) := by
  unfold IsComponentMinimum
  infer_instance

/-- Number of connected components carrying at least one dart.  The empty
map has component count zero. -/
def componentCount (code : MapCode) : ℕ :=
  ((Finset.univ : Finset (Fin code.dartCount)).filter
    code.IsComponentMinimum).card

/-- Twice the total orientable genus encoded by a well-formed map,
whenever the map satisfies a componentwise total-genus equation.  Naming
this expression keeps later substitution and disjoint-union proofs stated
against one auditable invariant. -/
def componentEulerMeasure (code : MapCode) : ℤ :=
  2 * (code.componentCount : ℤ) -
    code.eulerCharacteristic

/-- A well-formed rotation system has the declared sum of component genera.

Each connected component is interpreted as its own capped orientable
surface.  Thus genus zero is the componentwise planar convention and the
empty map has total genus zero. -/
def HasTotalGenus (code : MapCode) (totalGenus : ℕ) : Prop :=
  code.WellFormed ∧
    code.eulerCharacteristic =
      2 * (code.componentCount : ℤ) -
        2 * (totalGenus : ℤ)

/-- The componentwise total-genus equation is equivalently a prescribed
value of the named component-Euler measure. -/
theorem hasTotalGenus_iff_componentEulerMeasure
    (code : MapCode) (totalGenus : ℕ) :
    code.HasTotalGenus totalGenus ↔
      code.WellFormed ∧
        code.componentEulerMeasure =
          2 * (totalGenus : ℤ) := by
  unfold HasTotalGenus componentEulerMeasure
  constructor <;> rintro ⟨hwellFormed, hequation⟩
  · exact ⟨hwellFormed, by omega⟩
  · exact ⟨hwellFormed, by omega⟩

/-- Componentwise planarity of a possibly disconnected rotation system. -/
def IsPlanar (code : MapCode) : Prop :=
  code.HasTotalGenus 0

/-- A fixed total-genus claim is decidable from the finite map tables. -/
instance instDecidableHasTotalGenus
    (code : MapCode) (totalGenus : ℕ) :
    Decidable (code.HasTotalGenus totalGenus) := by
  unfold HasTotalGenus
  infer_instance

/-- Componentwise planarity is decidable from the finite map tables. -/
instance instDecidableIsPlanar (code : MapCode) :
    Decidable code.IsPlanar := by
  unfold IsPlanar
  infer_instance

/-- Componentwise planarity is exactly total genus zero. -/
theorem isPlanar_iff_hasTotalGenus_zero (code : MapCode) :
    code.IsPlanar ↔ code.HasTotalGenus 0 :=
  Iff.rfl

/-- A nonempty connected map has exactly one least component
representative. -/
theorem componentCount_eq_one_of_connected
    (code : MapCode) (hconnected : code.Connected)
    (hnonempty : 0 < code.dartCount) :
    code.componentCount = 1 := by
  let first : Fin code.dartCount :=
    ⟨0, hnonempty⟩
  have hminimum_iff
      (dart : Fin code.dartCount) :
      code.IsComponentMinimum dart ↔ dart = first := by
    constructor
    · intro hminimum
      apply Fin.ext
      have hleast :=
        hminimum first (hconnected dart first)
      simp [first] at hleast
      omega
    · intro hdart
      subst dart
      intro target _htarget
      simp [first]
  have hfilter :
      (Finset.univ :
          Finset (Fin code.dartCount)).filter
          code.IsComponentMinimum =
        {first} := by
    ext dart
    simp only [Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_singleton]
    exact hminimum_iff dart
  rw [componentCount, hfilter]
  simp

/-- On a nonempty connected map, the total-genus convention agrees exactly
with the connected-surface genus convention. -/
theorem hasTotalGenus_iff_hasGenus_of_connected
    (code : MapCode) (totalGenus : ℕ)
    (hconnected : code.Connected)
    (hnonempty : 0 < code.dartCount) :
    code.HasTotalGenus totalGenus ↔
      code.HasGenus totalGenus := by
  have hcomponents :=
    componentCount_eq_one_of_connected
      code hconnected hnonempty
  constructor
  · rintro ⟨hwell, heuler⟩
    refine
      ⟨hwell, hnonempty, hconnected, ?_⟩
    simpa [hcomponents] using heuler
  · rintro ⟨hwell, _hnonempty,
      _hconnected, heuler⟩
    refine ⟨hwell, ?_⟩
    simpa [hcomponents] using heuler

/-- On a nonempty connected map, componentwise planarity agrees with the
original connected `IsPlane` predicate. -/
theorem isPlanar_iff_isPlane_of_connected
    (code : MapCode) (hconnected : code.Connected)
    (hnonempty : 0 < code.dartCount) :
    code.IsPlanar ↔ code.IsPlane := by
  have hcomponents :=
    componentCount_eq_one_of_connected
      code hconnected hnonempty
  constructor
  · rintro ⟨hwell, heuler⟩
    refine
      ⟨hwell, hnonempty, hconnected, ?_⟩
    simpa [IsPlanar, HasTotalGenus,
      hcomponents] using heuler
  · rintro ⟨hwell, _hnonempty,
      _hconnected, heuler⟩
    refine ⟨hwell, ?_⟩
    simpa [IsPlanar, HasTotalGenus,
      hcomponents] using heuler

end Undec.Core.Holant.Source.MapCode
