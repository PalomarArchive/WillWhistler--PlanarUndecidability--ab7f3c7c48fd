module

public import Undec.Core.Holant.Source.GeneratedComponentEulerSurgery
public import Undec.Core.Holant.Source.MapGeneratedComponents
public import Undec.Core.Holant.Source.MapPermutations

/-!
# Map adapter for safe rotation surgery

The neutral `PermutationSystem.eulerPotential` omits only the edge term of a
map's component-Euler measure.  This module proves the exact adapter

```text
componentEulerMeasure = eulerPotential + edgeCount
```

and packages a finite safe rotation trace as a new well-formed `MapCode`
with the same dart carrier and edge pairing.  Since the edge count is
unchanged, every certified safe trace weakly decreases the
component-Euler measure.

This is a map-level transport layer only.  It contains no shape, boundary,
gluing, substitution, genus, planarity, or colouring theorem.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.MapCode

/-- A map's component-Euler measure is its neutral rotation/face potential
plus the fixed edge contribution. -/
theorem componentEulerMeasure_eq_eulerPotential_add_edgeCount
    (code : MapCode)
    (hwellFormed : code.WellFormed) :
    code.componentEulerMeasure =
      (code.componentPermutationSystem
          hwellFormed).eulerPotential +
        code.edgeCount := by
  unfold componentEulerMeasure
    eulerCharacteristic
    PermutationSystem.eulerPotential
  rw [
    code.componentPermutationSystem_componentCount
      hwellFormed,
    code.vertexCount_eq_orbitCount
      hwellFormed,
    code.faceCount_eq_orbitCount
      hwellFormed
  ]
  change
    2 * (code.componentCount : ℤ) -
        ((Permutation.orbitCount
          (code.rotationPermutation
            hwellFormed) : ℤ) +
          (Permutation.orbitCount
            (code.facePermutation
              hwellFormed) : ℤ) -
          (code.edgeCount : ℤ)) =
      2 * (code.componentCount : ℤ) -
        (Permutation.orbitCount
          (code.rotationPermutation
            hwellFormed) : ℤ) -
        (Permutation.orbitCount
          (code.rotationPermutation hwellFormed *
            code.pairingPermutation
              hwellFormed) : ℤ) +
        (code.edgeCount : ℤ)
  have hface :
      code.facePermutation hwellFormed =
        code.rotationPermutation hwellFormed *
          code.pairingPermutation hwellFormed := by
    apply Equiv.ext
    intro dart
    rfl
  rw [hface]
  ring

/-- Replace only the vertex rotation of a well-formed map by the left
generator produced by a tagged finite swap trace. -/
noncomputable def rotateByTrace
    (code : MapCode)
    (hwellFormed : code.WellFormed)
    (instructions :
      List
        (PermutationSystem.SwapInstruction
          (Fin code.dartCount))) :
    MapCode where
  dartCount := code.dartCount
  rotation :=
    (PermutationSystem.applySwapTrace
      instructions
      (code.componentPermutationSystem
        hwellFormed)).left
  pairing := code.pairing

/-- A rotation trace preserves well-formedness because it leaves the
fixed-point-free involutive edge pairing unchanged and returns a genuine
permutation as its new rotation. -/
theorem rotateByTrace_wellFormed
    (code : MapCode)
    (hwellFormed : code.WellFormed)
    (instructions :
      List
        (PermutationSystem.SwapInstruction
          (Fin code.dartCount))) :
    (code.rotateByTrace
      hwellFormed instructions).WellFormed := by
  refine
    ⟨(PermutationSystem.applySwapTrace
      instructions
      (code.componentPermutationSystem
        hwellFormed)).left.bijective,
      hwellFormed.2.1,
      hwellFormed.2.2⟩

/-- The component permutation system of `rotateByTrace` is literally the
neutral system produced by the trace. -/
theorem componentPermutationSystem_rotateByTrace
    (code : MapCode)
    (hwellFormed : code.WellFormed)
    (instructions :
      List
        (PermutationSystem.SwapInstruction
          (Fin code.dartCount)))
    (hsafe :
      PermutationSystem.SafeRotationTrace
        instructions
        (code.componentPermutationSystem
          hwellFormed)) :
    (code.rotateByTrace
        hwellFormed instructions).componentPermutationSystem
          (code.rotateByTrace_wellFormed
            hwellFormed instructions) =
      PermutationSystem.applySwapTrace
        instructions
        (code.componentPermutationSystem
          hwellFormed) := by
  apply PermutationSystem.ext
  · apply Equiv.ext
    intro dart
    rfl
  · exact
      (PermutationSystem.applySwapTrace_right_eq_of_safe
        instructions
        (code.componentPermutationSystem
          hwellFormed)
        hsafe).symm

/-- A finite safe rotation trace weakly decreases the map's
component-Euler measure. -/
theorem rotateByTrace_componentEulerMeasure_le
    (code : MapCode)
    (hwellFormed : code.WellFormed)
    (instructions :
      List
        (PermutationSystem.SwapInstruction
          (Fin code.dartCount)))
    (hsafe :
      PermutationSystem.SafeRotationTrace
        instructions
        (code.componentPermutationSystem
          hwellFormed)) :
    (code.rotateByTrace
        hwellFormed instructions).componentEulerMeasure ≤
      code.componentEulerMeasure := by
  rw [
    componentEulerMeasure_eq_eulerPotential_add_edgeCount
      (code.rotateByTrace
        hwellFormed instructions)
      (code.rotateByTrace_wellFormed
        hwellFormed instructions),
    componentEulerMeasure_eq_eulerPotential_add_edgeCount
      code hwellFormed,
    componentPermutationSystem_rotateByTrace
      code hwellFormed instructions hsafe
  ]
  change
    (PermutationSystem.applySwapTrace
        instructions
        (code.componentPermutationSystem
          hwellFormed)).eulerPotential +
          code.edgeCount ≤
      (code.componentPermutationSystem
        hwellFormed).eulerPotential +
          code.edgeCount
  simpa [add_comm] using
    add_le_add_right
      (PermutationSystem.eulerPotential_applySwapTrace_le_of_safe
        instructions
        (code.componentPermutationSystem
          hwellFormed)
        hsafe)
      code.edgeCount

end Undec.Core.Holant.Source.MapCode
