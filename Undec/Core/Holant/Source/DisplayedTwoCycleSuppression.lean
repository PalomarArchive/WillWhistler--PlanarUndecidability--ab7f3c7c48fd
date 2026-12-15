module

public import Undec.Core.Holant.Source.DisplayedTwoCycleFamily

/-!
# Iterated suppression of displayed two-dart vertices

This module recursively suppresses the last member of a finite disjoint
family of displayed two-cycles.  Because each suppression changes the
carrier, the result packages:

* its finite carrier and decidable equality;
* the final two-permutation system; and
* an embedding of final survivors back into the original carrier.

The principal theorem proves that suppressing `n` displayed pairs raises
the neutral Euler potential by exactly `n`.  Consequently deleting the
same number of edges preserves the complete Euler measure.

There is no shape, substitution-output, surface, or planarity theorem here.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

open Permutation

namespace PermutationSystem

universe u

/-- A finite carrier-changing suppression result, together with the
inclusion of its survivors into the original carrier. -/
structure SuppressionResult (ambient : Type u) where
  Carrier : Type u
  fintypeCarrier : Fintype Carrier
  decidableEqCarrier : DecidableEq Carrier
  system : PermutationSystem Carrier
  inclusion : Carrier ↪ ambient

namespace SuppressionResult

variable {ambient β : Type u}

instance (result : SuppressionResult ambient) :
    Fintype result.Carrier :=
  result.fintypeCarrier

instance (result : SuppressionResult ambient) :
    DecidableEq result.Carrier :=
  result.decidableEqCarrier

/-- Neutral Euler potential of the packaged final system. -/
noncomputable def eulerPotential
    (result : SuppressionResult ambient) : ℤ :=
  result.system.eulerPotential

/-- The zero-suppression result. -/
def identity
    [Fintype ambient] [DecidableEq ambient]
    (system : PermutationSystem ambient) :
    SuppressionResult ambient where
  Carrier := ambient
  fintypeCarrier := inferInstance
  decidableEqCarrier := inferInstance
  system := system
  inclusion := Function.Embedding.refl ambient

/-- Regard a result over an intermediate carrier as a result over a larger
ambient carrier. -/
def lift
    (result : SuppressionResult β)
    (embedding : β ↪ ambient) :
    SuppressionResult ambient where
  Carrier := result.Carrier
  fintypeCarrier := result.fintypeCarrier
  decidableEqCarrier :=
    result.decidableEqCarrier
  system := result.system
  inclusion :=
    result.inclusion.trans embedding

@[simp]
theorem identity_system
    [Fintype ambient] [DecidableEq ambient]
    (system : PermutationSystem ambient) :
    (identity system).system = system :=
  rfl

@[simp]
theorem lift_system
    (result : SuppressionResult β)
    (embedding : β ↪ ambient) :
    (result.lift embedding).system =
      result.system :=
  rfl

@[simp]
theorem eulerPotential_identity
    [Fintype ambient] [DecidableEq ambient]
    (system : PermutationSystem ambient) :
    (identity system).eulerPotential =
      system.eulerPotential :=
  rfl

@[simp]
theorem eulerPotential_lift
    (result : SuppressionResult β)
    (embedding : β ↪ ambient) :
    (result.lift embedding).eulerPotential =
      result.eulerPotential :=
  rfl

end SuppressionResult

namespace DisplayedTwoCycleFamily

/-- Suppress a complete displayed family from last index to first.  The
recursion is polymorphic in the carrier because every step passes to a
two-point survivor subtype. -/
noncomputable def suppressAll :
    (pairCount : ℕ) →
    {α : Type u} →
    [Fintype α] →
    [DecidableEq α] →
    (system : PermutationSystem α) →
    DisplayedTwoCycleFamily
      system pairCount →
    SuppressionResult α
  | 0, _α, _, _, system, _ =>
      SuppressionResult.identity system
  | n + 1, α, _, _, _system, family =>
      let lastFirst :=
        family.first (Fin.last n)
      let lastSecond :=
        family.second (Fin.last n)
      let smallerResult :=
        suppressAll n
          family.suppressLast
          family.dropLast
      smallerResult.lift
        (Function.Embedding.subtype
          (fun point : α =>
            point ≠ lastFirst ∧
              point ≠ lastSecond))

@[simp]
theorem suppressAll_zero
    {α : Type u}
    [Fintype α] [DecidableEq α]
    (system : PermutationSystem α)
    (family :
      DisplayedTwoCycleFamily system 0) :
    suppressAll 0 system family =
      SuppressionResult.identity system :=
  rfl

/-- Iterated suppression raises the neutral Euler potential once per
displayed two-cycle. -/
theorem suppressAll_eulerPotential
    (pairCount : ℕ)
    {α : Type u}
    [Fintype α] [DecidableEq α]
    (system : PermutationSystem α)
    (family :
      DisplayedTwoCycleFamily
        system pairCount)
    (hinvolutive :
      Function.Involutive system.right)
    (hfixedPointFree :
      ∀ point, system.right point ≠ point) :
    (suppressAll
      pairCount system family).eulerPotential =
        system.eulerPotential + pairCount := by
  induction pairCount generalizing α with
  | zero =>
      simp [suppressAll]
  | succ n inductionHypothesis =>
      let last := Fin.last n
      let hcycle :=
        family.displayedTwoCycle last
      let suppressed :=
        family.suppressLast
      have hstep :
          suppressed.eulerPotential =
            system.eulerPotential + 1 :=
        suppressTwoDartVertex_eulerPotential
          system
          (family.first last)
          (family.second last)
          hcycle
          hinvolutive hfixedPointFree
      have htail :=
        inductionHypothesis
          suppressed
          family.dropLast
          (family.suppressLast_right_involutive
            hinvolutive hfixedPointFree)
          (family.suppressLast_right_fixedPointFree
            hinvolutive hfixedPointFree)
      change
        (suppressAll
          n suppressed family.dropLast).eulerPotential =
            system.eulerPotential + (n + 1)
      omega

/-- If the edge count falls by the number of suppressed pairs, complete
Euler measure is preserved. -/
theorem suppressAll_eulerPotential_add_edgeCount
    (pairCount : ℕ)
    {α : Type u}
    [Fintype α] [DecidableEq α]
    (system : PermutationSystem α)
    (family :
      DisplayedTwoCycleFamily
        system pairCount)
    (hinvolutive :
      Function.Involutive system.right)
    (hfixedPointFree :
      ∀ point, system.right point ≠ point)
    (oldEdgeCount newEdgeCount : ℕ)
    (hedge :
      newEdgeCount + pairCount =
        oldEdgeCount) :
    (suppressAll
        pairCount system family).eulerPotential +
          newEdgeCount =
      system.eulerPotential +
        oldEdgeCount := by
  have hpotential :=
    suppressAll_eulerPotential
      pairCount system family
      hinvolutive hfixedPointFree
  have hedgeInt :
      (newEdgeCount : ℤ) +
          pairCount =
        (oldEdgeCount : ℤ) := by
    exact_mod_cast hedge
  omega

end DisplayedTwoCycleFamily

end PermutationSystem

end Undec.Core.Holant.Source
