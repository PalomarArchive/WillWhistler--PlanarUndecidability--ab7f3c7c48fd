module

public import Undec.Core.Holant.Source.PermutationEulerParity
public import Undec.Core.Holant.Source.GeneratedComponentProductOrbit
public import Undec.Core.Holant.Source.PermutationOrbitRestriction

/-!
# Euler parity within each permutation-system component

The two generators of a finite rotation system preserve their generated
components. Restricting both to one component therefore gives another
finite permutation system. Euler parity applies to this restriction,
without a planarity hypothesis. This local form is the parity input
for disconnected face-orientation equations.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

open Permutation
open scoped Classical

noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Darts in one generated component of a two-permutation system. -/
abbrev PermutationSystem.ComponentDarts
    (system : PermutationSystem α)
    (component : system.ComponentQuotient) :=
  {dart : α // (Quotient.mk _ dart : system.ComponentQuotient) = component}

namespace PermutationSystem

omit [Fintype α] [DecidableEq α] in
/-- Vertex rotation preserves each generated component. -/
theorem component_left_iff
    (system : PermutationSystem α)
    (component : system.ComponentQuotient) (dart : α) :
    ((Quotient.mk _ (system.left dart) : system.ComponentQuotient) = component) ↔
      ((Quotient.mk _ dart : system.ComponentQuotient) = component) := by
  have hconnected : system.Connected dart (system.left dart) :=
    Relation.EqvGen.rel _ _ (Or.inl rfl)
  have heq : (Quotient.mk _ dart : system.ComponentQuotient) =
      Quotient.mk _ (system.left dart) := Quotient.sound hconnected
  rw [← heq]

omit [Fintype α] [DecidableEq α] in
/-- Edge pairing preserves each generated component. -/
theorem component_right_iff
    (system : PermutationSystem α)
    (component : system.ComponentQuotient) (dart : α) :
    ((Quotient.mk _ (system.right dart) : system.ComponentQuotient) = component) ↔
      ((Quotient.mk _ dart : system.ComponentQuotient) = component) := by
  have hconnected : system.Connected dart (system.right dart) :=
    Relation.EqvGen.rel _ _ (Or.inr rfl)
  have heq : (Quotient.mk _ dart : system.ComponentQuotient) =
      Quotient.mk _ (system.right dart) := Quotient.sound hconnected
  rw [← heq]

/-- Vertex rotation restricted to one generated component. -/
def componentLeft
    (system : PermutationSystem α)
    (component : system.ComponentQuotient) :
    Equiv.Perm (system.ComponentDarts component) :=
  system.left.subtypePerm (system.component_left_iff component)

/-- Edge pairing restricted to one generated component. -/
def componentRight
    (system : PermutationSystem α)
    (component : system.ComponentQuotient) :
    Equiv.Perm (system.ComponentDarts component) :=
  system.right.subtypePerm (system.component_right_iff component)

/-- The restricted rotation system. -/
def componentSystem
    (system : PermutationSystem α)
    (component : system.ComponentQuotient) :
    PermutationSystem (system.ComponentDarts component) where
  left := system.componentLeft component
  right := system.componentRight component

/-- Membership of a dart in a chosen generated component. -/
def componentOrbitPredicate
    (system : PermutationSystem α)
    (component : system.ComponentQuotient) (dart : α) : Prop :=
  (Quotient.mk _ dart : system.ComponentQuotient) = component

omit [Fintype α] [DecidableEq α] in
/-- Component membership is constant along any path of the two
generators. -/
theorem componentOrbitPredicate_iff_of_connected
    (system : PermutationSystem α)
    (component : system.ComponentQuotient)
    {first second : α}
    (hconnected : system.Connected first second) :
    componentOrbitPredicate system component first ↔
      componentOrbitPredicate system component second := by
  have heq : (Quotient.mk _ first : system.ComponentQuotient) =
      Quotient.mk _ second := Quotient.sound hconnected
  simp only [componentOrbitPredicate, heq]

/-- The restricted vertex-orbit count is the number of full vertex
orbits lying in the chosen generated component. -/
theorem componentLeft_orbitCount_eq_card_orbits
    (system : PermutationSystem α)
    (component : system.ComponentQuotient) :
    orbitCount (system.componentLeft component) =
      Fintype.card {orbit : OrbitQuotient system.left //
        orbitProperty system.left
          (componentOrbitPredicate system component)
          (fun _first _second hsame =>
            system.componentOrbitPredicate_iff_of_connected component
              (system.connected_of_left_sameCycle hsame)) orbit} := by
  rw [← card_orbitQuotient]
  rw [componentLeft]
  rw [Nat.card_congr (orbitRestrictionEquiv
    system.left
    (fun dart => (Quotient.mk _ dart : system.ComponentQuotient) = component)
    (system.component_left_iff component)
    (fun first second hsame =>
      system.componentOrbitPredicate_iff_of_connected component
        (system.connected_of_left_sameCycle hsame)))]
  exact Nat.card_eq_fintype_card

/-- The restricted face-orbit count is the number of full face
orbits lying in the chosen generated component. -/
theorem componentFace_orbitCount_eq_card_orbits
    (system : PermutationSystem α)
    (component : system.ComponentQuotient) :
    orbitCount
      (system.componentLeft component * system.componentRight component) =
      Fintype.card {orbit : OrbitQuotient
        (system.left * system.right) //
        orbitProperty (system.left * system.right)
          (componentOrbitPredicate system component)
          (fun _first _second hsame =>
            system.componentOrbitPredicate_iff_of_connected component
              (system.connected_of_mul_sameCycle hsame)) orbit} := by
  rw [← card_orbitQuotient]
  rw [componentLeft, componentRight, Equiv.Perm.subtypePerm_mul]
  rw [Nat.card_congr (orbitRestrictionEquiv
    (system.left * system.right)
    (fun dart => (Quotient.mk _ dart : system.ComponentQuotient) = component)
    (by
      intro dart
      change ((Quotient.mk _ (system.left (system.right dart)) :
        system.ComponentQuotient) = component) ↔
        ((Quotient.mk _ dart : system.ComponentQuotient) = component)
      rw [system.component_left_iff, system.component_right_iff])
    (fun first second hsame =>
      system.componentOrbitPredicate_iff_of_connected component
        (system.connected_of_mul_sameCycle hsame)))]
  exact Nat.card_eq_fintype_card

omit [Fintype α] [DecidableEq α] in
/-- An involution remains involutive on each generated component. -/
theorem componentRight_involutive
    (system : PermutationSystem α)
    (component : system.ComponentQuotient)
    (hpair : Function.Involutive system.right) :
    Function.Involutive (system.componentRight component) := by
  intro dart
  apply Subtype.ext
  change system.right (system.right dart.val) = dart.val
  exact hpair dart.val

/-- Euler parity holds separately on each generated component. The edge
term is the half-cardinality of the restricted pairing's support. -/
theorem componentEulerExpression_even
    (system : PermutationSystem α)
    (component : system.ComponentQuotient)
    (hpair : Function.Involutive system.right) :
    Even ((orbitCount (system.componentLeft component) : ℤ) +
      (orbitCount
        (system.componentLeft component * system.componentRight component) : ℤ) -
      ((system.componentRight component).support.card / 2 : ℕ)) := by
  have hinvolution :
      system.componentRight component *
        system.componentRight component = 1 := by
    ext dart
    simpa [Equiv.Perm.mul_apply] using
      congrArg Subtype.val
        (system.componentRight_involutive component hpair dart)
  exact eulerOrbitExpression_even
    (system.componentLeft component)
    (system.componentRight component) hinvolution

/-- If vertex rotation has even orbit count on a component, then its
face orbit count plus paired-edge count is even. -/
theorem component_even_faces_add_edges_of_even_vertices
    (system : PermutationSystem α)
    (component : system.ComponentQuotient)
    (hpair : Function.Involutive system.right)
    (hvertices : Even (orbitCount (system.componentLeft component))) :
    Even (orbitCount
      (system.componentLeft component * system.componentRight component) +
      (system.componentRight component).support.card / 2) := by
  obtain ⟨halfEuler, hEuler⟩ :=
    system.componentEulerExpression_even component hpair
  obtain ⟨halfVertices, hVertices⟩ := hvertices
  refine ⟨(orbitCount
    (system.componentLeft component * system.componentRight component) +
    (system.componentRight component).support.card / 2) / 2, ?_⟩
  omega

/-- A fixed-point-free pairing still moves every dart after restriction
to one generated component. -/
theorem componentRight_support_eq_univ
    (system : PermutationSystem α)
    (component : system.ComponentQuotient)
    (hfixed : ∀ dart, system.right dart ≠ dart) :
    (system.componentRight component).support = Finset.univ := by
  ext dart
  simp only [Finset.mem_univ, iff_true]
  rw [Equiv.Perm.mem_support]
  intro heq
  have h : system.right dart.val = dart.val := by
    simpa [componentRight, Equiv.Perm.subtypePerm_apply] using
      congrArg Subtype.val heq
  exact hfixed dart.val h

/-- With fixed-point-free pairing, the local edge term is exactly
half the number of darts in the component. -/
theorem componentRight_support_half_eq_card_half
    (system : PermutationSystem α)
    (component : system.ComponentQuotient)
    (hfixed : ∀ dart, system.right dart ≠ dart) :
    (system.componentRight component).support.card / 2 =
      Fintype.card (system.ComponentDarts component) / 2 := by
  rw [system.componentRight_support_eq_univ component hfixed]
  simp

end PermutationSystem

end
end Undec.Core.Holant.Source
