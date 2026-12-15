module

public import Undec.Core.Holant.Source.GeneratedComponents
public import Undec.Core.Holant.Source.PermutationOrbitQuotient

/-!
# Incidence maps and suppression of degree-two vertices

This finite-permutation layer describes a bipartite map on `α ⊕ β`.
An equivalence pairs each left dart with the right dart on the same
incidence edge. The rotation acts separately on the two sides. Its face
permutation alternates sides; two face steps on the left are exactly one
face step of the graph obtained by replacing each right rotation orbit of
length two with a graph edge. Orbit-count and Euler transport are separate
statements downstream.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

namespace BipartiteDegreeTwo

variable {α β : Type*}
open Permutation

/-- Pair the two darts of each bipartite incidence edge. -/
def crossPairing (incidence : α ≃ β) : Equiv.Perm (α ⊕ β) :=
  (Equiv.sumComm α β).trans
    (Equiv.sumCongr incidence.symm incidence)

@[simp] theorem crossPairing_inl (incidence : α ≃ β) (point : α) :
    crossPairing incidence (.inl point) = .inr (incidence point) :=
  rfl

@[simp] theorem crossPairing_inr (incidence : α ≃ β) (point : β) :
    crossPairing incidence (.inr point) = .inl (incidence.symm point) :=
  rfl

theorem crossPairing_involutive (incidence : α ≃ β) :
    Function.Involutive (crossPairing incidence) := by
  rintro (point | point) <;> simp

theorem crossPairing_fixedPointFree
    (incidence : α ≃ β) (point : α ⊕ β) :
    crossPairing incidence point ≠ point := by
  cases point <;> simp

/-- The bipartite rotation system before suppressing the right side. -/
def system (incidence : α ≃ β)
    (left : Equiv.Perm α) (right : Equiv.Perm β) :
    PermutationSystem (α ⊕ β) where
  left := Equiv.Perm.sumCongr left right
  right := crossPairing incidence

/-- The right-side rotation transported to left darts. When `right`
exchanges each right-row pair, this is the graph-edge involution. -/
def compressedPairing (incidence : α ≃ β)
    (right : Equiv.Perm β) : Equiv.Perm α :=
  (incidence.trans right).trans incidence.symm

@[simp] theorem compressedPairing_apply
    (incidence : α ≃ β) (right : Equiv.Perm β) (point : α) :
    compressedPairing incidence right point =
      incidence.symm (right (incidence point)) :=
  rfl

/-- The original left vertex rotation and the induced graph-edge
pairing form the compressed graph rotation system. -/
def compressedSystem (incidence : α ≃ β)
    (left : Equiv.Perm α) (right : Equiv.Perm β) :
    PermutationSystem α where
  left := left
  right := compressedPairing incidence right

@[simp] theorem faceStep_inl
    (incidence : α ≃ β)
    (left : Equiv.Perm α) (right : Equiv.Perm β)
    (point : α) :
    ((system incidence left right).left *
      (system incidence left right).right) (.inl point) =
        .inr (right (incidence point)) :=
  rfl

@[simp] theorem faceStep_inr
    (incidence : α ≃ β)
    (left : Equiv.Perm α) (right : Equiv.Perm β)
    (point : β) :
    ((system incidence left right).left *
      (system incidence left right).right) (.inr point) =
        .inl (left (incidence.symm point)) :=
  rfl

/-- Two bipartite face steps on a left dart give one face step in the
underlying graph. The direction is the same as the `MapCode` convention
`rotation ∘ pairing`. -/
theorem faceStep_twice_inl
    (incidence : α ≃ β)
    (left : Equiv.Perm α) (right : Equiv.Perm β)
    (point : α) :
    (((system incidence left right).left *
        (system incidence left right).right) ^ 2) (.inl point) =
      .inl (((compressedSystem incidence left right).left *
        (compressedSystem incidence left right).right) point) := by
  simp [pow_two, Equiv.Perm.mul_apply, system, compressedSystem,
    compressedPairing]

/-- Every even number of bipartite face steps stays on the left side
and agrees with the corresponding number of compressed face steps. -/
theorem facePow_even
    (incidence : α ≃ β)
    (left : Equiv.Perm α) (right : Equiv.Perm β)
    (point : α) (count : ℕ) :
    (((system incidence left right).left *
        (system incidence left right).right) ^ (2 * count))
        (.inl point) =
      .inl ((((compressedSystem incidence left right).left *
        (compressedSystem incidence left right).right) ^ count)
          point) := by
  induction count with
  | zero => simp
  | succ count ih =>
      have hcount : 2 * (count + 1) = 2 + 2 * count := by omega
      rw [hcount, pow_add, Equiv.Perm.mul_apply, ih]
      rw [faceStep_twice_inl, pow_succ']
      rfl

/-- An odd number of bipartite face steps lands on the right side. -/
theorem facePow_odd
    (incidence : α ≃ β)
    (left : Equiv.Perm α) (right : Equiv.Perm β)
    (point : α) (count : ℕ) :
    ∃ target : β,
      (((system incidence left right).left *
          (system incidence left right).right) ^ (2 * count + 1))
          (.inl point) = .inr target := by
  refine ⟨right (incidence
    ((((compressedSystem incidence left right).left *
      (compressedSystem incidence left right).right) ^ count) point)), ?_⟩
  rw [show 2 * count + 1 = 1 + 2 * count by omega,
    pow_add, Equiv.Perm.mul_apply,
    facePow_even, pow_one]
  rfl

/-- Two left darts are in one bipartite face precisely when they are in
one face of the compressed graph. -/
theorem sameCycle_face_inl_iff
    [Finite α] [Finite β]
    (incidence : α ≃ β)
    (left : Equiv.Perm α) (right : Equiv.Perm β)
    (first second : α) :
    ((system incidence left right).left *
      (system incidence left right).right).SameCycle
        (.inl first) (.inl second) ↔
      ((compressedSystem incidence left right).left *
        (compressedSystem incidence left right).right).SameCycle
          first second := by
  constructor
  · intro hsame
    obtain ⟨count, hcount⟩ := hsame.exists_nat_pow_eq
    by_cases heven : count % 2 = 0
    · have hsplit : count = 2 * (count / 2) := by omega
      rw [hsplit, facePow_even] at hcount
      refine ⟨((count / 2 : ℕ) : ℤ), ?_⟩
      simpa only [zpow_natCast] using Sum.inl.inj hcount
    · have hsplit : count = 2 * (count / 2) + 1 := by omega
      obtain ⟨target, htarget⟩ :=
        facePow_odd incidence left right first (count / 2)
      rw [hsplit, htarget] at hcount
      cases hcount
  · intro hsame
    obtain ⟨count, hcount⟩ := hsame.exists_nat_pow_eq
    refine ⟨((2 * count : ℕ) : ℤ), ?_⟩
    rw [zpow_natCast, facePow_even]
    exact congrArg Sum.inl hcount

/-- Each bipartite face has exactly one orbit of left darts. -/
noncomputable def faceOrbitEquiv
    [Finite α] [Finite β]
    (incidence : α ≃ β)
    (left : Equiv.Perm α) (right : Equiv.Perm β) :
    OrbitQuotient
        ((compressedSystem incidence left right).left *
          (compressedSystem incidence left right).right) ≃
      OrbitQuotient
        ((system incidence left right).left *
          (system incidence left right).right) := by
  let map :
      OrbitQuotient
          ((compressedSystem incidence left right).left *
            (compressedSystem incidence left right).right) →
        OrbitQuotient
          ((system incidence left right).left *
            (system incidence left right).right) :=
    Quotient.lift
      (fun point => ⟦Sum.inl point⟧)
      (by
        intro first second hsame
        exact Quotient.sound
          ((sameCycle_face_inl_iff
            incidence left right first second).mpr hsame))
  refine Equiv.ofBijective map ⟨?_, ?_⟩
  · intro first second hequal
    revert hequal
    refine Quotient.inductionOn₂ first second ?_
    intro a b hequal
    change (⟦Sum.inl a⟧ :
      OrbitQuotient
        ((system incidence left right).left *
          (system incidence left right).right)) =
      ⟦Sum.inl b⟧ at hequal
    apply Quotient.sound
    apply (sameCycle_face_inl_iff incidence left right a b).mp
    exact Quotient.exact hequal
  · intro target
    refine Quotient.inductionOn target ?_
    intro point
    cases point with
    | inl point =>
        exact ⟨⟦point⟧, rfl⟩
    | inr point =>
        refine ⟨⟦left (incidence.symm point)⟧, ?_⟩
        change
          (⟦Sum.inl (left (incidence.symm point))⟧ :
            OrbitQuotient
              ((system incidence left right).left *
                (system incidence left right).right)) =
            ⟦Sum.inr point⟧
        apply Quotient.sound
        symm
        refine ⟨1, ?_⟩
        simp only [zpow_one]
        exact faceStep_inr incidence left right point

/-- Suppression preserves the number of face orbits. -/
theorem faceOrbitCount_eq
    [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    (incidence : α ≃ β)
    (left : Equiv.Perm α) (right : Equiv.Perm β) :
    orbitCount
        ((system incidence left right).left *
          (system incidence left right).right) =
      orbitCount
        ((compressedSystem incidence left right).left *
          (compressedSystem incidence left right).right) := by
  rw [← card_orbitQuotient, ← card_orbitQuotient]
  exact (Nat.card_congr
    (faceOrbitEquiv incidence left right)).symm

/-- Forget which side of an incidence edge a dart lies on. -/
def project (incidence : α ≃ β) : α ⊕ β → α
  | .inl point => point
  | .inr point => incidence.symm point

/-- Every elementary move of the subdivided map projects to a path in
the compressed graph. Crossing an incidence edge projects to a reflexive
step. -/
theorem project_step
    (incidence : α ≃ β)
    (left : Equiv.Perm α) (right : Equiv.Perm β)
    (first second : α ⊕ β)
    (hstep : (system incidence left right).Step first second) :
    (compressedSystem incidence left right).Connected
      (project incidence first) (project incidence second) := by
  rcases hstep with hrotation | hcross
  · cases first with
    | inl first =>
        have hsecond : second = .inl (left first) := hrotation.symm
        subst second
        exact Relation.EqvGen.rel _ _ (Or.inl rfl)
    | inr first =>
        have hsecond : second = .inr (right first) := hrotation.symm
        subst second
        change (compressedSystem incidence left right).Connected
          (incidence.symm first) (incidence.symm (right first))
        exact Relation.EqvGen.rel _ _
          (Or.inr (by simp [Permutation.OrbitStep,
            compressedSystem, compressedPairing]))
  · cases first with
    | inl first =>
        have hsecond : second = .inr (incidence first) := hcross.symm
        subst second
        change (compressedSystem incidence left right).Connected
          first (incidence.symm (incidence first))
        simpa using
          (Relation.EqvGen.refl first :
            (compressedSystem incidence left right).Connected first first)
    | inr first =>
        have hsecond : second = .inl (incidence.symm first) := hcross.symm
        subst second
        exact Relation.EqvGen.refl _

/-- Project a path in the bipartite map to a path in the underlying
graph. -/
theorem project_connected
    (incidence : α ≃ β)
    (left : Equiv.Perm α) (right : Equiv.Perm β)
    {first second : α ⊕ β}
    (hconnected :
      (system incidence left right).Connected first second) :
    (compressedSystem incidence left right).Connected
      (project incidence first) (project incidence second) :=
  Permutation.eqvGen_map_of_rel (project incidence)
    (project_step incidence left right) hconnected

/-- A compressed graph-edge step is the three-step walk across an
incidence edge, around the right degree-two vertex, and back. -/
theorem embed_step
    (incidence : α ≃ β)
    (left : Equiv.Perm α) (right : Equiv.Perm β)
    (first second : α)
    (hstep : (compressedSystem incidence left right).Step first second) :
    (system incidence left right).Connected
      (.inl first) (.inl second) := by
  rcases hstep with hrotation | hpair
  · exact Relation.EqvGen.rel _ _
      (Or.inl (by
        change (Sum.inl (left first) : α ⊕ β) = .inl second
        exact congrArg Sum.inl hrotation))
  · have hsecond : second = incidence.symm (right (incidence first)) :=
      hpair.symm
    subst second
    apply Relation.EqvGen.trans _ (.inr (incidence first)) _
    · exact Relation.EqvGen.rel _ _ (Or.inr rfl)
    apply Relation.EqvGen.trans _ (.inr (right (incidence first))) _
    · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
    · exact Relation.EqvGen.rel _ _ (Or.inr rfl)

/-- Embed a path of the compressed graph into the bipartite
subdivision. -/
theorem embed_connected
    (incidence : α ≃ β)
    (left : Equiv.Perm α) (right : Equiv.Perm β)
    {first second : α}
    (hconnected :
      (compressedSystem incidence left right).Connected first second) :
    (system incidence left right).Connected
      (.inl first) (.inl second) :=
  Permutation.eqvGen_map_of_rel Sum.inl
    (embed_step incidence left right) hconnected

/-- Connectivity of left darts is unchanged by subdividing every graph
edge once. -/
theorem connected_inl_iff
    (incidence : α ≃ β)
    (left : Equiv.Perm α) (right : Equiv.Perm β)
    (first second : α) :
    (system incidence left right).Connected
        (.inl first) (.inl second) ↔
      (compressedSystem incidence left right).Connected
        first second := by
  constructor
  · exact project_connected incidence left right
  · exact embed_connected incidence left right

/-- Suppression preserves the component quotient, including components
formed by loops and parallel edges. -/
noncomputable def componentQuotientEquiv
    (incidence : α ≃ β)
    (left : Equiv.Perm α) (right : Equiv.Perm β) :
    (compressedSystem incidence left right).ComponentQuotient ≃
      (system incidence left right).ComponentQuotient := by
  let map :
      (compressedSystem incidence left right).ComponentQuotient →
        (system incidence left right).ComponentQuotient :=
    Quotient.lift
      (fun point => ⟦Sum.inl point⟧)
      (by
        intro first second hconnected
        exact Quotient.sound
          (embed_connected incidence left right hconnected))
  refine Equiv.ofBijective map ⟨?_, ?_⟩
  · intro first second hequal
    revert hequal
    refine Quotient.inductionOn₂ first second ?_
    intro a b hequal
    change (⟦Sum.inl a⟧ :
      (system incidence left right).ComponentQuotient) =
      ⟦Sum.inl b⟧ at hequal
    apply Quotient.sound
    exact project_connected incidence left right
      (Quotient.exact hequal)
  · intro target
    refine Quotient.inductionOn target ?_
    intro point
    cases point with
    | inl point => exact ⟨⟦point⟧, rfl⟩
    | inr point =>
        refine ⟨⟦incidence.symm point⟧, ?_⟩
        change
          (⟦Sum.inl (incidence.symm point)⟧ :
            (system incidence left right).ComponentQuotient) =
          ⟦Sum.inr point⟧
        apply Quotient.sound
        apply Relation.EqvGen.symm
        exact Relation.EqvGen.rel _ _ (Or.inr rfl)

/-- Subdivision preserves the number of edge-containing components. -/
theorem componentCount_eq
    (incidence : α ≃ β)
    (left : Equiv.Perm α) (right : Equiv.Perm β) :
    (system incidence left right).componentCount =
      (compressedSystem incidence left right).componentCount :=
  (Nat.card_congr
    (componentQuotientEquiv incidence left right)).symm

end BipartiteDegreeTwo
end Undec.Core.Holant.Source
