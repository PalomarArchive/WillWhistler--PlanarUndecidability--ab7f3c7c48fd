module

public import Undec.Core.Holant.Source.MapPermutations
public import Undec.Core.Holant.Source.PermutationOrbitQuotient

/-!
# Isomorphisms of finite combinatorial maps

A map isomorphism is an explicit dart equivalence intertwining vertex
rotation and edge pairing.  This module proves transport of well-formedness
and invariance of the executable vertex, edge, face, and Euler counts.

Connectivity and component transport are intentionally separate currencies
in `MapIsomorphismComponents` and `MapComponentQuotient`.  Consequently
this module itself states no genus or planarity invariance theorem.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.MapCode

/-- An explicit isomorphism between two finite combinatorial-map tables. -/
structure Isomorphism (first second : MapCode) where
  /-- Bijection between the dart types. -/
  dartEquiv :
    Fin first.dartCount ≃ Fin second.dartCount
  /-- The dart bijection intertwines vertex rotation. -/
  rotation_commutes :
    ∀ dart,
      dartEquiv (first.rotation dart) =
        second.rotation (dartEquiv dart)
  /-- The dart bijection intertwines edge pairing. -/
  pairing_commutes :
    ∀ dart,
      dartEquiv (first.pairing dart) =
        second.pairing (dartEquiv dart)

namespace Isomorphism

/-- Identity map isomorphism. -/
def refl (code : MapCode) :
    Isomorphism code code where
  dartEquiv := Equiv.refl _
  rotation_commutes := by
    intro dart
    rfl
  pairing_commutes := by
    intro dart
    rfl

/-- Reverse a map isomorphism. -/
def symm {first second : MapCode}
    (isomorphism : Isomorphism first second) :
    Isomorphism second first where
  dartEquiv := isomorphism.dartEquiv.symm
  rotation_commutes := by
    intro dart
    apply isomorphism.dartEquiv.injective
    simpa using
      (isomorphism.rotation_commutes
        (isomorphism.dartEquiv.symm dart)).symm
  pairing_commutes := by
    intro dart
    apply isomorphism.dartEquiv.injective
    simpa using
      (isomorphism.pairing_commutes
        (isomorphism.dartEquiv.symm dart)).symm

/-- Compose map isomorphisms. -/
def trans {first second third : MapCode}
    (left : Isomorphism first second)
    (right : Isomorphism second third) :
    Isomorphism first third where
  dartEquiv :=
    left.dartEquiv.trans right.dartEquiv
  rotation_commutes := by
    intro dart
    change
      right.dartEquiv
          (left.dartEquiv
            (first.rotation dart)) =
        third.rotation
          (right.dartEquiv
            (left.dartEquiv dart))
    rw [left.rotation_commutes,
      right.rotation_commutes]
  pairing_commutes := by
    intro dart
    change
      right.dartEquiv
          (left.dartEquiv
            (first.pairing dart)) =
        third.pairing
          (right.dartEquiv
            (left.dartEquiv dart))
    rw [left.pairing_commutes,
      right.pairing_commutes]

/-- Isomorphic map codes have the same number of darts. -/
theorem dartCount_eq {first second : MapCode}
    (isomorphism : Isomorphism first second) :
    first.dartCount = second.dartCount := by
  have hcard :=
    Fintype.card_congr isomorphism.dartEquiv
  simpa using hcard

/-- A map isomorphism also intertwines face rotation. -/
theorem faceRotation_commutes
    {first second : MapCode}
    (isomorphism : Isomorphism first second)
    (dart : Fin first.dartCount) :
    isomorphism.dartEquiv
        (first.faceRotation dart) =
      second.faceRotation
        (isomorphism.dartEquiv dart) := by
  unfold faceRotation
  calc
    isomorphism.dartEquiv
        (first.rotation
          (first.pairing dart)) =
        second.rotation
          (isomorphism.dartEquiv
            (first.pairing dart)) :=
      isomorphism.rotation_commutes
        (first.pairing dart)
    _ = second.rotation
          (second.pairing
            (isomorphism.dartEquiv dart)) := by
      rw [isomorphism.pairing_commutes]

/-- Well-formedness transports forward across a map isomorphism. -/
theorem wellFormed
    {first second : MapCode}
    (isomorphism : Isomorphism first second)
    (hfirst : first.WellFormed) :
    second.WellFormed := by
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro left right hequal
      have hrotation :
          first.rotation
              (isomorphism.dartEquiv.symm left) =
            first.rotation
              (isomorphism.dartEquiv.symm right) := by
        calc
          first.rotation
              (isomorphism.dartEquiv.symm left) =
              isomorphism.dartEquiv.symm
                (second.rotation left) :=
            (isomorphism.symm.rotation_commutes
              left).symm
          _ = isomorphism.dartEquiv.symm
                (second.rotation right) :=
            congrArg isomorphism.dartEquiv.symm
              hequal
          _ = first.rotation
                (isomorphism.dartEquiv.symm right) :=
            isomorphism.symm.rotation_commutes
              right
      have hinverse :
          isomorphism.dartEquiv.symm left =
            isomorphism.dartEquiv.symm right :=
        hfirst.1.1 hrotation
      exact
        isomorphism.dartEquiv.symm.injective
          hinverse
    · intro target
      obtain ⟨source, hsource⟩ :=
        hfirst.1.2
          (isomorphism.dartEquiv.symm target)
      refine
        ⟨isomorphism.dartEquiv source, ?_⟩
      rw [← isomorphism.rotation_commutes,
        hsource, Equiv.apply_symm_apply]
  · intro dart
    let source :=
      isomorphism.dartEquiv.symm dart
    calc
      second.pairing
          (second.pairing dart) =
          second.pairing
            (second.pairing
              (isomorphism.dartEquiv source)) := by
        simp [source]
      _ = second.pairing
            (isomorphism.dartEquiv
              (first.pairing source)) := by
        rw [isomorphism.pairing_commutes]
      _ = isomorphism.dartEquiv
            (first.pairing
              (first.pairing source)) := by
        exact
          (isomorphism.pairing_commutes
            (first.pairing source)).symm
      _ = isomorphism.dartEquiv source := by
        rw [hfirst.2.1 source]
      _ = dart := by
        simp [source]
  · intro dart hfixed
    let source :=
      isomorphism.dartEquiv.symm dart
    apply hfirst.2.2 source
    apply isomorphism.dartEquiv.injective
    calc
      isomorphism.dartEquiv
          (first.pairing source) =
          second.pairing
            (isomorphism.dartEquiv source) :=
        isomorphism.pairing_commutes source
      _ = second.pairing dart := by
        simp [source]
      _ = dart := hfixed
      _ = isomorphism.dartEquiv source := by
        simp [source]

/-- Map well-formedness is invariant under isomorphism. -/
theorem wellFormed_iff
    {first second : MapCode}
    (isomorphism : Isomorphism first second) :
    first.WellFormed ↔ second.WellFormed :=
  ⟨isomorphism.wellFormed,
    isomorphism.symm.wellFormed⟩

/-- Isomorphic well-formed maps have equal executable vertex counts. -/
theorem vertexCount_eq
    {first second : MapCode}
    (isomorphism : Isomorphism first second)
    (hfirst : first.WellFormed)
    (hsecond : second.WellFormed) :
    first.vertexCount = second.vertexCount := by
  rw [first.vertexCount_eq_orbitCount hfirst,
    second.vertexCount_eq_orbitCount hsecond]
  apply
    Permutation.orbitCount_conj_equiv
      isomorphism.dartEquiv
  intro dart
  simpa using
    isomorphism.rotation_commutes dart

/-- Isomorphic well-formed maps have equal executable face counts. -/
theorem faceCount_eq
    {first second : MapCode}
    (isomorphism : Isomorphism first second)
    (hfirst : first.WellFormed)
    (hsecond : second.WellFormed) :
    first.faceCount = second.faceCount := by
  rw [first.faceCount_eq_orbitCount hfirst,
    second.faceCount_eq_orbitCount hsecond]
  apply
    Permutation.orbitCount_conj_equiv
      isomorphism.dartEquiv
  intro dart
  simpa using
    isomorphism.faceRotation_commutes dart

/-- Isomorphic maps have equal edge counts. -/
theorem edgeCount_eq
    {first second : MapCode}
    (isomorphism : Isomorphism first second) :
    first.edgeCount = second.edgeCount := by
  unfold edgeCount
  rw [isomorphism.dartCount_eq]

/-- Isomorphic well-formed maps have equal Euler characteristic. -/
theorem eulerCharacteristic_eq
    {first second : MapCode}
    (isomorphism : Isomorphism first second)
    (hfirst : first.WellFormed)
    (hsecond : second.WellFormed) :
    first.eulerCharacteristic =
      second.eulerCharacteristic := by
  unfold eulerCharacteristic
  rw [isomorphism.vertexCount_eq hfirst hsecond,
    isomorphism.faceCount_eq hfirst hsecond,
    isomorphism.edgeCount_eq]

end Isomorphism

end Undec.Core.Holant.Source.MapCode
