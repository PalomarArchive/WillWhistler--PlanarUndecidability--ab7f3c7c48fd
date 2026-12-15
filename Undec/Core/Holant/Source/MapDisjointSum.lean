module

public import Undec.Core.Holant.Source.MapVertexCornerJoin
public import Undec.Core.Holant.Source.GeneratedComponentSum
public import Undec.Core.Holant.Source.PairingParity

/-!
# Numbered disjoint sum of two closed combinatorial maps

The left map occupies the first dart interval and the right map the
second. Both rotation and edge pairing act independently. This is the
raw state before a cross-component vertex join attaches a local cell
to an ambient map.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

namespace MapCode

def sumAction {n m : ℕ}
    (left : Fin n → Fin n) (right : Fin m → Fin m) :
    Fin (n + m) → Fin (n + m) :=
  fun dart => finSumFinEquiv <|
    (finSumFinEquiv.symm dart).elim
      (fun old => Sum.inl (left old))
      (fun old => Sum.inr (right old))

/-- Literal table-level disjoint union on `n + m` numbered darts. -/
def disjointSum (left right : MapCode) : MapCode where
  dartCount := left.dartCount + right.dartCount
  rotation := sumAction left.rotation right.rotation
  pairing := sumAction left.pairing right.pairing

def sumEquiv {n m : ℕ}
    (left : Equiv.Perm (Fin n)) (right : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (n + m)) where
  toFun := sumAction left right
  invFun := sumAction left.symm right.symm
  left_inv dart := by
    obtain ⟨point, rfl⟩ := finSumFinEquiv.surjective dart
    cases point <;> simp [sumAction]
  right_inv dart := by
    obtain ⟨point, rfl⟩ := finSumFinEquiv.surjective dart
    cases point <;> simp [sumAction]

@[simp] theorem sumEquiv_apply_left {n m : ℕ}
    (left : Equiv.Perm (Fin n)) (right : Equiv.Perm (Fin m))
    (dart : Fin n) :
    sumEquiv left right (finSumFinEquiv (Sum.inl dart)) =
      finSumFinEquiv (Sum.inl (left dart)) := by
  change sumAction left right (finSumFinEquiv (Sum.inl dart)) = _
  simp [sumAction]

@[simp] theorem sumEquiv_apply_right {n m : ℕ}
    (left : Equiv.Perm (Fin n)) (right : Equiv.Perm (Fin m))
    (dart : Fin m) :
    sumEquiv left right (finSumFinEquiv (Sum.inr dart)) =
      finSumFinEquiv (Sum.inr (right dart)) := by
  change sumAction left right (finSumFinEquiv (Sum.inr dart)) = _
  simp [sumAction]

@[simp] theorem disjointSum_rotation_left
    (left right : MapCode) (dart : Fin left.dartCount) :
    (left.disjointSum right).rotation
        (finSumFinEquiv (Sum.inl dart)) =
      finSumFinEquiv (Sum.inl (left.rotation dart)) := by
  simp [disjointSum, sumAction]

@[simp] theorem disjointSum_rotation_right
    (left right : MapCode) (dart : Fin right.dartCount) :
    (left.disjointSum right).rotation
        (finSumFinEquiv (Sum.inr dart)) =
      finSumFinEquiv (Sum.inr (right.rotation dart)) := by
  simp [disjointSum, sumAction]

@[simp] theorem disjointSum_pairing_left
    (left right : MapCode) (dart : Fin left.dartCount) :
    (left.disjointSum right).pairing
        (finSumFinEquiv (Sum.inl dart)) =
      finSumFinEquiv (Sum.inl (left.pairing dart)) := by
  simp [disjointSum, sumAction]

@[simp] theorem disjointSum_pairing_right
    (left right : MapCode) (dart : Fin right.dartCount) :
    (left.disjointSum right).pairing
        (finSumFinEquiv (Sum.inr dart)) =
      finSumFinEquiv (Sum.inr (right.pairing dart)) := by
  simp [disjointSum, sumAction]

/-- Both well-formed input maps yield a well-formed disjoint sum. -/
theorem disjointSum_wellFormed
    (left right : MapCode)
    (hleft : left.WellFormed) (hright : right.WellFormed) :
    (left.disjointSum right).WellFormed := by
  have hrotation : Function.Bijective
      (left.disjointSum right).rotation := by
    have h : (left.disjointSum right).rotation =
        sumEquiv (left.rotationPermutation hleft)
          (right.rotationPermutation hright) := by
      funext dart
      rfl
    rw [h]
    exact (sumEquiv (left.rotationPermutation hleft)
      (right.rotationPermutation hright)).bijective
  refine ⟨hrotation, ?_, ?_⟩
  · intro dart
    obtain ⟨old | old, hpoint⟩ :=
      finSumFinEquiv.surjective dart
    · subst dart
      simpa [disjointSum, sumAction] using hleft.2.1 old
    · subst dart
      simpa [disjointSum, sumAction] using hright.2.1 old
  · intro dart hfixed
    obtain ⟨old | old, hpoint⟩ :=
      finSumFinEquiv.surjective dart
    · subst dart
      have h := congrArg finSumFinEquiv.symm hfixed
      simp only [disjointSum_pairing_left,
        Equiv.symm_apply_apply] at h
      exact hleft.2.2 old (Sum.inl.inj h)
    · subst dart
      have h := congrArg finSumFinEquiv.symm hfixed
      simp only [disjointSum_pairing_right,
        Equiv.symm_apply_apply] at h
      exact hright.2.2 old (Sum.inr.inj h)

@[simp] theorem disjointSum_rotationPermutation_left
    (left right : MapCode)
    (hleft : left.WellFormed) (hright : right.WellFormed)
    (dart : Fin left.dartCount) :
    (left.disjointSum right).rotationPermutation
        (left.disjointSum_wellFormed right hleft hright)
        (finSumFinEquiv (Sum.inl dart)) =
      finSumFinEquiv (Sum.inl (left.rotation dart)) := by
  exact (rotationPermutation_apply (left.disjointSum right)
    (left.disjointSum_wellFormed right hleft hright)
    (finSumFinEquiv (Sum.inl dart))).trans
      (left.disjointSum_rotation_left right dart)

@[simp] theorem disjointSum_rotationPermutation_right
    (left right : MapCode)
    (hleft : left.WellFormed) (hright : right.WellFormed)
    (dart : Fin right.dartCount) :
    (left.disjointSum right).rotationPermutation
        (left.disjointSum_wellFormed right hleft hright)
        (finSumFinEquiv (Sum.inr dart)) =
      finSumFinEquiv (Sum.inr (right.rotation dart)) := by
  exact (rotationPermutation_apply (left.disjointSum right)
    (left.disjointSum_wellFormed right hleft hright)
    (finSumFinEquiv (Sum.inr dart))).trans
      (left.disjointSum_rotation_right right dart)

@[simp] theorem disjointSum_pairingPermutation_left
    (left right : MapCode)
    (hleft : left.WellFormed) (hright : right.WellFormed)
    (dart : Fin left.dartCount) :
    (left.disjointSum right).pairingPermutation
        (left.disjointSum_wellFormed right hleft hright)
        (finSumFinEquiv (Sum.inl dart)) =
      finSumFinEquiv (Sum.inl (left.pairing dart)) := by
  exact (pairingPermutation_apply (left.disjointSum right)
    (left.disjointSum_wellFormed right hleft hright)
    (finSumFinEquiv (Sum.inl dart))).trans
      (left.disjointSum_pairing_left right dart)

@[simp] theorem disjointSum_pairingPermutation_right
    (left right : MapCode)
    (hleft : left.WellFormed) (hright : right.WellFormed)
    (dart : Fin right.dartCount) :
    (left.disjointSum right).pairingPermutation
        (left.disjointSum_wellFormed right hleft hright)
        (finSumFinEquiv (Sum.inr dart)) =
      finSumFinEquiv (Sum.inr (right.pairing dart)) := by
  exact (pairingPermutation_apply (left.disjointSum right)
    (left.disjointSum_wellFormed right hleft hright)
    (finSumFinEquiv (Sum.inr dart))).trans
      (left.disjointSum_pairing_right right dart)

/-- The proof-side rotation is the transported disjoint sum of the two
old rotations. -/
theorem disjointSum_rotationPermutation
    (left right : MapCode)
    (hleft : left.WellFormed) (hright : right.WellFormed) :
    (left.disjointSum right).rotationPermutation
        (left.disjointSum_wellFormed right hleft hright) =
      sumEquiv (left.rotationPermutation hleft)
        (right.rotationPermutation hright) := by
  ext dart
  rfl

/-- The face permutation likewise acts independently on the two
tagged dart intervals. -/
theorem disjointSum_facePermutation
    (left right : MapCode)
    (hleft : left.WellFormed) (hright : right.WellFormed) :
    (left.disjointSum right).facePermutation
        (left.disjointSum_wellFormed right hleft hright) =
      sumEquiv (left.facePermutation hleft)
        (right.facePermutation hright) := by
  apply Equiv.ext
  intro dart
  obtain ⟨point, rfl⟩ := finSumFinEquiv.surjective dart
  cases point with
  | inl old =>
      have hface :
          ((left.disjointSum right).facePermutation
            (left.disjointSum_wellFormed right hleft hright))
              (finSumFinEquiv (Sum.inl old)) =
            finSumFinEquiv
              (Sum.inl (left.faceRotation old)) := by
        change (left.disjointSum right).faceRotation
          (finSumFinEquiv (Sum.inl old)) =
            finSumFinEquiv (Sum.inl (left.faceRotation old))
        simp [MapCode.faceRotation, disjointSum, sumAction]
      rw [hface]
      change finSumFinEquiv (Sum.inl (left.faceRotation old)) =
        sumAction (left.facePermutation hleft)
          (right.facePermutation hright)
          (finSumFinEquiv (Sum.inl old))
      simp [sumAction]
  | inr old =>
      have hface :
          ((left.disjointSum right).facePermutation
            (left.disjointSum_wellFormed right hleft hright))
              (finSumFinEquiv (Sum.inr old)) =
            finSumFinEquiv
              (Sum.inr (right.faceRotation old)) := by
        change (left.disjointSum right).faceRotation
          (finSumFinEquiv (Sum.inr old)) =
            finSumFinEquiv (Sum.inr (right.faceRotation old))
        simp [MapCode.faceRotation, disjointSum, sumAction]
      rw [hface]
      change finSumFinEquiv (Sum.inr (right.faceRotation old)) =
        sumAction (left.facePermutation hleft)
          (right.facePermutation hright)
          (finSumFinEquiv (Sum.inr old))
      simp [sumAction]

@[simp] theorem disjointSum_facePermutation_left
    (left right : MapCode)
    (hleft : left.WellFormed) (hright : right.WellFormed)
    (dart : Fin left.dartCount) :
    (left.disjointSum right).facePermutation
        (left.disjointSum_wellFormed right hleft hright)
        (finSumFinEquiv (Sum.inl dart)) =
      finSumFinEquiv
        (Sum.inl (left.facePermutation hleft dart)) := by
  rw [left.disjointSum_facePermutation right hleft hright]
  exact sumEquiv_apply_left _ _ dart

@[simp] theorem disjointSum_facePermutation_right
    (left right : MapCode)
    (hleft : left.WellFormed) (hright : right.WellFormed)
    (dart : Fin right.dartCount) :
    (left.disjointSum right).facePermutation
        (left.disjointSum_wellFormed right hleft hright)
        (finSumFinEquiv (Sum.inr dart)) =
      finSumFinEquiv
        (Sum.inr (right.facePermutation hright dart)) := by
  rw [left.disjointSum_facePermutation right hleft hright]
  exact sumEquiv_apply_right _ _ dart

theorem disjointSum_vertexCount
    (left right : MapCode)
    (hleft : left.WellFormed) (hright : right.WellFormed) :
    (left.disjointSum right).vertexCount =
      left.vertexCount + right.vertexCount := by
  rw [(left.disjointSum right).vertexCount_eq_orbitCount
    (left.disjointSum_wellFormed right hleft hright),
    left.vertexCount_eq_orbitCount hleft,
    right.vertexCount_eq_orbitCount hright,
    left.disjointSum_rotationPermutation right hleft hright]
  calc
    Permutation.orbitCount
        (sumEquiv (left.rotationPermutation hleft)
          (right.rotationPermutation hright)) =
      Permutation.orbitCount
        (Equiv.Perm.sumCongr
          (left.rotationPermutation hleft)
          (right.rotationPermutation hright)) := by
      symm
      apply Permutation.orbitCount_conj_equiv finSumFinEquiv
      intro point
      cases point <;> simp [sumEquiv, sumAction]
    _ = _ := Permutation.orbitCount_sumCongr _ _

theorem disjointSum_faceCount
    (left right : MapCode)
    (hleft : left.WellFormed) (hright : right.WellFormed) :
    (left.disjointSum right).faceCount =
      left.faceCount + right.faceCount := by
  rw [(left.disjointSum right).faceCount_eq_orbitCount
    (left.disjointSum_wellFormed right hleft hright),
    left.faceCount_eq_orbitCount hleft,
    right.faceCount_eq_orbitCount hright,
    left.disjointSum_facePermutation right hleft hright]
  calc
    Permutation.orbitCount
        (sumEquiv (left.facePermutation hleft)
          (right.facePermutation hright)) =
      Permutation.orbitCount
        (Equiv.Perm.sumCongr
          (left.facePermutation hleft)
          (right.facePermutation hright)) := by
      symm
      apply Permutation.orbitCount_conj_equiv finSumFinEquiv
      intro point
      cases point <;> simp [sumEquiv, sumAction]
    _ = _ := Permutation.orbitCount_sumCongr _ _

theorem disjointSum_edgeCount
    (left right : MapCode)
    (hleft : left.WellFormed) (hright : right.WellFormed) :
    (left.disjointSum right).edgeCount =
      left.edgeCount + right.edgeCount := by
  rcases left.dartCount_even hleft with ⟨n, hn⟩
  rcases right.dartCount_even hright with ⟨m, hm⟩
  change (left.dartCount + right.dartCount) / 2 =
    left.dartCount / 2 + right.dartCount / 2
  omega

theorem disjointSum_eulerCharacteristic
    (left right : MapCode)
    (hleft : left.WellFormed) (hright : right.WellFormed) :
    (left.disjointSum right).eulerCharacteristic =
      left.eulerCharacteristic + right.eulerCharacteristic := by
  simp only [eulerCharacteristic,
    left.disjointSum_vertexCount right hleft hright,
    left.disjointSum_faceCount right hleft hright,
    left.disjointSum_edgeCount right hleft hright]
  omega

end MapCode

end Undec.Core.Holant.Source
