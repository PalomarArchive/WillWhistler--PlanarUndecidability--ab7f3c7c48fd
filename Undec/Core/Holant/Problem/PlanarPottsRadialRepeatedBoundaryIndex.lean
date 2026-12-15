module

public import Undec.Core.Holant.Problem.PlanarPottsRadialRepeatedBoundaryFirstReturn
public import Undec.Core.Holant.Problem.PlanarPottsRadialBoundaryPermutationK1
public import Mathlib.Tactic

/-!
# Flat indices for repeated radial boundary ports

The recursive disjoint-sum carrier is identified with a tile number and
a four-side boundary port. This numbering agrees with the repeated
tile map's consecutive numeric dart intervals.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

/-- Append one tile's boundary ports after the first `count` tile
blocks. -/
def radialAppendBoundaryEquiv
    (count : ℕ) {P : Type*} :
    ((Fin count × P) ⊕ P) ≃ (Fin (count + 1) × P) where
  toFun
    | .inl (index, port) => (Fin.castSucc index, port)
    | .inr port => (Fin.last count, port)
  invFun point :=
    if h : point.1.val < count then
      .inl (⟨point.1.val, h⟩, point.2)
    else .inr point.2
  left_inv := by
    intro point
    cases point with
    | inl pair =>
        rcases pair with ⟨index, port⟩
        simp [Fin.castSucc]
    | inr port =>
        simp
  right_inv := by
    rintro ⟨index, port⟩
    by_cases h : index.val < count
    · simp [h, Fin.castSucc]
    · have heq : index = Fin.last count := by
        apply Fin.ext
        simp only [Fin.val_last]
        omega
      simp [heq]

/-- Flatten the recursive boundary-port carrier in tile order. -/
def radialRepeatedBoundaryIndexEquiv
    (k : ℕ) :
    (count : ℕ) →
      RadialRepeatedBoundaryPort k count ≃
        (Fin count × RadialBoundaryPort k)
  | 0 => by
      change Empty ≃ (Fin 0 × RadialBoundaryPort k)
      exact Equiv.equivOfIsEmpty _ _
  | count + 1 =>
      (Equiv.sumCongr
        (radialRepeatedBoundaryIndexEquiv k count)
        (Equiv.refl _)).trans
      (radialAppendBoundaryEquiv count)

@[simp] theorem radialRepeatedBoundaryIndexEquiv_inl
    (k count : ℕ)
    (port : RadialRepeatedBoundaryPort k count) :
    radialRepeatedBoundaryIndexEquiv k (count + 1) (Sum.inl port) =
      (Fin.castSucc (radialRepeatedBoundaryIndexEquiv k count port).1,
        (radialRepeatedBoundaryIndexEquiv k count port).2) := rfl

@[simp] theorem radialRepeatedBoundaryIndexEquiv_inr
    (k count : ℕ) (port : RadialBoundaryPort k) :
    radialRepeatedBoundaryIndexEquiv k (count + 1) (Sum.inr port) =
      (Fin.last count, port) := rfl

instance radialRepeatedBoundaryPortDecidableEq
    (k : ℕ) : (count : ℕ) →
      DecidableEq (RadialRepeatedBoundaryPort k count)
  | 0 => inferInstanceAs (DecidableEq Empty)
  | count + 1 => by
      letI := radialRepeatedBoundaryPortDecidableEq k count
      change DecidableEq
        (RadialRepeatedBoundaryPort k count ⊕ RadialBoundaryPort k)
      infer_instance

instance radialRepeatedBoundaryPortFintype
    (k : ℕ) : (count : ℕ) →
      Fintype (RadialRepeatedBoundaryPort k count)
  | 0 => inferInstanceAs (Fintype Empty)
  | count + 1 => by
      letI := radialRepeatedBoundaryPortFintype k count
      change Fintype
        (RadialRepeatedBoundaryPort k count ⊕ RadialBoundaryPort k)
      infer_instance

/-- Flattening intertwines the recursive tile successors with the
uniform cyclic successor in each numbered tile. -/
theorem radialRepeatedBoundaryIndexEquiv_next
    (k : ℕ) (hk : 0 < k) (count : ℕ)
    (point : RadialRepeatedBoundaryPort k count) :
    radialRepeatedBoundaryIndexEquiv k count
        (radialRepeatedBoundaryNext k hk count point) =
      (Equiv.prodCongr (1 : Equiv.Perm (Fin count))
        (radialBoundaryNext k))
        (radialRepeatedBoundaryIndexEquiv k count point) := by
  induction count with
  | zero => exact point.elim
  | succ count ih =>
      cases point with
      | inl port =>
          change (Fin.castSucc
              (radialRepeatedBoundaryIndexEquiv k count
                (radialRepeatedBoundaryNext k hk count port)).1,
              (radialRepeatedBoundaryIndexEquiv k count
                (radialRepeatedBoundaryNext k hk count port)).2) =
            (Fin.castSucc (radialRepeatedBoundaryIndexEquiv k count port).1,
              radialBoundaryNext k
                (radialRepeatedBoundaryIndexEquiv k count port).2)
          have h := ih port
          change radialRepeatedBoundaryIndexEquiv k count
              (radialRepeatedBoundaryNext k hk count port) =
            ((radialRepeatedBoundaryIndexEquiv k count port).1,
              radialBoundaryNext k
                (radialRepeatedBoundaryIndexEquiv k count port).2) at h
          exact congrArg (fun indexed : Fin count × RadialBoundaryPort k =>
            (Fin.castSucc indexed.1, indexed.2)) h
      | inr port =>
          rfl


/-- Flattening the recursive port carrier agrees with the consecutive
dart block used by `radialRepeatedDart`. -/
theorem radialRepeatedBoundaryLeaf_eq_numbered
    (k : ℕ) (hk : 0 < k) (count : ℕ)
    (point : RadialRepeatedBoundaryPort k count) :
    radialRepeatedBoundaryLeaf k hk count point =
      radialRepeatedDart k hk count
        (radialRepeatedBoundaryIndexEquiv k count point).1
        (radialLocalLeafDart k
          (radialRepeatedBoundaryIndexEquiv k count point).2) := by
  induction count with
  | zero => exact point.elim
  | succ count ih =>
      cases point with
      | inl port =>
          rw [radialRepeatedBoundaryIndexEquiv_inl]
          apply Fin.ext
          simp only [radialRepeatedBoundaryLeaf, radialRepeatedDart_val]
          change (finSumFinEquiv
              (Sum.inl (radialRepeatedBoundaryLeaf k hk count port))).val =
            (Fin.castSucc (radialRepeatedBoundaryIndexEquiv k count port).1).val *
              RadialTileDartCount k +
              (radialLocalLeafDart k
                (radialRepeatedBoundaryIndexEquiv k count port).2).val
          simpa only [finSumFinEquiv_apply_left, Fin.val_castAdd,
            Fin.val_castSucc, radialRepeatedDart_val] using
            congrArg Fin.val (ih port)
      | inr port =>
          rw [radialRepeatedBoundaryIndexEquiv_inr]
          apply Fin.ext
          simp only [radialRepeatedBoundaryLeaf, radialRepeatedDart_val]
          change (finSumFinEquiv
              (Sum.inr (radialLocalLeafDart k port))).val =
            (Fin.last count).val * RadialTileDartCount k +
              (radialLocalLeafDart k port).val
          simp only [finSumFinEquiv_apply_right, Fin.val_natAdd,
            Fin.val_last, repeatedRadialTileMapCode_dartCount]


/-- Identify source-dart ports with the recursive sequence of numbered
tile boundary ports. -/
noncomputable def radialIndexedToRepeatedBoundaryEquiv
    (code : Undec.Core.Holant.Source.MapCode) (hwell : code.WellFormed)
    (k : ℕ) :
    RadialIndexedPort code k ≃
      RadialRepeatedBoundaryPort k code.edgeCount :=
  ((radialIndexedTilePortEquiv code hwell k).trans
    (Equiv.prodCongr (radialRepresentativeNumbering code hwell)
      (Equiv.refl _))).trans
    (radialRepeatedBoundaryIndexEquiv k code.edgeCount).symm

/-- The source-indexed leaf dart is exactly the leaf obtained from
its corresponding recursively numbered tile port. -/
theorem radialIndexedToRepeatedBoundaryEquiv_leaf
    (code : Undec.Core.Holant.Source.MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (port : RadialIndexedPort code k) :
    radialRepeatedBoundaryLeaf k hk code.edgeCount
      (radialIndexedToRepeatedBoundaryEquiv code hwell k port) =
        radialSourceIndexedLeaf code hwell k hk port := by
  rw [radialRepeatedBoundaryLeaf_eq_numbered]
  simp [radialIndexedToRepeatedBoundaryEquiv,
    radialSourceIndexedLeaf, radialIndexedTilePortLeaf]

/-- The source-indexed and recursively numbered boundary successors
are conjugate under the same port identification. -/
theorem radialIndexedToRepeatedBoundaryEquiv_next
    (code : Undec.Core.Holant.Source.MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (port : RadialIndexedPort code k) :
    radialIndexedToRepeatedBoundaryEquiv code hwell k
        (radialIndexedBoundaryNext code hwell k port) =
      radialRepeatedBoundaryNext k hk code.edgeCount
        (radialIndexedToRepeatedBoundaryEquiv code hwell k port) := by
  apply (radialRepeatedBoundaryIndexEquiv k code.edgeCount).injective
  rw [radialRepeatedBoundaryIndexEquiv_next]
  simp [radialIndexedToRepeatedBoundaryEquiv,
    radialIndexedBoundaryNext, Prod.map]

/-- The repeated tile's full face permutation first returns to the
source-indexed physical leaf darts by the source-indexed boundary order. -/
theorem radialSourceIndexedLeaf_firstReturn
    (code : Undec.Core.Holant.Source.MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k) :
    Undec.Core.Holant.Source.Permutation.FirstReturnOnEmbedding
      ((repeatedRadialTileMapCode k hk code.edgeCount).facePermutation
        (repeatedRadialTileMapCode_isPlanar k hk code.edgeCount).1)
      (radialIndexedBoundaryNext code hwell k)
      (radialSourceIndexedLeaf code hwell k hk) := by
  intro port
  let e := radialIndexedToRepeatedBoundaryEquiv code hwell k
  obtain ⟨length, hpositive, hfinish, havoid⟩ :=
    radialRepeatedBoundaryLeaf_firstReturn k hk code.edgeCount (e port)
  refine ⟨length, hpositive, ?_, ?_⟩
  · rw [radialIndexedToRepeatedBoundaryEquiv_leaf] at hfinish
    rw [← radialIndexedToRepeatedBoundaryEquiv_next
      code hwell k hk port] at hfinish
    rw [radialIndexedToRepeatedBoundaryEquiv_leaf] at hfinish
    exact hfinish
  · intro step hstep hshort other
    have h := havoid step hstep hshort (e other)
    rw [radialIndexedToRepeatedBoundaryEquiv_leaf
      code hwell k hk port,
      radialIndexedToRepeatedBoundaryEquiv_leaf
      code hwell k hk other] at h
    exact h

/-- Each repeated tile contributes one compact boundary cycle. -/
theorem radialRepeatedBoundaryNext_orbitCount
    (k : ℕ) (hk : 0 < k) (count : ℕ) :
    Undec.Core.Holant.Source.Permutation.orbitCount
      (radialRepeatedBoundaryNext k hk count) = count := by
  classical
  induction count with
  | zero =>
      change Undec.Core.Holant.Source.Permutation.orbitCount
        (Equiv.refl Empty) = 0
      change Undec.Core.Holant.Source.Permutation.orbitCount
        (1 : Equiv.Perm Empty) = 0
      rw [Undec.Core.Holant.Source.Permutation.orbitCount_one]
      simp
  | succ count ih =>
      change Undec.Core.Holant.Source.Permutation.orbitCount
        (Equiv.Perm.sumCongr (radialRepeatedBoundaryNext k hk count)
          (radialBoundaryNext k)) = count + 1
      rw [Undec.Core.Holant.Source.Permutation.orbitCount_sumCongr,
        ih, radialBoundaryNext_orbitCount k hk]

/-- Before any joins, the source-indexed compact boundary has one
cycle per source edge tile. -/
theorem radialIndexedBoundaryNext_orbitCount
    (code : Undec.Core.Holant.Source.MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k) :
    Undec.Core.Holant.Source.Permutation.orbitCount
      (radialIndexedBoundaryNext code hwell k) = code.edgeCount := by
  classical
  exact (Undec.Core.Holant.Source.Permutation.orbitCount_conj_equiv
    (radialIndexedToRepeatedBoundaryEquiv code hwell k)
    (radialIndexedToRepeatedBoundaryEquiv_next code hwell k hk)).trans
      (radialRepeatedBoundaryNext_orbitCount k hk code.edgeCount)

end Undec.Core.Holant.Problem
