module

public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Canonical removal of finite indices

This module gives explicit order-preserving equivalences for removing one or
two distinguished positions from `Fin`.  They are the common reindexing
primitive for canonical diagram gluing, vertex puncture, and substitution.

The construction uses `finSuccAboveEquiv`; it contains no finite-type choice.
Removing two positions means removing `first`, transporting `second` through
that deletion, and removing the transported position.
-/

@[expose] public section

namespace Undec.Core.Holant.Encoding.FinRemoval

/-- The index occupied by `second` after deleting the distinct index
`first`. -/
def afterRemovingFirst {n : ℕ}
    (first second : Fin (n + 2)) (hdistinct : first ≠ second) :
    Fin (n + 1) :=
  (finSuccAboveEquiv first).symm ⟨second, hdistinct.symm⟩

/-- Removing `first` identifies the points avoiding both old positions with
the points avoiding the transported second position. -/
def removeFirstEquiv {n : ℕ}
    (first second : Fin (n + 2)) (hdistinct : first ≠ second) :
    {index : Fin (n + 2) // index ≠ first ∧ index ≠ second} ≃
      {index : Fin (n + 1) //
        index ≠ afterRemovingFirst first second hdistinct} where
  toFun index :=
    ⟨(finSuccAboveEquiv first).symm
        ⟨index.val, index.property.1⟩,
      by
        intro heq
        have hsubtype :
            (⟨index.val, index.property.1⟩ :
                {old : Fin (n + 2) // old ≠ first}) =
              ⟨second, hdistinct.symm⟩ :=
          (finSuccAboveEquiv first).symm.injective heq
        exact index.property.2 (congrArg Subtype.val hsubtype)⟩
  invFun index :=
    ⟨(finSuccAboveEquiv first index.val).val,
      (finSuccAboveEquiv first index.val).property,
      by
        intro heq
        have hsubtype :
            finSuccAboveEquiv first index.val =
              (⟨second, hdistinct.symm⟩ :
                {old : Fin (n + 2) // old ≠ first}) :=
          Subtype.ext heq
        have htransport :=
          congrArg (finSuccAboveEquiv first).symm hsubtype
        exact index.property (by
          simpa [afterRemovingFirst] using htransport)⟩
  left_inv index := by
    apply Subtype.ext
    change
      ((finSuccAboveEquiv first)
        ((finSuccAboveEquiv first).symm
          ⟨index.val, index.property.1⟩)).val =
        index.val
    simp
  right_inv index := by
    apply Subtype.ext
    change
      (finSuccAboveEquiv first).symm
          (finSuccAboveEquiv first index.val) =
        index.val
    simp

/-- Canonical equivalence between `Fin n` and the survivors after deleting
two distinct positions from `Fin (n + 2)`.

The forward direction compresses old survivor indices.  The inverse direction
selects the corresponding old index in increasing order. -/
def removeTwoEquiv {n : ℕ}
    (first second : Fin (n + 2)) (hdistinct : first ≠ second) :
    {index : Fin (n + 2) // index ≠ first ∧ index ≠ second} ≃ Fin n :=
  (removeFirstEquiv first second hdistinct).trans
    (finSuccAboveEquiv
      (afterRemovingFirst first second hdistinct)).symm

/-- Expanding a compressed index is the composite of the two canonical
`succAbove` inclusions. -/
theorem removeTwoEquiv_symm_val {n : ℕ}
    (first second : Fin (n + 2)) (hdistinct : first ≠ second)
    (index : Fin n) :
    ((removeTwoEquiv first second hdistinct).symm index).val =
      first.succAbove
        ((afterRemovingFirst first second hdistinct).succAbove index) := by
  rfl

/-- The expansion from compressed to old indices is strictly increasing. -/
theorem removeTwoEquiv_symm_strictMono {n : ℕ}
    (first second : Fin (n + 2)) (hdistinct : first ≠ second) :
    StrictMono
      (fun index : Fin n =>
        ((removeTwoEquiv first second hdistinct).symm index).val) := by
  intro firstIndex secondIndex hlt
  change
    ((removeTwoEquiv first second hdistinct).symm firstIndex).val <
      ((removeTwoEquiv first second hdistinct).symm secondIndex).val
  rw [removeTwoEquiv_symm_val, removeTwoEquiv_symm_val]
  exact
    (Fin.strictMono_succAbove first)
      ((Fin.strictMono_succAbove
        (afterRemovingFirst first second hdistinct)) hlt)

/-- Expanding a compressed index never selects the first removed position. -/
theorem removeTwoEquiv_symm_ne_first {n : ℕ}
    (first second : Fin (n + 2)) (hdistinct : first ≠ second)
    (index : Fin n) :
    ((removeTwoEquiv first second hdistinct).symm index).val ≠ first :=
  ((removeTwoEquiv first second hdistinct).symm index).property.1

/-- Expanding a compressed index never selects the second removed
position. -/
theorem removeTwoEquiv_symm_ne_second {n : ℕ}
    (first second : Fin (n + 2)) (hdistinct : first ≠ second)
    (index : Fin n) :
    ((removeTwoEquiv first second hdistinct).symm index).val ≠ second :=
  ((removeTwoEquiv first second hdistinct).symm index).property.2

/-- Compression followed by expansion recovers an old survivor index. -/
@[simp]
theorem removeTwoEquiv_symm_apply_apply {n : ℕ}
    (first second : Fin (n + 2)) (hdistinct : first ≠ second)
    (index :
      {old : Fin (n + 2) // old ≠ first ∧ old ≠ second}) :
    (removeTwoEquiv first second hdistinct).symm
        (removeTwoEquiv first second hdistinct index) =
      index :=
  (removeTwoEquiv first second hdistinct).symm_apply_apply index

/-- Expansion followed by compression recovers a new finite index. -/
@[simp]
theorem removeTwoEquiv_apply_symm_apply {n : ℕ}
    (first second : Fin (n + 2)) (hdistinct : first ≠ second)
    (index : Fin n) :
    removeTwoEquiv first second hdistinct
        ((removeTwoEquiv first second hdistinct).symm index) =
      index :=
  (removeTwoEquiv first second hdistinct).apply_symm_apply index

/-! ## Arbitrary finite cardinalities -/

/-- A finite type containing a named index has cardinality at least one. -/
theorem one_le_of_index {size : ℕ} (index : Fin size) :
    1 ≤ size :=
  Nat.one_le_iff_ne_zero.mpr fun hzero => by
    subst size
    exact Fin.elim0 index

/-- Rewrite an arbitrary nonempty finite cardinality into the canonical
successor form `(size - 1) + 1`. -/
def normaliseForOne {size : ℕ} (removed : Fin size) :
    Fin size ≃ Fin ((size - 1) + 1) :=
  finCongr
    (Nat.sub_add_cancel (one_le_of_index removed)).symm

/-- Canonical order-preserving deletion of one named position from an
arbitrary `Fin size`. -/
def removeOneEquivOfIndex {size : ℕ} (removed : Fin size) :
    {index : Fin size // index ≠ removed} ≃
      Fin (size - 1) :=
  let normalise := normaliseForOne removed
  let normalisedRemoved := normalise removed
  (Equiv.subtypeEquiv normalise fun index => by
      constructor
      · intro hsurvives
        exact fun heq =>
          hsurvives (normalise.injective heq)
      · intro hsurvives
        exact fun heq =>
          hsurvives (heq ▸ rfl)).trans
    (finSuccAboveEquiv normalisedRemoved).symm

/-- Expanding a compressed index after one deletion never selects the
removed position. -/
theorem removeOneEquivOfIndex_symm_ne {size : ℕ}
    (removed : Fin size) (index : Fin (size - 1)) :
    ((removeOneEquivOfIndex removed).symm index).val ≠
      removed :=
  ((removeOneEquivOfIndex removed).symm index).property

/-- Compression followed by expansion recovers a survivor of one
deletion. -/
@[simp]
theorem removeOneEquivOfIndex_symm_apply_apply {size : ℕ}
    (removed : Fin size)
    (index : {old : Fin size // old ≠ removed}) :
    (removeOneEquivOfIndex removed).symm
        (removeOneEquivOfIndex removed index) =
      index :=
  (removeOneEquivOfIndex removed).symm_apply_apply index

/-- Expansion followed by compression recovers a new index after one
deletion. -/
@[simp]
theorem removeOneEquivOfIndex_apply_symm_apply {size : ℕ}
    (removed : Fin size) (index : Fin (size - 1)) :
    removeOneEquivOfIndex removed
        ((removeOneEquivOfIndex removed).symm index) =
      index :=
  (removeOneEquivOfIndex removed).apply_symm_apply index

/-- A finite type containing two distinct indices has cardinality at least
two. -/
theorem two_le_of_distinct {size : ℕ}
    (first second : Fin size) (hdistinct : first ≠ second) :
    2 ≤ size := by
  by_contra hsmall
  apply hdistinct
  apply Fin.ext
  omega

/-- Rewrite an arbitrary finite cardinality containing two distinct
positions into the canonical successor form `(size - 2) + 2`. -/
def normaliseForTwo {size : ℕ}
    (first second : Fin size) (hdistinct : first ≠ second) :
    Fin size ≃ Fin ((size - 2) + 2) :=
  finCongr (Nat.sub_add_cancel
    (two_le_of_distinct first second hdistinct)).symm

/-- Canonical order-preserving deletion of two distinct positions from an
arbitrary `Fin size`, with result indexed by `Fin (size - 2)`. -/
def removeTwoEquivOfDistinct {size : ℕ}
    (first second : Fin size) (hdistinct : first ≠ second) :
    {index : Fin size // index ≠ first ∧ index ≠ second} ≃
      Fin (size - 2) :=
  let normalise := normaliseForTwo first second hdistinct
  let normalisedFirst := normalise first
  let normalisedSecond := normalise second
  let normalisedDistinct : normalisedFirst ≠ normalisedSecond :=
    fun heq => hdistinct (normalise.injective heq)
  (Equiv.subtypeEquiv normalise fun index => by
      constructor
      · intro hsurvives
        exact
          ⟨fun heq => hsurvives.1 (normalise.injective heq),
            fun heq => hsurvives.2 (normalise.injective heq)⟩
      · intro hsurvives
        exact
          ⟨fun heq => hsurvives.1 (heq ▸ rfl),
            fun heq => hsurvives.2 (heq ▸ rfl)⟩).trans
    (removeTwoEquiv normalisedFirst normalisedSecond
      normalisedDistinct)

/-- Normalising an arbitrary cardinality does not change the natural value of
an expanded survivor index. -/
theorem removeTwoEquivOfDistinct_symm_val {size : ℕ}
    (first second : Fin size) (hdistinct : first ≠ second)
    (index : Fin (size - 2)) :
    ((removeTwoEquivOfDistinct first second hdistinct).symm index).val.val =
      ((removeTwoEquiv
          (normaliseForTwo first second hdistinct first)
          (normaliseForTwo first second hdistinct second)
          (fun heq => hdistinct
            ((normaliseForTwo first second hdistinct).injective heq))).symm
        index).val.val := by
  rfl

/-- Expansion after deleting two indices from an arbitrary `Fin size` is
strictly increasing. -/
theorem removeTwoEquivOfDistinct_symm_strictMono {size : ℕ}
    (first second : Fin size) (hdistinct : first ≠ second) :
    StrictMono
      (fun index : Fin (size - 2) =>
        ((removeTwoEquivOfDistinct first second hdistinct).symm
          index).val) := by
  intro firstIndex secondIndex hlt
  change
    ((removeTwoEquivOfDistinct first second hdistinct).symm
        firstIndex).val <
      ((removeTwoEquivOfDistinct first second hdistinct).symm
        secondIndex).val
  rw [Fin.lt_def, removeTwoEquivOfDistinct_symm_val,
    removeTwoEquivOfDistinct_symm_val]
  exact
    (removeTwoEquiv_symm_strictMono
      (normaliseForTwo first second hdistinct first)
      (normaliseForTwo first second hdistinct second)
      (fun heq => hdistinct
        ((normaliseForTwo first second hdistinct).injective heq)))
      hlt

/-- Expanding an arbitrary compressed index avoids the first removed
position. -/
theorem removeTwoEquivOfDistinct_symm_ne_first {size : ℕ}
    (first second : Fin size) (hdistinct : first ≠ second)
    (index : Fin (size - 2)) :
    ((removeTwoEquivOfDistinct first second hdistinct).symm index).val ≠
      first :=
  ((removeTwoEquivOfDistinct first second hdistinct).symm index).property.1

/-- Expanding an arbitrary compressed index avoids the second removed
position. -/
theorem removeTwoEquivOfDistinct_symm_ne_second {size : ℕ}
    (first second : Fin size) (hdistinct : first ≠ second)
    (index : Fin (size - 2)) :
    ((removeTwoEquivOfDistinct first second hdistinct).symm index).val ≠
      second :=
  ((removeTwoEquivOfDistinct first second hdistinct).symm index).property.2

end Undec.Core.Holant.Encoding.FinRemoval
