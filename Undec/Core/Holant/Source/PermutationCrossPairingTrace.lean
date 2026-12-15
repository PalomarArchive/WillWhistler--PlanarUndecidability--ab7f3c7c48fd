module

public import Undec.Core.Holant.Source.GeneratedComponentEulerSurgery
public import Undec.Core.Holant.Source.OrientedCyclePairing

/-!
# Explicit traces for disjoint cross-pair transpositions

For an equivalence `left ≃ right`, the involution
`Permutation.crossEquiv` is the product of the disjoint swaps

```text
inl point ↔ inr (equivalence point).
```

This module makes that product an explicit tagged left-generator trace.
The proof first defines a partial cross involution indexed by a finite set,
then shows that adding one fresh point multiplies by exactly its displayed
swap.  Consequently any duplicate-free list of points has a literal trace
equation.

The final specialisation exposes `Permutation.orientedCutSwap` as the
ordered list of all reflected, one-step-shifted interface swaps and combines
it with the oriented cycle-pairing identity.

This module proves the exact permutation equation only.  Certification that
the first swap is a component merge and the later swaps are rotation splits
is deliberately a separate Euler-surgery layer.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

namespace Permutation

variable {α β : Type*}

/-- Pointwise partial cross-pairing on a selected finite set of left
points.  Unselected points on both summands remain fixed. -/
def partialCrossFun
    [DecidableEq α]
    (equivalence : α ≃ β)
    (selected : Finset α) :
    α ⊕ β → α ⊕ β
  | .inl point =>
      if point ∈ selected
      then .inr (equivalence point)
      else .inl point
  | .inr point =>
      if equivalence.symm point ∈ selected
      then .inl (equivalence.symm point)
      else .inr point

/-- Partial cross-pairing is involutive. -/
theorem partialCrossFun_involutive
    [DecidableEq α]
    (equivalence : α ≃ β)
    (selected : Finset α) :
    Function.Involutive
      (partialCrossFun equivalence selected) := by
  rintro (point | point)
  · by_cases hselected :
      point ∈ selected <;>
      simp [partialCrossFun, hselected]
  · by_cases hselected :
      equivalence.symm point ∈ selected <;>
      simp [partialCrossFun, hselected]

/-- The partial cross-pairing as a genuine permutation. -/
def partialCrossEquiv
    [DecidableEq α]
    (equivalence : α ≃ β)
    (selected : Finset α) :
    Equiv.Perm (α ⊕ β) :=
  Function.Involutive.toPerm
    (partialCrossFun equivalence selected)
    (partialCrossFun_involutive
      equivalence selected)

@[simp]
theorem partialCrossEquiv_empty
    [DecidableEq α]
    (equivalence : α ≃ β) :
    partialCrossEquiv equivalence ∅ = 1 := by
  apply Equiv.ext
  rintro (point | point) <;>
    simp [partialCrossEquiv,
      partialCrossFun]

@[simp]
theorem partialCrossEquiv_inl
    [DecidableEq α]
    (equivalence : α ≃ β)
    (selected : Finset α)
    (point : α) :
    partialCrossEquiv equivalence selected
        (.inl point) =
      if point ∈ selected
      then .inr (equivalence point)
      else .inl point :=
  rfl

@[simp]
theorem partialCrossEquiv_inr
    [DecidableEq α]
    (equivalence : α ≃ β)
    (selected : Finset α)
    (point : β) :
    partialCrossEquiv equivalence selected
        (.inr point) =
      if equivalence.symm point ∈ selected
      then .inl (equivalence.symm point)
      else .inr point :=
  rfl

/-- Adding one fresh selected point is right multiplication by its displayed
cross-summand transposition. -/
theorem partialCrossEquiv_insert
    [DecidableEq α] [DecidableEq β]
    (equivalence : α ≃ β)
    (selected : Finset α)
    (point : α)
    (hfresh : point ∉ selected) :
    partialCrossEquiv equivalence selected *
        Equiv.swap
          (.inl point)
          (.inr (equivalence point)) =
      partialCrossEquiv equivalence
        (insert point selected) := by
  apply Equiv.ext
  rintro (candidate | candidate)
  · by_cases hequal :
      candidate = point
    · subst candidate
      simp [partialCrossEquiv,
        partialCrossFun, hfresh,
        Equiv.Perm.mul_apply]
    · rw [Equiv.Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne]
      · by_cases hselected :
          candidate ∈ selected <;>
          simp [partialCrossEquiv,
            partialCrossFun, hselected,
            hequal]
      · exact
          fun hsum =>
            hequal (Sum.inl.inj hsum)
      · exact Sum.inl_ne_inr
  · by_cases hequal :
      equivalence.symm candidate =
        point
    · have hcandidate :
          candidate =
            equivalence point := by
        rw [← equivalence.apply_symm_apply
          candidate, hequal]
      subst candidate
      simp [partialCrossEquiv,
        partialCrossFun, hfresh,
        Equiv.Perm.mul_apply]
    · rw [Equiv.Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne]
      · by_cases hselected :
          equivalence.symm candidate ∈
            selected <;>
          simp [partialCrossEquiv,
            partialCrossFun, hselected,
            hequal]
      · exact Sum.inr_ne_inl
      · intro hsum
        have hcandidate :
            candidate =
              equivalence point :=
          Sum.inr.inj hsum
        apply hequal
        rw [hcandidate,
          equivalence.symm_apply_apply]

/-- Selecting every left point recovers the complete cross involution. -/
theorem partialCrossEquiv_univ
    [Fintype α] [DecidableEq α]
    (equivalence : α ≃ β) :
    partialCrossEquiv
        equivalence Finset.univ =
      crossEquiv equivalence := by
  apply Equiv.ext
  rintro (point | point) <;>
    simp [partialCrossEquiv,
      partialCrossFun]

/-- Once the predecessor of `position` has been cross-paired but
`position` itself has not, the next two instruction endpoints lie in one
cycle of the current rotation.  Two applications give an explicit witness:

```text
inl position
  ↦ inr position.rev
  ↦ inr ((finRotate n position).rev).
```
-/
theorem sameCycle_partialCross_mul_separateInterfaceRotation
    (n : ℕ)
    (selected : Finset (Fin n))
    (position : Fin n)
    (hcurrent :
      position ∉ selected)
    (hpredecessor :
      (finRotate n).symm position ∈
        selected) :
    (partialCrossEquiv
          ((finRotate n).trans Fin.revPerm)
          selected *
        separateInterfaceRotation n).SameCycle
      (.inl position)
      (.inr
        (((finRotate n).trans Fin.revPerm)
          position)) := by
  have hfirst :
      (partialCrossEquiv
            ((finRotate n).trans Fin.revPerm)
            selected *
          separateInterfaceRotation n)
          (.inl position) =
        .inr position.rev := by
    simp only [Equiv.Perm.mul_apply,
      separateInterfaceRotation,
      Equiv.Perm.sumCongr_apply,
      Sum.map_inl,
      hpredecessor,
      partialCrossEquiv_inl,
      ite_eq_left]
    rw [
      finRotate_trans_revPerm_apply_finRotate_symm]
  have hsecond :
      (partialCrossEquiv
            ((finRotate n).trans Fin.revPerm)
            selected *
          separateInterfaceRotation n)
          (.inr position.rev) =
        .inr
          (((finRotate n).trans Fin.revPerm)
            position) := by
    simp only [Equiv.Perm.mul_apply,
      separateInterfaceRotation,
      Equiv.Perm.sumCongr_apply,
      Sum.map_inr,
      partialCrossEquiv_inr]
    rw [finRotate_symm_apply_rev]
    have hinverse :
        ((finRotate n).trans Fin.revPerm).symm
            ((finRotate n position).rev) =
          position :=
      ((finRotate n).trans
        Fin.revPerm).symm_apply_apply
          position
    rw [hinverse, ite_eq_right hcurrent]
    rfl
  refine ⟨2, ?_⟩
  rw [zpow_two, Equiv.Perm.mul_apply,
    hfirst, hsecond]

end Permutation

namespace PermutationSystem

variable {α β : Type*}

/-- One left-generator instruction swapping a left point with its displayed
right partner. -/
def crossSwapInstruction
    (equivalence : α ≃ β)
    (point : α) :
    SwapInstruction (α ⊕ β) where
  side := .left
  first := .inl point
  second := .inr (equivalence point)

/-- Cross-pair instructions in the order of a displayed list of left
points. -/
def crossSwapTrace
    (equivalence : α ≃ β)
    (points : List α) :
    List (SwapInstruction (α ⊕ β)) :=
  points.map
    (crossSwapInstruction equivalence)

/-- Exact system produced by a duplicate-free cross-pair trace.  The right
generator is unchanged and the left generator is multiplied by the partial
cross involution. -/
theorem applySwapTrace_crossSwapTrace
    [DecidableEq α] [DecidableEq β]
    (equivalence : α ≃ β)
    (points : List α)
    (hnodup : points.Nodup)
    (system : PermutationSystem (α ⊕ β)) :
    applySwapTrace
        (crossSwapTrace
          equivalence points)
        system =
      { left :=
          Permutation.partialCrossEquiv
              equivalence points.toFinset *
            system.left
        right := system.right } := by
  induction points generalizing system with
  | nil =>
      simp [crossSwapTrace, applySwapTrace,
        Permutation.partialCrossEquiv_empty]
  | cons point points inductionHypothesis =>
      have hparts :=
        List.nodup_cons.mp hnodup
      have hfresh := hparts.1
      have htail := hparts.2
      change
        applySwapTrace
            (crossSwapTrace
              equivalence points)
            (applySwapInstruction
              (crossSwapInstruction
                equivalence point)
              system) =
          _
      rw [inductionHypothesis htail]
      apply PermutationSystem.ext
      · simp only [applySwapInstruction,
          crossSwapInstruction,
          swapLeft_left]
        rw [← mul_assoc,
          Permutation.partialCrossEquiv_insert
            equivalence points.toFinset point
            (by simpa using hfresh)]
        rw [List.toFinset_cons]
      · rfl

/-- Audit-facing constructor for a safe cross-pair trace.  It reduces the
instruction-level certificate to one obligation for each decomposition of
the underlying point list into the already processed points, the current
point, and the remaining points. -/
theorem safeRotationTrace_crossSwapTrace_of_prefix
    [Fintype (α ⊕ β)]
    [DecidableEq α] [DecidableEq β]
    (equivalence : α ≃ β)
    (points : List α)
    (system : PermutationSystem (α ⊕ β))
    (hsafe :
      ∀ prior point suffix,
        points = prior ++ point :: suffix →
          SafeRotationInstruction
            (crossSwapInstruction
              equivalence point)
            (applySwapTrace
              (crossSwapTrace
                equivalence prior)
              system)) :
    SafeRotationTrace
      (crossSwapTrace equivalence points)
      system := by
  induction points generalizing system with
  | nil =>
      exact SafeRotationTrace.nil system
  | cons point remaining
      inductionHypothesis =>
      apply SafeRotationTrace.cons
      · simpa [crossSwapTrace,
          applySwapTrace] using
          hsafe [] point remaining rfl
      · apply inductionHypothesis
        intro prior current suffix
          hdecomposition
        have hfull :
            point :: remaining =
              (point :: prior) ++
                current :: suffix := by
          simp only [List.cons_append]
          rw [hdecomposition]
        have hcurrent :=
          hsafe (point :: prior)
            current suffix hfull
        simpa only [crossSwapTrace,
          List.map_cons, applySwapTrace] using
          hcurrent

/-- The ordered orientation-compatible interface trace.  Position `i`
swaps `inl i` with
`inr ((finRotate n i).rev)`. -/
def orientedCutSwapTrace
    (n : ℕ) :
    List
      (SwapInstruction
        (Fin n ⊕ Fin n)) :=
  crossSwapTrace
    ((finRotate n).trans Fin.revPerm)
    (List.ofFn id)

/-- In a displayed decomposition of `finRange`, the current position has
not occurred in the prior segment. -/
theorem finRange_position_not_mem_prior
    (n : ℕ)
    (prior suffix : List (Fin n))
    (position : Fin n)
    (hdecomposition :
      List.finRange n =
        prior ++ position :: suffix) :
    position ∉ prior := by
  have hnodup :
      (prior ++ position :: suffix).Nodup := by
    rw [← hdecomposition]
    exact List.nodup_finRange n
  have hcross :=
    (List.nodup_append.mp hnodup).2.2
  intro hmem
  exact
    (hcross position hmem position
      (by simp)) rfl

/-- Every prior segment displayed inside `finRange` is duplicate-free. -/
theorem finRange_prior_nodup
    (n : ℕ)
    (prior suffix : List (Fin n))
    (position : Fin n)
    (hdecomposition :
      List.finRange n =
        prior ++ position :: suffix) :
    prior.Nodup := by
  have hnodup :
      (prior ++ position :: suffix).Nodup := by
    rw [← hdecomposition]
    exact List.nodup_finRange n
  exact
    (List.nodup_append.mp hnodup).1

/-- If the prior segment before a `finRange` position is nonempty, it
already contains that position's cyclic predecessor.  The proof exposes
the exact list-index argument used by the oriented trace. -/
theorem finRotate_symm_mem_prior_of_finRange_eq_append_cons
    (n : ℕ)
    (prior suffix : List (Fin n))
    (position : Fin n)
    (hdecomposition :
      List.finRange n =
        prior ++ position :: suffix)
    (hprior :
      prior ≠ []) :
    (finRotate n).symm position ∈ prior := by
  have hnpositive :
      0 < n := by
    exact
      lt_of_le_of_lt
        (Nat.zero_le position.val)
        position.isLt
  letI : NeZero n :=
    ⟨Nat.ne_of_gt hnpositive⟩
  have hcurrentNot :
      position ∉ prior :=
    finRange_position_not_mem_prior
      n prior suffix position hdecomposition
  have hpositionIndex :=
    List.idxOf_finRange position
  rw [hdecomposition,
    List.idxOf_append_of_notMem
      hcurrentNot] at hpositionIndex
  simp only [List.idxOf_cons_self,
    Nat.add_zero] at hpositionIndex
  have hpriorPositive :
      0 < prior.length :=
    List.length_pos_iff_ne_nil.mpr hprior
  have hpositionPositive :
      0 < position.val := by
    omega
  have hpositionNe :
      position ≠ 0 := by
    intro hequal
    have hvalue :
        position.val = 0 := by
      simpa using
        congrArg Fin.val hequal
    exact
      (Nat.ne_of_gt hpositionPositive)
        hvalue
  have hpredecessorValue :
      ((finRotate n).symm position).val =
        position.val - 1 := by
    rw [coe_finRotate_symm_of_ne_zero
      hpositionNe]
  by_contra hpredecessorNot
  have hpredecessorIndex :=
    List.idxOf_finRange
      ((finRotate n).symm position)
  rw [hdecomposition,
    List.idxOf_append_of_notMem
      hpredecessorNot] at hpredecessorIndex
  omega

/-- The complete oriented trace left-multiplies any system by
`Permutation.orientedCutSwap`. -/
theorem applySwapTrace_orientedCutSwapTrace
    (n : ℕ)
    (system :
      PermutationSystem
        (Fin n ⊕ Fin n)) :
    applySwapTrace
        (orientedCutSwapTrace n)
        system =
      { left :=
          Permutation.orientedCutSwap n *
            system.left
        right := system.right } := by
  have hnodup :
      (List.ofFn
        (id : Fin n → Fin n)).Nodup :=
    List.nodup_ofFn.mpr
      Function.injective_id
  rw [orientedCutSwapTrace,
    applySwapTrace_crossSwapTrace
      ((finRotate n).trans Fin.revPerm)
      (List.ofFn id) hnodup system]
  apply PermutationSystem.ext
  · congr 1
    rw [List.ofFn_id,
      List.toFinset_finRange,
      Permutation.partialCrossEquiv_univ]
    rfl
  · rfl

/-- The orientation-compatible cross-pair schedule is safe whenever the
two displayed interface cycles are initially separate generated
components.  The first instruction is then a component merge.  Every later
instruction is a rotation-cycle split, witnessed by the explicit two-step
cycle calculation above. -/
theorem safeRotationTrace_orientedCutSwapTrace
    (n : ℕ)
    (system :
      PermutationSystem
        (Fin n ⊕ Fin n))
    (hleft :
      system.left =
        Permutation.separateInterfaceRotation n)
    (hseparate :
      ∀ position : Fin n,
        ¬ system.Connected
          (.inl position)
          (.inr
            (((finRotate n).trans Fin.revPerm)
              position))) :
    SafeRotationTrace
      (orientedCutSwapTrace n)
      system := by
  rw [orientedCutSwapTrace,
    List.ofFn_id]
  apply
    safeRotationTrace_crossSwapTrace_of_prefix
  intro prior position suffix
    hdecomposition
  by_cases hprior :
      prior = []
  · subst prior
    simpa [crossSwapTrace,
      applySwapTrace,
      crossSwapInstruction] using
      SafeRotationInstruction.merge
        system
        (.inl position)
        (.inr
          (((finRotate n).trans
            Fin.revPerm) position))
        (hseparate position)
  · have hcurrentNot :
        position ∉ prior.toFinset := by
      simpa using
        finRange_position_not_mem_prior
          n prior suffix position
          hdecomposition
    have hpredecessor :
        (finRotate n).symm position ∈
          prior.toFinset := by
      simpa using
        finRotate_symm_mem_prior_of_finRange_eq_append_cons
          n prior suffix position
          hdecomposition hprior
    have hnodup :
        prior.Nodup :=
      finRange_prior_nodup
        n prior suffix position
        hdecomposition
    have hsame :
        (applySwapTrace
              (crossSwapTrace
                ((finRotate n).trans
                  Fin.revPerm)
                prior)
              system).left.SameCycle
          (.inl position)
          (.inr
            (((finRotate n).trans
              Fin.revPerm) position)) := by
      rw [
        applySwapTrace_crossSwapTrace
          ((finRotate n).trans
            Fin.revPerm)
          prior hnodup system,
        hleft]
      exact
        Permutation.sameCycle_partialCross_mul_separateInterfaceRotation
          n prior.toFinset position
          hcurrentNot hpredecessor
    simpa [crossSwapInstruction] using
      SafeRotationInstruction.split
        (applySwapTrace
          (crossSwapTrace
            ((finRotate n).trans
              Fin.revPerm)
            prior)
          system)
        (.inl position)
        (.inr
          (((finRotate n).trans
            Fin.revPerm) position))
        hsame

/-- The certified oriented trace weakly decreases the neutral Euler
potential. -/
theorem eulerPotential_apply_orientedCutSwapTrace_le
    (n : ℕ)
    (system :
      PermutationSystem
        (Fin n ⊕ Fin n))
    (hleft :
      system.left =
        Permutation.separateInterfaceRotation n)
    (hseparate :
      ∀ position : Fin n,
        ¬ system.Connected
          (.inl position)
          (.inr
            (((finRotate n).trans Fin.revPerm)
              position))) :
    (applySwapTrace
        (orientedCutSwapTrace n)
        system).eulerPotential ≤
      system.eulerPotential :=
  eulerPotential_applySwapTrace_le_of_safe
    (orientedCutSwapTrace n)
    system
    (safeRotationTrace_orientedCutSwapTrace
      n system hleft hseparate)

/-- Starting from the two separate predecessor cycles, the complete
oriented trace ends at the reflected family of two-dart cycles. -/
theorem applySwapTrace_orientedCutSwapTrace_left
    (n : ℕ)
    (system :
      PermutationSystem
        (Fin n ⊕ Fin n))
    (hleft :
      system.left =
        Permutation.separateInterfaceRotation
          n) :
    (applySwapTrace
      (orientedCutSwapTrace n)
      system).left =
        Permutation.orientedPairRotation n := by
  rw [applySwapTrace_orientedCutSwapTrace,
    hleft]
  exact
    Permutation.orientedCutSwap_mul_separateInterfaceRotation
      n

end PermutationSystem

end Undec.Core.Holant.Source
