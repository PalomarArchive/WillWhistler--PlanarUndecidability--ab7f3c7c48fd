module

public import Undec.Core.Holant.Source.PermutationOrbitSum
public import Undec.Core.Holant.Source.PermutationWalk

/-!
# Point deletion and permutation-orbit splicing

Finite map surgery changes dart types.  Before analysing a whole
vertex-splice, this module isolates the smallest type-changing operation:
delete one point of a finite permutation and bypass it in its old cycle.

The construction first multiplies by the transposition exchanging the
selected point with its successor.  This makes the selected point fixed and
splices its predecessor directly to its successor.  Restricting to the
complement then removes that fixed point.

The principal theorems are relational, not merely numerical:

* surviving points are in the same cycle before and after deletion;
* deleting a moved point preserves orbit count;
* deleting a fixed point removes exactly one orbit.

The proof uses explicit `SameCycle` quotients.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.Permutation

variable {α β : Type*}

/-- Modify a permutation so that `point` becomes fixed while the remaining
points of its old cycle bypass it. -/
def isolatePoint [DecidableEq α]
    (permutation : Equiv.Perm α) (point : α) :
    Equiv.Perm α :=
  Equiv.swap point (permutation point) *
    permutation

@[simp]
theorem isolatePoint_selected [DecidableEq α]
    (permutation : Equiv.Perm α) (point : α) :
    isolatePoint permutation point point = point := by
  simp [isolatePoint, Equiv.Perm.mul_apply]

/-- The complement of the selected point is invariant under
`isolatePoint`. -/
theorem isolatePoint_complement_invariant
    [DecidableEq α]
    (permutation : Equiv.Perm α) (point : α)
    (candidate : α) :
    isolatePoint permutation point candidate ≠ point ↔
      candidate ≠ point := by
  constructor
  · intro himage hcandidate
    subst candidate
    exact himage
      (isolatePoint_selected permutation point)
  · intro hcandidate himage
    apply hcandidate
    apply (isolatePoint permutation point).injective
    rw [himage, isolatePoint_selected]

/-- Delete one point of a permutation and bypass it in its old cycle. -/
def erasePoint [DecidableEq α]
    (permutation : Equiv.Perm α) (point : α) :
    Equiv.Perm {candidate : α // candidate ≠ point} :=
  (isolatePoint permutation point).subtypePerm
    (isolatePoint_complement_invariant
      permutation point)

/-- Point deletion has the expected bypass formula on underlying values. -/
theorem erasePoint_apply_val
    [DecidableEq α]
    (permutation : Equiv.Perm α) (point : α)
    (candidate : {value : α // value ≠ point}) :
    (erasePoint permutation point candidate).val =
      if permutation candidate.val = point then
        permutation point
      else
        permutation candidate.val := by
  change
    Equiv.swap point (permutation point)
        (permutation candidate.val) =
      if permutation candidate.val = point then
        permutation point
      else
        permutation candidate.val
  by_cases hpredecessor :
      permutation candidate.val = point
  · rw [ite_eq_left hpredecessor, hpredecessor,
      Equiv.swap_apply_left]
  · rw [ite_eq_right hpredecessor]
    apply Equiv.swap_apply_of_ne_of_ne
    · exact hpredecessor
    · intro hsuccessor
      exact candidate.prop
        (permutation.injective hsuccessor)

/-- Relabel a permutation along an equivalence.  The displayed direction
maps a permutation on `α` to one on `β`. -/
def transport [DecidableEq α] {β : Type*}
    (equivalence : α ≃ β)
    (permutation : Equiv.Perm α) :
    Equiv.Perm β :=
  equivalence.symm.trans
    (permutation.trans equivalence)

/-- An equivalence restricts to the complements of a point and its image. -/
def complementEquiv {β : Type*}
    (equivalence : α ≃ β) (point : α) :
    {candidate : α // candidate ≠ point} ≃
      {candidate : β // candidate ≠ equivalence point} :=
  Equiv.subtypeEquiv equivalence fun candidate => by
    constructor
    · intro hsurvives hequal
      exact hsurvives
        (equivalence.injective hequal)
    · intro hsurvives hequal
      exact hsurvives
        (congrArg equivalence hequal)

@[simp]
theorem complementEquiv_apply_val
    {β : Type*} (equivalence : α ≃ β) (point : α)
    (candidate : {value : α // value ≠ point}) :
    (complementEquiv equivalence point candidate).val =
      equivalence candidate.val :=
  rfl

/-- Point deletion is natural under relabelling: deleting before transport
is exactly deleting the transported point after transport. -/
theorem complementEquiv_intertwines_erasePoint
    [DecidableEq α] {β : Type*} [DecidableEq β]
    (equivalence : α ≃ β)
    (permutation : Equiv.Perm α) (point : α)
    (candidate : {value : α // value ≠ point}) :
    complementEquiv equivalence point
        (erasePoint permutation point candidate) =
      erasePoint
        (transport equivalence permutation)
        (equivalence point)
        (complementEquiv equivalence point candidate) := by
  apply Subtype.ext
  change
    equivalence
        (erasePoint permutation point candidate).val =
      (erasePoint
        (transport equivalence permutation)
        (equivalence point)
        (complementEquiv equivalence point candidate)).val
  rw [erasePoint_apply_val, erasePoint_apply_val]
  simp only [transport, complementEquiv_apply_val,
    Equiv.trans_apply, Equiv.symm_apply_apply]
  change
    equivalence
        (if permutation candidate.val = point then
          permutation point
        else permutation candidate.val) =
      if
          equivalence (permutation candidate.val) =
            equivalence point
      then
        equivalence (permutation point)
      else
        equivalence (permutation candidate.val)
  by_cases hselected :
      permutation candidate.val = point
  · rw [ite_eq_left hselected,
      ite_eq_left (congrArg equivalence hselected)]
  · rw [ite_eq_right hselected,
      ite_eq_right (fun hequal =>
        hselected (equivalence.injective hequal))]

/-- Collapse the deleted point onto its old successor. -/
def skipPoint [DecidableEq α]
    (permutation : Equiv.Perm α) (point : α)
    (candidate : α) : α :=
  if candidate = point then
    permutation point
  else candidate

@[simp]
theorem skipPoint_selected [DecidableEq α]
    (permutation : Equiv.Perm α) (point : α) :
    skipPoint permutation point point =
      permutation point := by
  simp [skipPoint]

@[simp]
theorem skipPoint_of_ne [DecidableEq α]
    (permutation : Equiv.Perm α) (point : α)
    {candidate : α} (hcandidate : candidate ≠ point) :
    skipPoint permutation point candidate =
      candidate := by
  simp [skipPoint, hcandidate]

@[simp]
theorem skipPoint_successor [DecidableEq α]
    (permutation : Equiv.Perm α) (point : α) :
    skipPoint permutation point (permutation point) =
      permutation point := by
  by_cases hfixed : permutation point = point
  · simp [skipPoint, hfixed]
  · simp [skipPoint, hfixed]

/-- A point and its collapsed representative lie in the same original
orbit. -/
theorem sameCycle_skipPoint
    [DecidableEq α]
    (permutation : Equiv.Perm α) (point candidate : α) :
    permutation.SameCycle candidate
      (skipPoint permutation point candidate) := by
  by_cases hcandidate : candidate = point
  · subst candidate
    rw [skipPoint_selected]
    exact ⟨1, by simp⟩
  · simpa only
      [skipPoint_of_ne
        permutation point hcandidate] using
        (Equiv.Perm.SameCycle.refl
          permutation candidate)

/-- Every isolated-permutation step stays inside one original orbit. -/
theorem sameCycle_isolatePoint_step
    [DecidableEq α]
    (permutation : Equiv.Perm α) (point candidate : α) :
    permutation.SameCycle candidate
      (isolatePoint permutation point candidate) := by
  by_cases hpredecessor :
      permutation candidate = point
  · have hfirst :
        permutation.SameCycle candidate point :=
      ⟨1, by simpa using hpredecessor⟩
    have hsecond :
        permutation.SameCycle point
          (permutation point) :=
      ⟨1, by simp⟩
    have hvalue :
        isolatePoint permutation point candidate =
          permutation point := by
      simp [isolatePoint, Equiv.Perm.mul_apply,
        hpredecessor]
    rw [hvalue]
    exact hfirst.trans hsecond
  · by_cases hsuccessor :
        permutation candidate =
          permutation point
    · have hcandidate :
          candidate = point :=
        permutation.injective hsuccessor
      subst candidate
      simpa only [isolatePoint_selected] using
        (Equiv.Perm.SameCycle.refl
          permutation point)
    · have hvalue :
        isolatePoint permutation point candidate =
          permutation candidate := by
        simp [isolatePoint, Equiv.Perm.mul_apply,
          Equiv.swap_apply_of_ne_of_ne
            hpredecessor hsuccessor]
      rw [hvalue]
      exact ⟨1, by simp⟩

/-- Each original forward step becomes an isolated-permutation path after
collapsing the selected point onto its successor. -/
theorem sameCycle_skipPoint_of_orbitStep
    [DecidableEq α]
    (permutation : Equiv.Perm α) (point : α)
    {first second : α}
    (hstep : OrbitStep permutation first second) :
    (isolatePoint permutation point).SameCycle
      (skipPoint permutation point first)
      (skipPoint permutation point second) := by
  subst second
  by_cases hfirst : first = point
  · subst first
    simpa only [skipPoint_selected,
      skipPoint_successor] using
        (Equiv.Perm.SameCycle.refl
          (isolatePoint permutation point)
          (permutation point))
  · rw [skipPoint_of_ne
      permutation point hfirst]
    by_cases htarget :
        permutation first = point
    · rw [htarget, skipPoint_selected]
      refine ⟨1, ?_⟩
      simp [isolatePoint, Equiv.Perm.mul_apply,
        htarget]
    · rw [skipPoint_of_ne
        permutation point htarget]
      have hsuccessor :
          permutation first ≠
            permutation point :=
        fun hequal =>
          hfirst (permutation.injective hequal)
      refine ⟨1, ?_⟩
      simp [isolatePoint, Equiv.Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne
          htarget hsuccessor]

/-- Isolating one point does not change the cycle relation between any two
surviving points. -/
theorem sameCycle_isolatePoint_iff
    [Fintype α] [DecidableEq α]
    (permutation : Equiv.Perm α) (point : α)
    (first second : {candidate : α // candidate ≠ point}) :
    (isolatePoint permutation point).SameCycle
        first.val second.val ↔
      permutation.SameCycle
        first.val second.val := by
  constructor
  · intro hsame
    rw [← eqvGen_orbitStep_iff_sameCycle] at hsame
    apply
      (eqvGen_orbitStep_iff_sameCycle
        permutation first.val second.val).mp
    exact
      eqvGen_map_of_rel id
        (fun source target hstep =>
          (eqvGen_orbitStep_iff_sameCycle
            permutation source target).mpr
              (by
                subst target
                simpa using
                  sameCycle_isolatePoint_step
                    permutation point source))
        hsame
  · intro hsame
    rw [← eqvGen_orbitStep_iff_sameCycle] at hsame
    have hmapped :
        Relation.EqvGen
          (OrbitStep
            (isolatePoint permutation point))
          (skipPoint permutation point first.val)
          (skipPoint permutation point second.val) :=
      eqvGen_map_of_rel
        (skipPoint permutation point)
        (fun source target hstep =>
          (eqvGen_orbitStep_iff_sameCycle
            (isolatePoint permutation point)
            (skipPoint permutation point source)
            (skipPoint permutation point target)).mpr
              (sameCycle_skipPoint_of_orbitStep
                permutation point hstep))
        hsame
    rw [skipPoint_of_ne
        permutation point first.prop,
      skipPoint_of_ne
        permutation point second.prop] at hmapped
    exact
      (eqvGen_orbitStep_iff_sameCycle
        (isolatePoint permutation point)
        first.val second.val).mp hmapped

/-- Point deletion preserves the complete `SameCycle` relation on surviving
points. -/
theorem sameCycle_erasePoint_iff
    [Fintype α] [DecidableEq α]
    (permutation : Equiv.Perm α) (point : α)
    (first second : {candidate : α // candidate ≠ point}) :
    (erasePoint permutation point).SameCycle
        first second ↔
      permutation.SameCycle
        first.val second.val := by
  change
    ((isolatePoint permutation point).subtypePerm
        (isolatePoint_complement_invariant
          permutation point)).SameCycle first second ↔
      permutation.SameCycle first.val second.val
  rw [Equiv.Perm.sameCycle_subtypePerm]
  exact
    sameCycle_isolatePoint_iff
      permutation point first second

/-- Restrict a permutation away from one of its fixed points. -/
def restrictAwayFixedPoint
    (permutation : Equiv.Perm α) (point : α)
    (hfixed : permutation point = point) :
    Equiv.Perm {candidate : α // candidate ≠ point} :=
  permutation.subtypePerm fun candidate => by
    constructor
    · intro himage hcandidate
      subst candidate
      exact himage hfixed
    · intro hcandidate himage
      exact hcandidate
        (permutation.injective
          (himage.trans hfixed.symm))

/-- A permutation with one displayed fixed point is the disjoint sum of
that singleton orbit and its restriction to the complement, up to the
canonical sum/complement equivalence. -/
theorem orbitCount_restrictAwayFixedPoint_add_one
    [Fintype α] [DecidableEq α]
    (permutation : Equiv.Perm α) (point : α)
    (hfixed : permutation point = point) :
    orbitCount
        (restrictAwayFixedPoint
          permutation point hfixed) + 1 =
      orbitCount permutation := by
  let singletonPermutation :
      Equiv.Perm {candidate : α // candidate = point} :=
    1
  let complementPermutation :=
    restrictAwayFixedPoint
      permutation point hfixed
  let sumPermutation :=
    Equiv.Perm.sumCongr
      singletonPermutation complementPermutation
  let decomposition :
      ({candidate : α // candidate = point} ⊕
        {candidate : α // candidate ≠ point}) ≃ α :=
    Equiv.sumCompl (fun candidate : α =>
      candidate = point)
  have hintertwines :
      ∀ candidate,
        decomposition (sumPermutation candidate) =
          permutation (decomposition candidate) := by
    intro candidate
    cases candidate with
    | inl candidate =>
        change candidate.val =
          permutation candidate.val
        rw [candidate.prop, hfixed]
    | inr candidate =>
        rfl
  have hconjugate :
      orbitCount sumPermutation =
        orbitCount permutation :=
    orbitCount_conj_equiv
      decomposition hintertwines
  have hsingleton :
      orbitCount singletonPermutation = 1 := by
    rw [orbitCount_one]
    exact
      Fintype.card_eq_one_of_forall_eq
        (i := ⟨point, rfl⟩)
        (fun candidate =>
          Subtype.ext candidate.prop)
  rw [orbitCount_sumCongr,
    hsingleton] at hconjugate
  change
    1 +
        orbitCount
          (restrictAwayFixedPoint
            permutation point hfixed) =
      orbitCount permutation at hconjugate
  omega

/-- The isolated permutation decomposes as the erased permutation plus the
new singleton fixed orbit. -/
theorem orbitCount_erasePoint_add_one_eq_isolatePoint
    [Fintype α] [DecidableEq α]
    (permutation : Equiv.Perm α) (point : α) :
    orbitCount (erasePoint permutation point) + 1 =
      orbitCount (isolatePoint permutation point) := by
  exact
    orbitCount_restrictAwayFixedPoint_add_one
      (isolatePoint permutation point) point
      (isolatePoint_selected permutation point)

/-- If the selected point was already fixed, isolation changes nothing. -/
theorem isolatePoint_eq_of_fixed
    [DecidableEq α]
    (permutation : Equiv.Perm α) (point : α)
    (hfixed : permutation point = point) :
    isolatePoint permutation point = permutation := by
  ext candidate
  simp [isolatePoint, Equiv.Perm.mul_apply,
    hfixed]

/-- Deleting a fixed point removes exactly its singleton orbit. -/
theorem orbitCount_erasePoint_add_one_of_fixed
    [Fintype α] [DecidableEq α]
    (permutation : Equiv.Perm α) (point : α)
    (hfixed : permutation point = point) :
    orbitCount (erasePoint permutation point) + 1 =
      orbitCount permutation := by
  rw [orbitCount_erasePoint_add_one_eq_isolatePoint,
    isolatePoint_eq_of_fixed permutation point hfixed]

/-- When the selected point moves, collapsing it onto its successor gives a
surviving point. -/
def skipPointSubtypeOfMoved
    [DecidableEq α]
    (permutation : Equiv.Perm α) (point : α)
    (hmoved : permutation point ≠ point)
    (candidate : α) :
    {survivor : α // survivor ≠ point} :=
  ⟨skipPoint permutation point candidate, by
    by_cases hcandidate : candidate = point
    · subst candidate
      simpa using hmoved
    · simp [skipPoint, hcandidate]⟩

@[simp]
theorem skipPointSubtypeOfMoved_val
    [DecidableEq α]
    (permutation : Equiv.Perm α) (point : α)
    (hmoved : permutation point ≠ point)
    (candidate : α) :
    (skipPointSubtypeOfMoved
      permutation point hmoved candidate).val =
      skipPoint permutation point candidate :=
  rfl

/-- If the deleted point moved, the old and new orbit quotients are
explicitly equivalent. -/
def erasePointOrbitQuotientEquivOfMoved
    [Fintype α] [DecidableEq α]
    (permutation : Equiv.Perm α) (point : α)
    (hmoved : permutation point ≠ point) :
    OrbitQuotient (erasePoint permutation point) ≃
      OrbitQuotient permutation where
  toFun :=
    Quotient.lift
      (fun survivor => ⟦survivor.val⟧)
      (by
        intro first second hsame
        exact Quotient.sound
          ((sameCycle_erasePoint_iff
            permutation point first second).mp
              hsame))
  invFun :=
    Quotient.lift
      (fun candidate =>
        ⟦skipPointSubtypeOfMoved
          permutation point hmoved candidate⟧)
      (by
        intro first second hsame
        apply Quotient.sound
        apply
          (sameCycle_erasePoint_iff
            permutation point
            (skipPointSubtypeOfMoved
              permutation point hmoved first)
            (skipPointSubtypeOfMoved
              permutation point hmoved second)).mpr
        change
          permutation.SameCycle
            (skipPoint permutation point first)
            (skipPoint permutation point second)
        have hfirst :=
          (sameCycle_skipPoint
            permutation point first).symm
        have hsecond :=
          sameCycle_skipPoint
            permutation point second
        exact
          Equiv.Perm.SameCycle.trans hfirst
            (Equiv.Perm.SameCycle.trans
              hsame hsecond))
  left_inv := by
    intro orbit
    refine Quotient.inductionOn orbit ?_
    intro survivor
    apply Quotient.sound
    have hskip :
        skipPointSubtypeOfMoved
            permutation point hmoved survivor.val =
          survivor := by
      apply Subtype.ext
      simp [skipPointSubtypeOfMoved,
        skipPoint, survivor.prop]
    rw [hskip]
  right_inv := by
    intro orbit
    refine Quotient.inductionOn orbit ?_
    intro candidate
    apply Quotient.sound
    change
      permutation.SameCycle
        (skipPoint permutation point candidate)
        candidate
    by_cases hcandidate : candidate = point
    · subst candidate
      rw [skipPoint_selected]
      exact
        (Equiv.Perm.SameCycle.refl
          permutation point).apply_left
    · simpa only
        [skipPoint_of_ne
          permutation point hcandidate] using
          (Equiv.Perm.SameCycle.refl
            permutation candidate)

/-- Deleting a moved point preserves the number of permutation orbits. -/
theorem orbitCount_erasePoint_of_moved
    [Fintype α] [DecidableEq α]
    (permutation : Equiv.Perm α) (point : α)
    (hmoved : permutation point ≠ point) :
    orbitCount (erasePoint permutation point) =
      orbitCount permutation :=
  orbitCount_eq_of_orbitQuotient_equiv
    (erasePointOrbitQuotientEquivOfMoved
      permutation point hmoved)

/-- Number of whole permutation orbits lost by deleting one displayed
point: one exactly when that point was a singleton orbit. -/
def erasedOrbitLoss [DecidableEq α]
    (permutation : Equiv.Perm α) (point : α) : ℕ :=
  if permutation point = point then 1 else 0

/-- Uniform one-point orbit-count equation, combining the fixed and moved
branches without hiding the branch condition. -/
theorem orbitCount_erasePoint_add_erasedOrbitLoss
    [Fintype α] [DecidableEq α]
    (permutation : Equiv.Perm α) (point : α) :
    orbitCount (erasePoint permutation point) +
        erasedOrbitLoss permutation point =
      orbitCount permutation := by
  by_cases hfixed : permutation point = point
  · simpa [erasedOrbitLoss, hfixed] using
      orbitCount_erasePoint_add_one_of_fixed
        permutation point hfixed
  · simpa [erasedOrbitLoss, hfixed] using
      orbitCount_erasePoint_of_moved
        permutation point hfixed

/-! ## Two-point deletion -/

/-- Carrier left after deleting two distinct displayed points. -/
abbrev PairSurvivor (first second : α) :=
  {candidate : α //
    candidate ≠ first ∧ candidate ≠ second}

/-- The second point as a survivor of deleting the first. -/
def secondAfterFirst [DecidableEq α]
    {first second : α} (hdistinct : first ≠ second) :
    {candidate : α // candidate ≠ first} :=
  ⟨second, hdistinct.symm⟩

/-- A flat two-point survivor viewed after only the first deletion. -/
def pairSurvivorAfterFirst [DecidableEq α]
    {first second : α}
    (survivor : PairSurvivor first second) :
    {candidate : α // candidate ≠ first} :=
  ⟨survivor.val, survivor.prop.1⟩

/-- Sequentially surviving two one-point deletions is canonically
equivalent to satisfying the two survivor inequalities at once. -/
def nestedPairSurvivorEquiv [DecidableEq α]
    {first second : α} (hdistinct : first ≠ second) :
    {candidate : {value : α // value ≠ first} //
      candidate ≠ secondAfterFirst hdistinct} ≃
      PairSurvivor first second where
  toFun candidate :=
    ⟨candidate.val.val,
      candidate.val.prop,
      fun hequal =>
        candidate.prop
          (Subtype.ext hequal)⟩
  invFun candidate :=
    ⟨⟨candidate.val, candidate.prop.1⟩,
      fun hequal =>
        candidate.prop.2
          (congrArg Subtype.val hequal)⟩
  left_inv candidate := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv candidate := by
    apply Subtype.ext
    rfl

/-- Delete two distinct points sequentially, before flattening the nested
survivor subtype. -/
def erasePairNested [DecidableEq α]
    (permutation : Equiv.Perm α)
    (first second : α) (hdistinct : first ≠ second) :
    Equiv.Perm
      {candidate : {value : α // value ≠ first} //
        candidate ≠ secondAfterFirst hdistinct} :=
  erasePoint
    (erasePoint permutation first)
    (secondAfterFirst hdistinct)

/-- Delete two distinct points and present the result on the flat
two-inequality survivor subtype used by diagram pair gluing. -/
def erasePair [DecidableEq α]
    (permutation : Equiv.Perm α)
    (first second : α) (hdistinct : first ≠ second) :
    Equiv.Perm (PairSurvivor first second) :=
  let flatten :=
    nestedPairSurvivorEquiv hdistinct
  flatten.symm.trans
    ((erasePairNested
      permutation first second hdistinct).trans
        flatten)

/-- The canonical flattening intertwines sequential and flat pair
deletion. -/
theorem nestedPairSurvivorEquiv_intertwines
    [DecidableEq α]
    (permutation : Equiv.Perm α)
    (first second : α) (hdistinct : first ≠ second)
    (candidate :
      {value : {value : α // value ≠ first} //
        value ≠ secondAfterFirst hdistinct}) :
    nestedPairSurvivorEquiv hdistinct
        (erasePairNested
          permutation first second hdistinct candidate) =
      erasePair permutation first second hdistinct
        (nestedPairSurvivorEquiv hdistinct candidate) :=
  rfl

/-- Underlying-value formula for flat two-point deletion, expressed as the
two auditable one-point bypasses from which it is constructed. -/
theorem erasePair_apply_val
    [DecidableEq α]
    (permutation : Equiv.Perm α)
    (first second : α) (hdistinct : first ≠ second)
    (survivor : PairSurvivor first second) :
    (erasePair
        permutation first second hdistinct survivor).val =
      if
          erasePoint permutation first
              (pairSurvivorAfterFirst survivor) =
            secondAfterFirst hdistinct
      then
        (erasePoint permutation first
          (secondAfterFirst hdistinct)).val
      else
        (erasePoint permutation first
          (pairSurvivorAfterFirst survivor)).val := by
  change
    (erasePoint
      (erasePoint permutation first)
      (secondAfterFirst hdistinct)
      ((nestedPairSurvivorEquiv
        hdistinct).symm survivor)).val.val =
      _
  rw [erasePoint_apply_val]
  have hcandidate :
      ((nestedPairSurvivorEquiv
        hdistinct).symm survivor).val =
        pairSurvivorAfterFirst survivor :=
    rfl
  rw [hcandidate]
  split <;> rfl

/-- If a surviving point's image avoids both deleted points, pair deletion
leaves that permutation step unchanged. -/
theorem erasePair_apply_of_image_ne
    [DecidableEq α]
    (permutation : Equiv.Perm α)
    (first second : α) (hdistinct : first ≠ second)
    (survivor : PairSurvivor first second)
    (hneFirst : permutation survivor.val ≠ first)
    (hneSecond : permutation survivor.val ≠ second) :
    erasePair permutation first second hdistinct survivor =
      ⟨permutation survivor.val, hneFirst, hneSecond⟩ := by
  apply Subtype.ext
  rw [erasePair_apply_val]
  have hfirstStage :
      erasePoint permutation first
          (pairSurvivorAfterFirst survivor) =
        ⟨permutation survivor.val, hneFirst⟩ := by
    apply Subtype.ext
    rw [erasePoint_apply_val]
    change
      (if permutation survivor.val = first then
        permutation first
      else permutation survivor.val) =
        permutation survivor.val
    rw [ite_eq_right hneFirst]
  have hstageNe :
      erasePoint permutation first
          (pairSurvivorAfterFirst survivor) ≠
        secondAfterFirst hdistinct := by
    rw [hfirstStage]
    intro hequal
    exact hneSecond
      (congrArg Subtype.val hequal)
  rw [ite_eq_right hstageNe, hfirstStage]

/-- Isolate two displayed points successively on the original carrier. -/
def isolatePair [DecidableEq α]
    (permutation : Equiv.Perm α)
    (first second : α) :
    Equiv.Perm α :=
  isolatePoint (isolatePoint permutation first) second

/-- Away from the isolated point, the full-carrier isolation has the same
bypass formula as one-point deletion. -/
theorem isolatePoint_apply_of_ne
    [DecidableEq α]
    (permutation : Equiv.Perm α)
    (point candidate : α) (hne : candidate ≠ point) :
    isolatePoint permutation point candidate =
      if permutation candidate = point then
        permutation point
      else
        permutation candidate := by
  change
    (erasePoint permutation point
      ⟨candidate, hne⟩).val =
      if permutation candidate = point then
        permutation point
      else
        permutation candidate
  exact
    erasePoint_apply_val permutation point
      ⟨candidate, hne⟩

@[simp]
theorem isolatePair_first
    [DecidableEq α]
    (permutation : Equiv.Perm α)
    (first second : α) (hdistinct : first ≠ second) :
    isolatePair permutation first second first = first := by
  unfold isolatePair
  rw [isolatePoint_apply_of_ne
    (isolatePoint permutation first)
    second first hdistinct]
  rw [isolatePoint_selected]
  rw [ite_eq_right hdistinct]

@[simp]
theorem isolatePair_second
    [DecidableEq α]
    (permutation : Equiv.Perm α)
    (first second : α) :
    isolatePair permutation first second second = second := by
  exact
    isolatePoint_selected
      (isolatePoint permutation first) second

/-- On the survivor carrier, full two-point isolation and flat two-point
deletion have exactly the same underlying action. -/
theorem isolatePair_apply_survivor
    [DecidableEq α]
    (permutation : Equiv.Perm α)
    (first second : α) (hdistinct : first ≠ second)
    (survivor : PairSurvivor first second) :
    isolatePair permutation first second survivor.val =
      (erasePair
        permutation first second hdistinct survivor).val := by
  rw [erasePair_apply_val]
  unfold isolatePair
  rw [isolatePoint_apply_of_ne
    (isolatePoint permutation first)
    second survivor.val survivor.prop.2]
  change
    (if
        isolatePoint permutation first survivor.val =
          second
      then
        isolatePoint permutation first second
      else
        isolatePoint permutation first survivor.val) =
      if
          erasePoint permutation first
              (pairSurvivorAfterFirst survivor) =
            secondAfterFirst hdistinct
      then
        isolatePoint permutation first second
      else
        isolatePoint permutation first survivor.val
  by_cases hstage :
      isolatePoint permutation first survivor.val =
        second
  · rw [ite_eq_left hstage]
    rw [ite_eq_left (by
      apply Subtype.ext
      exact hstage)]
  · rw [ite_eq_right hstage]
    rw [ite_eq_right (by
      intro hequal
      exact hstage
        (congrArg Subtype.val hequal))]

/-- Extend a permutation of the two-point survivor carrier to the original
type, fixing the two excluded points. -/
def extendPairFixed [DecidableEq α]
    (first second : α)
    (permutation : Equiv.Perm (PairSurvivor first second)) :
    Equiv.Perm α :=
  permutation.extendDomain
    (Equiv.refl (PairSurvivor first second))

/-- The fixed extension agrees with the survivor permutation on every
surviving point. -/
theorem extendPairFixed_apply_survivor
    [DecidableEq α]
    (first second : α)
    (permutation : Equiv.Perm (PairSurvivor first second))
    (survivor : PairSurvivor first second) :
    extendPairFixed first second permutation survivor.val =
      (permutation survivor).val := by
  exact
    Equiv.Perm.extendDomain_apply_image
      permutation
      (Equiv.refl (PairSurvivor first second))
      survivor

@[simp]
theorem extendPairFixed_first
    [DecidableEq α]
    (first second : α)
    (permutation : Equiv.Perm (PairSurvivor first second)) :
    extendPairFixed first second permutation first = first := by
  apply Equiv.Perm.extendDomain_apply_not_subtype
  simp

@[simp]
theorem extendPairFixed_second
    [DecidableEq α]
    (first second : α)
    (permutation : Equiv.Perm (PairSurvivor first second)) :
    extendPairFixed first second permutation second = second := by
  apply Equiv.Perm.extendDomain_apply_not_subtype
  simp

/-- Fixed extension respects sequential composition.  This is the narrow
algebraic bridge used to move a survivor face permutation back to the old
carrier before expanding its two deletion operations. -/
theorem extendPairFixed_trans
    [DecidableEq α]
    (first second : α)
    (left right :
      Equiv.Perm (PairSurvivor first second)) :
    extendPairFixed first second (left.trans right) =
      (extendPairFixed first second left).trans
        (extendPairFixed first second right) := by
  exact
    (Equiv.Perm.extendDomain_trans
      (Equiv.refl (PairSurvivor first second))
      left right).symm

/-- Deleting the two added fixed points from a fixed extension recovers the
original survivor permutation exactly. -/
theorem erasePair_extendPairFixed
    [DecidableEq α]
    (first second : α) (hdistinct : first ≠ second)
    (permutation : Equiv.Perm (PairSurvivor first second)) :
    erasePair
        (extendPairFixed first second permutation)
        first second hdistinct =
      permutation := by
  apply Equiv.ext
  intro survivor
  have himage :=
    extendPairFixed_apply_survivor
      first second permutation survivor
  have hneFirst :
      extendPairFixed first second permutation survivor.val ≠
        first := by
    rw [himage]
    exact (permutation survivor).prop.1
  have hneSecond :
      extendPairFixed first second permutation survivor.val ≠
        second := by
    rw [himage]
    exact (permutation survivor).prop.2
  have herased :=
    erasePair_apply_of_image_ne
      (extendPairFixed first second permutation)
      first second hdistinct survivor
      hneFirst hneSecond
  apply Subtype.ext
  calc
    (erasePair
      (extendPairFixed first second permutation)
      first second hdistinct survivor).val =
        extendPairFixed first second permutation survivor.val :=
      congrArg Subtype.val herased
    _ = (permutation survivor).val :=
      himage

/-- Extending a deleted permutation by fixing the two deleted points is
exactly successive full-carrier isolation. -/
theorem extendPairFixed_erasePair
    [DecidableEq α]
    (permutation : Equiv.Perm α)
    (first second : α) (hdistinct : first ≠ second) :
    extendPairFixed first second
        (erasePair permutation first second hdistinct) =
      isolatePair permutation first second := by
  apply Equiv.ext
  intro point
  by_cases hfirst : point = first
  · subst point
    rw [extendPairFixed_first,
      isolatePair_first permutation
        first second hdistinct]
  · by_cases hsecond : point = second
    · subst point
      rw [extendPairFixed_second,
        isolatePair_second]
    · let survivor : PairSurvivor first second :=
        ⟨point, hfirst, hsecond⟩
      change
        extendPairFixed first second
            (erasePair permutation first second hdistinct)
            survivor.val =
          isolatePair permutation first second survivor.val
      rw [extendPairFixed_apply_survivor]
      exact
        (isolatePair_apply_survivor
          permutation first second
          hdistinct survivor).symm

/-- Sequential two-point deletion preserves the original cycle relation on
the twice-surviving points. -/
theorem sameCycle_erasePairNested_iff
    [Fintype α] [DecidableEq α]
    (permutation : Equiv.Perm α)
    (first second : α) (hdistinct : first ≠ second)
    (left right :
      {candidate : {value : α // value ≠ first} //
        candidate ≠ secondAfterFirst hdistinct}) :
    (erasePairNested
        permutation first second hdistinct).SameCycle
        left right ↔
      permutation.SameCycle
        left.val.val right.val.val := by
  change
    (erasePoint
      (erasePoint permutation first)
      (secondAfterFirst hdistinct)).SameCycle
        left right ↔
      permutation.SameCycle
        left.val.val right.val.val
  rw [sameCycle_erasePoint_iff,
    sameCycle_erasePoint_iff]

/-- Flat two-point deletion preserves the original `SameCycle` relation on
surviving points. -/
theorem sameCycle_erasePair_iff
    [Fintype α] [DecidableEq α]
    (permutation : Equiv.Perm α)
    (first second : α) (hdistinct : first ≠ second)
    (left right : PairSurvivor first second) :
    (erasePair
        permutation first second hdistinct).SameCycle
        left right ↔
      permutation.SameCycle left.val right.val := by
  let flatten :=
    nestedPairSurvivorEquiv hdistinct
  let nestedLeft := flatten.symm left
  let nestedRight := flatten.symm right
  have htransport :
      (erasePairNested
          permutation first second hdistinct).SameCycle
          nestedLeft nestedRight ↔
        (erasePair
          permutation first second hdistinct).SameCycle
          (flatten nestedLeft) (flatten nestedRight) :=
    sameCycle_congr flatten
      (nestedPairSurvivorEquiv_intertwines
        permutation first second hdistinct)
      nestedLeft nestedRight
  have hnested :=
    sameCycle_erasePairNested_iff
      permutation first second hdistinct
      nestedLeft nestedRight
  have hleft : flatten nestedLeft = left :=
    flatten.apply_symm_apply left
  have hright : flatten nestedRight = right :=
    flatten.apply_symm_apply right
  rw [hleft, hright] at htransport
  have hleftValue :
      nestedLeft.val.val = left.val := by
    have :=
      congrArg Subtype.val hleft
    exact this
  have hrightValue :
      nestedRight.val.val = right.val := by
    have :=
      congrArg Subtype.val hright
    exact this
  rw [hleftValue, hrightValue] at hnested
  exact htransport.symm.trans hnested

/-- Flattening the nested two-point survivor carrier preserves orbit count. -/
theorem orbitCount_erasePair_eq_nested
    [Fintype α] [DecidableEq α]
    (permutation : Equiv.Perm α)
    (first second : α) (hdistinct : first ≠ second) :
    orbitCount
        (erasePair permutation first second hdistinct) =
      orbitCount
        (erasePairNested
          permutation first second hdistinct) := by
  symm
  exact
    orbitCount_conj_equiv
      (nestedPairSurvivorEquiv hdistinct)
      (nestedPairSurvivorEquiv_intertwines
        permutation first second hdistinct)

/-- Exact two-point deletion equation.

The first loss tests whether `first` was a singleton orbit originally.  The
second tests whether `second` is a singleton after the first deletion.  This
sequential form covers fixed points, a deleted two-cycle, and points on
longer cycles without an implicit regularity assumption. -/
theorem orbitCount_erasePair_add_losses
    [Fintype α] [DecidableEq α]
    (permutation : Equiv.Perm α)
    (first second : α) (hdistinct : first ≠ second) :
    orbitCount
        (erasePair permutation first second hdistinct) +
        erasedOrbitLoss
          (erasePoint permutation first)
          (secondAfterFirst hdistinct) +
        erasedOrbitLoss permutation first =
      orbitCount permutation := by
  have hsecond :=
    orbitCount_erasePoint_add_erasedOrbitLoss
      (erasePoint permutation first)
      (secondAfterFirst hdistinct)
  have hfirst :=
    orbitCount_erasePoint_add_erasedOrbitLoss
      permutation first
  change
    orbitCount
        (erasePairNested
          permutation first second hdistinct) +
        erasedOrbitLoss
          (erasePoint permutation first)
          (secondAfterFirst hdistinct) =
      orbitCount (erasePoint permutation first) at hsecond
  rw [orbitCount_erasePair_eq_nested
    permutation first second hdistinct]
  change
    orbitCount
        (erasePairNested
          permutation first second hdistinct) +
        erasedOrbitLoss
          (erasePoint permutation first)
          (secondAfterFirst hdistinct) +
        erasedOrbitLoss permutation first =
      orbitCount permutation
  omega

/-- Adding two displayed fixed points increases orbit count by exactly two. -/
theorem orbitCount_extendPairFixed
    [Fintype α] [DecidableEq α]
    (first second : α) (hdistinct : first ≠ second)
    (permutation : Equiv.Perm (PairSurvivor first second)) :
    orbitCount permutation + 2 =
      orbitCount (extendPairFixed first second permutation) := by
  let extension :=
    extendPairFixed first second permutation
  have hsecondFixed :
      erasePoint extension first
          (secondAfterFirst hdistinct) =
        secondAfterFirst hdistinct := by
    apply Subtype.ext
    rw [erasePoint_apply_val]
    change
      (if extension second = first then
        extension first
      else extension second) =
        second
    rw [show extension second = second by
      exact extendPairFixed_second
        first second permutation]
    rw [ite_eq_right hdistinct.symm]
  have hcount :=
    orbitCount_erasePair_add_losses
      extension first second hdistinct
  rw [erasePair_extendPairFixed
      first second hdistinct permutation] at hcount
  simp only [erasedOrbitLoss] at hcount
  rw [ite_eq_left hsecondFixed] at hcount
  rw [ite_eq_left (extendPairFixed_first
    first second permutation)] at hcount
  omega

end Undec.Core.Holant.Source.Permutation
