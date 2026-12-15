module

public import Undec.Core.Holant.Source.PermutationNonloopEdgeRotation

/-!
# Face-permutation identity for contracting one paired edge

The survivor vertex rotation is obtained by splicing the two endpoint
cycles and deleting their paired darts. Its product with the restricted
edge pairing should equal direct two-dart deletion of the old face
permutation. The full-carrier identity below isolates the algebraic
core of that comparison.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.Permutation

variable {α : Type*} [DecidableEq α]

/-- On a dart away from `first`, the joined rotation bypasses `first`
and reaches the old rotation of `first` from `second`. -/
private theorem isolatePoint_joined_at_second
    (rotation : Equiv.Perm α)
    (first second : α) (hdistinct : first ≠ second)
    (hfirstMoved : rotation first ≠ first) :
    isolatePoint (rotation * Equiv.swap first second) first second =
      rotation first := by
  rw [isolatePoint_apply_of_ne _ first second hdistinct.symm]
  simp [Equiv.Perm.mul_apply, hfirstMoved]

/-- The analogous bypass in the old face permutation. -/
private theorem isolatePoint_face_at_second
    (rotation pairing : Equiv.Perm α)
    (first second : α) (hdistinct : first ≠ second)
    (hpair : pairing first = second)
    (hinvolutive : Function.Involutive pairing)
    (hfirstMoved : rotation first ≠ first) :
    isolatePoint (rotation * pairing) first second =
      rotation first := by
  have hback : pairing second = first := by
    rw [← hpair]
    exact hinvolutive first
  rw [isolatePoint_apply_of_ne _ first second hdistinct.symm]
  simp [Equiv.Perm.mul_apply, hback, hfirstMoved]

/-- Before restriction to surviving darts, splicing the endpoint
rotation and untying its selected edge pair gives the same face
permutation as directly bypassing both edge darts in the old face.
This is the finite-permutation contraction identity. -/
theorem isolatePair_joined_mul_unpaired_eq_isolatePair_face
    (rotation pairing : Equiv.Perm α)
    (first second : α) (hdistinct : first ≠ second)
    (hpair : pairing first = second)
    (hinvolutive : Function.Involutive pairing)
    (hfirstMoved : rotation first ≠ first) :
    isolatePair (rotation * Equiv.swap first second) first second *
        (Equiv.swap first second * pairing) =
      isolatePair (rotation * pairing) first second := by
  have hjoinedA :
      (rotation * Equiv.swap first second) first = rotation second := by
    simp [Equiv.Perm.mul_apply]
  have hfaceA : (rotation * pairing) first = rotation second := by
    simp [Equiv.Perm.mul_apply, hpair]
  have hjoinedB := isolatePoint_joined_at_second rotation first second
    hdistinct hfirstMoved
  have hfaceB := isolatePoint_face_at_second rotation pairing first second
    hdistinct hpair hinvolutive hfirstMoved
  change
    (Equiv.swap second
        (isolatePoint (rotation * Equiv.swap first second) first second) *
      (Equiv.swap first
        ((rotation * Equiv.swap first second) first) *
        (rotation * Equiv.swap first second))) *
      (Equiv.swap first second * pairing) =
    Equiv.swap second
        (isolatePoint (rotation * pairing) first second) *
      (Equiv.swap first ((rotation * pairing) first) *
        (rotation * pairing))
  rw [hjoinedA, hfaceA, hjoinedB, hfaceB]
  simp only [mul_assoc]
  rw [← mul_assoc (Equiv.swap first second), Equiv.swap_mul_self, one_mul]

/-- On the actual survivor carrier, the contracted vertex rotation
times the restricted pairing is exactly direct deletion of the old
face permutation. This equality carries the face-orbit problem to the
existing two-point deletion calculus. -/
theorem erasePair_joined_mul_paired_eq_erasePair_face
    (rotation pairing : Equiv.Perm α)
    (first second : α) (hdistinct : first ≠ second)
    (hpair : pairing first = second)
    (hinvolutive : Function.Involutive pairing)
    (hfirstMoved : rotation first ≠ first) :
    erasePair (rotation * Equiv.swap first second)
        first second hdistinct *
      erasePair pairing first second hdistinct =
    erasePair (rotation * pairing) first second hdistinct := by
  apply Equiv.ext
  intro survivor
  apply Subtype.ext
  let joined := rotation * Equiv.swap first second
  let face := rotation * pairing
  have hpaired :
      (erasePair pairing first second hdistinct survivor).val =
        pairing survivor.val :=
    erasePair_paired_apply_val pairing first second hdistinct hpair
      hinvolutive survivor
  have hsurvives :=
    pairedSurvivor_image_ne pairing first second hpair hinvolutive survivor
  have he := congrArg (fun permutation : Equiv.Perm α =>
      permutation survivor.val)
    (isolatePair_joined_mul_unpaired_eq_isolatePair_face
      rotation pairing first second hdistinct hpair hinvolutive
      hfirstMoved)
  have hswap :
      (Equiv.swap first second * pairing) survivor.val =
        pairing survivor.val := by
    simp [Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne hsurvives.1 hsurvives.2]
  change
    (erasePair joined first second hdistinct
      (erasePair pairing first second hdistinct survivor)).val =
    (erasePair face first second hdistinct survivor).val
  rw [← isolatePair_apply_survivor joined first second hdistinct
    (erasePair pairing first second hdistinct survivor),
    ← isolatePair_apply_survivor face first second hdistinct survivor,
    hpaired]
  simpa only [Equiv.Perm.mul_apply, hswap] using he

variable [Fintype α]

/-- Contracting a non-loop paired edge preserves the number of face
orbits whenever the contracted vertex retains a dart. This includes
bridges, parallel edges, and disconnected ambient systems. -/
theorem orbitCount_erasePair_face_of_nonloop
    (rotation pairing : Equiv.Perm α)
    (first second : α) (hdistinct : first ≠ second)
    (hpair : pairing first = second)
    (hinvolutive : Function.Involutive pairing)
    (hseparate : ¬ rotation.SameCycle first second)
    (hnonempty :
      rotation first ≠ first ∨ rotation second ≠ second) :
    orbitCount
        (erasePair (rotation * pairing) first second hdistinct) =
      orbitCount (rotation * pairing) := by
  let face := rotation * pairing
  have hback : pairing second = first := by
    rw [← hpair]
    exact hinvolutive first
  have hfaceFirst : face first = rotation second := by
    simp [face, Equiv.Perm.mul_apply, hpair]
  have hfaceSecond : face second = rotation first := by
    simp [face, Equiv.Perm.mul_apply, hback]
  have hfirstCycle : rotation.SameCycle first (rotation first) := by
    exact (Equiv.Perm.sameCycle_apply_right).mpr
      (Equiv.Perm.SameCycle.refl rotation first)
  have hsecondCycle : rotation.SameCycle second (rotation second) := by
    exact (Equiv.Perm.sameCycle_apply_right).mpr
      (Equiv.Perm.SameCycle.refl rotation second)
  have hfirstNotSecond : rotation first ≠ second := by
    intro heq
    exact hseparate (heq ▸ hfirstCycle)
  have hsecondNotFirst : rotation second ≠ first := by
    intro heq
    exact hseparate ((heq ▸ hsecondCycle).symm)
  have hfirstMoved : face first ≠ first := by
    rw [hfaceFirst]
    exact hsecondNotFirst
  have hsecondMoved :
      erasePoint face first
          (secondAfterFirst hdistinct) ≠
        secondAfterFirst hdistinct := by
    intro hfixed
    have hval := congrArg Subtype.val hfixed
    rw [erasePoint_apply_val] at hval
    change (if face second = first then face first else face second) =
      second at hval
    rw [hfaceSecond, hfaceFirst] at hval
    by_cases hfirstFixed : rotation first = first
    · simp [hfirstFixed] at hval
      rcases hnonempty with h | h
      · exact h hfirstFixed
      · exact h hval
    · simp [hfirstFixed] at hval
      exact hfirstNotSecond hval
  exact orbitCount_erasePair_of_both_moved face first second hdistinct
    hfirstMoved hsecondMoved

/-- Exact face-orbit preservation for the survivor contraction product,
under a nontrivial source cycle at `first` so that the checked full-
carrier splice identity applies. -/
theorem orbitCount_joined_paired_face_of_nonloop
    (rotation pairing : Equiv.Perm α)
    (first second : α) (hdistinct : first ≠ second)
    (hpair : pairing first = second)
    (hinvolutive : Function.Involutive pairing)
    (hseparate : ¬ rotation.SameCycle first second)
    (hfirstMoved : rotation first ≠ first) :
    orbitCount
        (erasePair (rotation * Equiv.swap first second)
            first second hdistinct *
          erasePair pairing first second hdistinct) =
      orbitCount (rotation * pairing) := by
  rw [erasePair_joined_mul_paired_eq_erasePair_face
    rotation pairing first second hdistinct hpair hinvolutive
    hfirstMoved]
  exact orbitCount_erasePair_face_of_nonloop rotation pairing
    first second hdistinct hpair hinvolutive hseparate
    (Or.inl hfirstMoved)

end Undec.Core.Holant.Source.Permutation
