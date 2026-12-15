module

public import Undec.Core.Holant.Diagram.OrderedGadget
public import Undec.Core.Holant.Source.OrbitCountInvolution
public import Undec.Core.Holant.Source.OrbitCountRotation
public import Undec.Core.Holant.Source.MapComponentReachability
public import Undec.Core.Holant.Source.CanonicalMapPermutations
public import Undec.Core.Holant.Source.PermutationWalk
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Tactic.FinCases

/-!
# Numeric corollas of arbitrary arity

The boundary order is reversed around the outer vertex so that the radial
edges can be drawn without crossings. The tensor ports are correspondingly
reversed in the vertex signature, preserving the external tensor order.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram

namespace ShapeCode

/-- One arity-`n` tensor vertex with a planar radial boundary matching. -/
@[reducible]
def corolla (n : ℕ) : ShapeCode where
  flagCount := n + n
  vertexCount := 1
  boundaryCount := n
  attach := Fin.addCases
    (fun _ => Sum.inl 0)
    (fun boundary => Sum.inr (Fin.rev boundary))
  pairing := Fin.addCases
    (fun port => Fin.natAdd n port)
    (fun boundary => Fin.castAdd n boundary)
  arity := fun _ => n
  portFlag := fun _ port => Fin.castAdd n port
  boundaryFlag := fun boundary => Fin.natAdd n (Fin.rev boundary)
  circles := 0

private theorem corolla_pairing_castAdd (n : ℕ) (port : Fin n) :
    (corolla n).pairing (Fin.castAdd n port) =
      Fin.natAdd n port := by
  simp only [corolla, Fin.addCases_left]

private theorem corolla_pairing_natAdd (n : ℕ) (boundary : Fin n) :
    (corolla n).pairing (Fin.natAdd n boundary) =
      Fin.castAdd n boundary := by
  simp only [corolla, Fin.addCases_right]

private theorem corolla_attach_castAdd (n : ℕ) (port : Fin n) :
    (corolla n).attach (Fin.castAdd n port) = Sum.inl (0 : Fin 1) := by
  simp only [corolla, Fin.addCases_left]

private theorem corolla_attach_natAdd (n : ℕ) (boundary : Fin n) :
    (corolla n).attach (Fin.natAdd n boundary) =
      Sum.inr (Fin.rev boundary) := by
  simp only [corolla, Fin.addCases_right]

/-- The radial tables have an involutive, fixed-point-free pairing and
enumerate every attached flag exactly once. -/
theorem corolla_wellFormed (n : ℕ) : (corolla n).WellFormed := by
  constructor
  · intro flag
    refine Fin.addCases ?_ ?_ flag
    · intro port
      rw [corolla_pairing_castAdd, corolla_pairing_natAdd]
    · intro boundary
      rw [corolla_pairing_natAdd, corolla_pairing_castAdd]
  · intro flag
    refine Fin.addCases ?_ ?_ flag
    · intro port h
      rw [corolla_pairing_castAdd] at h
      have hdisjoint :
          Fin.natAdd n port ≠ Fin.castAdd n port := by
        intro heq
        have hval := congrArg Fin.val heq
        change n + port.val = port.val at hval
        omega
      exact hdisjoint h
    · intro boundary h
      rw [corolla_pairing_natAdd] at h
      have hdisjoint :
          Fin.castAdd n boundary ≠ Fin.natAdd n boundary := by
        intro heq
        have hval := congrArg Fin.val heq
        change boundary.val = n + boundary.val at hval
        omega
      exact hdisjoint h
  · intro vertex port
    fin_cases vertex
    exact corolla_attach_castAdd n port
  · intro vertex
    change Function.Injective (Fin.castAdd n)
    exact Fin.castAdd_injective n n
  · intro vertex flag
    fin_cases vertex
    refine Fin.addCases ?_ ?_ flag
    · intro port h
      exact ⟨port, rfl⟩
    · intro boundary h
      rw [corolla_attach_natAdd] at h
      exact (Sum.inr_ne_inl h).elim
  · intro boundary
    change (corolla n).attach (Fin.natAdd n (Fin.rev boundary)) =
      Sum.inr boundary
    rw [corolla_attach_natAdd, Fin.rev_rev]
  · intro boundary flag
    refine Fin.addCases ?_ ?_ flag
    · intro port h
      rw [corolla_attach_castAdd] at h
      exact (Sum.inl_ne_inr h).elim
    · intro oldBoundary h
      have hrev : Fin.rev oldBoundary = boundary := by
        exact Sum.inr.inj ((corolla_attach_natAdd n oldBoundary).symm.trans h)
      have hold : oldBoundary = Fin.rev boundary := by
        rw [← hrev, Fin.rev_rev]
      exact congrArg (Fin.natAdd n) hold

@[simp]
theorem corolla_itemCount (n : ℕ) :
    (corolla n).itemCount = 4 * n + 1 := by
  change n + n + 1 + n + (∑ _vertex : Fin 1, n) + 0 = 4 * n + 1
  simp
  omega

/-- Canonical rotation at the tensor vertex follows the predecessor of the
declared tensor port order. -/
theorem canonicalRotation_corolla_port (n : ℕ) (port : Fin n) :
    Source.canonicalRotation (corolla n) (corolla_wellFormed n)
        (Fin.castAdd n port) =
      Fin.castAdd n ((finRotate n).symm port) := by
  exact Source.canonicalRotation_port
    (corolla n) (corolla_wellFormed n) (0 : Fin 1) port

private theorem rev_finRotate_symm_rev (n : ℕ) (port : Fin n) :
    Fin.rev ((finRotate n).symm (Fin.rev port)) =
      finRotate n port := by
  haveI : NeZero n := port.neZero
  rw [finRotate_symm_apply, Fin.rev_sub, Fin.rev_rev,
    finRotate_apply]

/-- The reversed boundary table makes its physical rotation run opposite
to the tensor vertex's physical rotation. -/
theorem canonicalRotation_corolla_outer (n : ℕ)
    (physical : Fin n) :
    Source.canonicalRotation (corolla n) (corolla_wellFormed n)
        (Fin.natAdd n physical) =
      Fin.natAdd n (finRotate n physical) := by
  have h := Source.canonicalRotation_boundary
    (corolla n) (corolla_wellFormed n) (Fin.rev physical)
  simpa only [Fin.rev_rev,
    rev_finRotate_symm_rev] using h

/-- The face step from a tensor flag crosses its edge and then rotates
around the outer boundary vertex. -/
theorem canonicalMap_corolla_face_castAdd (n : ℕ)
    (port : Fin n) :
    (Source.canonicalMap (corolla n)
      (corolla_wellFormed n)).faceRotation
        (Fin.castAdd n port) =
      Fin.natAdd n (finRotate n port) := by
  change
    Source.canonicalRotation (corolla n) (corolla_wellFormed n)
        ((corolla n).pairing (Fin.castAdd n port)) = _
  rw [corolla_pairing_castAdd, canonicalRotation_corolla_outer]

/-- The face step from an outer flag crosses its edge and then rotates at
the tensor vertex. -/
theorem canonicalMap_corolla_face_natAdd (n : ℕ)
    (physical : Fin n) :
    (Source.canonicalMap (corolla n)
      (corolla_wellFormed n)).faceRotation
        (Fin.natAdd n physical) =
      Fin.castAdd n ((finRotate n).symm physical) := by
  change
    Source.canonicalRotation (corolla n) (corolla_wellFormed n)
        ((corolla n).pairing (Fin.natAdd n physical)) = _
  rw [corolla_pairing_natAdd, canonicalRotation_corolla_port]

/-- Every face of the radial corolla consists of one tensor flag and one
outer flag. -/
theorem canonicalMap_corolla_face_involutive (n : ℕ) :
    Function.Involutive
      (Source.canonicalMap (corolla n)
        (corolla_wellFormed n)).faceRotation := by
  intro flag
  refine Fin.addCases ?_ ?_ flag
  · intro port
    rw [canonicalMap_corolla_face_castAdd,
      canonicalMap_corolla_face_natAdd]
    exact congrArg (Fin.castAdd n)
      ((finRotate n).symm_apply_apply port)
  · intro physical
    rw [canonicalMap_corolla_face_natAdd,
      canonicalMap_corolla_face_castAdd]
    exact congrArg (Fin.natAdd n)
      ((finRotate n).apply_symm_apply physical)

/-- The radial corolla has one two-dart face per edge, including zero
faces in the empty case. -/
theorem canonicalMap_corolla_faceCount (n : ℕ) :
    (Source.canonicalMap (corolla n)
      (corolla_wellFormed n)).faceCount = n := by
  classical
  let face : Fin (n + n) → Fin (n + n) :=
    (Source.canonicalMap (corolla n)
      (corolla_wellFormed n)).faceRotation
  have hface : Function.Involutive face :=
    canonicalMap_corolla_face_involutive n
  have hfilter :
      ((Finset.univ : Finset (Fin (n + n))).filter
        (fun flag => Source.MapCode.isOrbitMin face flag)) =
          Finset.univ.image (Fin.castAdd n) := by
    ext flag
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image]
    refine Fin.addCases ?_ ?_ flag
    · intro port
      constructor
      · intro _
        exact ⟨port, rfl⟩
      · intro _
        apply (Source.MapCode.isOrbitMin_iff_le_of_involutive
          face hface (Fin.castAdd n port)).mpr
        have hleft : face (Fin.castAdd n port) =
            Fin.natAdd n (finRotate n port) :=
          canonicalMap_corolla_face_castAdd n port
        rw [hleft]
        have hbound := port.isLt
        change port.val ≤ n + (finRotate n port).val
        omega
    · intro physical
      have hnot :
          Source.MapCode.isOrbitMin face
            (Fin.natAdd n physical) ≠ true := by
        intro hminimum
        have hle :=
          (Source.MapCode.isOrbitMin_iff_le_of_involutive
            face hface
            (Fin.natAdd n physical)).mp hminimum
        have hright : face (Fin.natAdd n physical) =
            Fin.castAdd n ((finRotate n).symm physical) :=
          canonicalMap_corolla_face_natAdd n physical
        rw [hright] at hle
        have hbound := ((finRotate n).symm physical).isLt
        change n + physical.val ≤
          ((finRotate n).symm physical).val at hle
        omega
      constructor
      · intro hminimum
        exact (hnot hminimum).elim
      · rintro ⟨port, heq⟩
        have hval := congrArg Fin.val heq
        have hbound := port.isLt
        change port.val = n + physical.val at hval
        omega
  change
    ((Finset.univ : Finset (Fin (n + n))).filter
      (fun flag => Source.MapCode.isOrbitMin face flag)).card = n
  rw [hfilter]
  rw [Finset.card_image_of_injective _ (Fin.castAdd_injective n n)]
  simp

/-- The two nonempty radial vertex rotations are cyclic. At arity zero
there are no darts, so neither isolated vertex is counted by the map. -/
theorem canonicalMap_corolla_vertexCount (n : ℕ) :
    (Source.canonicalMap (corolla n)
      (corolla_wellFormed n)).vertexCount =
        if n = 0 then 0 else 2 := by
  let rotationSum : Equiv.Perm (Fin n ⊕ Fin n) :=
    Equiv.Perm.sumCongr ((finRotate n)⁻¹) (finRotate n)
  let split : Fin (n + n) ≃ Fin n ⊕ Fin n :=
    (finSumFinEquiv : Fin n ⊕ Fin n ≃ Fin (n + n)).symm
  have hintertwines (flag : Fin (n + n)) :
      split (Source.canonicalRotation
          (corolla n) (corolla_wellFormed n) flag) =
        rotationSum (split flag) := by
    refine Fin.addCases ?_ ?_ flag
    · intro port
      rw [canonicalRotation_corolla_port]
      simp only [split, finSumFinEquiv_symm_apply_castAdd]
      rfl
    · intro physical
      rw [canonicalRotation_corolla_outer]
      simp only [split, finSumFinEquiv_symm_apply_natAdd]
      rfl
  calc
    (Source.canonicalMap (corolla n)
      (corolla_wellFormed n)).vertexCount =
        Source.Permutation.orbitCount
          (Source.canonicalRotation
            (corolla n) (corolla_wellFormed n)) := by
      exact Source.Permutation.countOrbits_eq_orbitCount
        _ _ (fun _ => rfl)
    _ = Source.Permutation.orbitCount rotationSum :=
      Source.Permutation.orbitCount_conj_equiv
        split hintertwines
    _ = Source.Permutation.orbitCount ((finRotate n)⁻¹) +
        Source.Permutation.orbitCount (finRotate n) :=
      Source.Permutation.orbitCount_sumCongr _ _
    _ = if n = 0 then 0 else 2 := by
      rw [Source.Permutation.orbitCount_finRotate_symm,
        Source.Permutation.orbitCount_finRotate]
      split_ifs <;> omega

private theorem corolla_component_castAdd (n : ℕ)
    (first second : Fin n) :
    Relation.EqvGen
        (Source.canonicalMap (corolla n)
          (corolla_wellFormed n)).ComponentStep
        (Fin.castAdd n first) (Fin.castAdd n second) := by
  have hcycle :=
    Source.Permutation.finRotate_symm_sameCycle first second
  have hwalk :=
    (Source.Permutation.eqvGen_orbitStep_iff_sameCycle
      ((finRotate n)⁻¹) first second).mpr hcycle
  apply Source.Permutation.eqvGen_map_of_rel
    (Fin.castAdd n) (fun source target hstep => ?_) hwalk
  apply Relation.EqvGen.rel
  left
  change Source.canonicalRotation (corolla n)
      (corolla_wellFormed n) (Fin.castAdd n source) =
        Fin.castAdd n target
  rw [canonicalRotation_corolla_port]
  exact congrArg (Fin.castAdd n) hstep

private theorem corolla_component_natAdd (n : ℕ)
    (first second : Fin n) :
    Relation.EqvGen
        (Source.canonicalMap (corolla n)
          (corolla_wellFormed n)).ComponentStep
        (Fin.natAdd n first) (Fin.natAdd n second) := by
  have hcycle :=
    Source.Permutation.finRotate_sameCycle first second
  have hwalk :=
    (Source.Permutation.eqvGen_orbitStep_iff_sameCycle
      (finRotate n) first second).mpr hcycle
  apply Source.Permutation.eqvGen_map_of_rel
    (Fin.natAdd n) (fun source target hstep => ?_) hwalk
  apply Relation.EqvGen.rel
  left
  change Source.canonicalRotation (corolla n)
      (corolla_wellFormed n) (Fin.natAdd n source) =
        Fin.natAdd n target
  rw [canonicalRotation_corolla_outer]
  exact congrArg (Fin.natAdd n) hstep

/-- For positive arity, all radial darts belong to one component. -/
theorem canonicalMap_corolla_connected (n : ℕ) (hn : 0 < n) :
    (Source.canonicalMap (corolla n)
      (corolla_wellFormed n)).Connected := by
  let code := Source.canonicalMap (corolla n)
    (corolla_wellFormed n)
  let first : Fin n := ⟨0, hn⟩
  have hfromFirst (flag : Fin (n + n)) :
      Relation.EqvGen code.ComponentStep
        (Fin.castAdd n first) flag := by
    refine Fin.addCases ?_ ?_ flag
    · intro port
      exact corolla_component_castAdd n first port
    · intro physical
      have hleft := corolla_component_castAdd n first physical
      have hedge : Relation.EqvGen code.ComponentStep
          (Fin.castAdd n physical) (Fin.natAdd n physical) := by
        apply Relation.EqvGen.rel
        right
        exact corolla_pairing_castAdd n physical
      exact Relation.EqvGen.trans _ _ _ hleft hedge
  intro source target
  apply (code.mem_reachableFrom_iff_eqvGen
    (Source.ShapeCode.canonicalMap_wellFormed
      (corolla n) (corolla_wellFormed n)) source target).mpr
  exact Relation.EqvGen.trans _ _ _
    (Relation.EqvGen.symm _ _ (hfromFirst source))
    (hfromFirst target)

/-- The empty radial code has no dart components; every positive-arity
radial code has one. -/
theorem canonicalMap_corolla_componentCount (n : ℕ) :
    (Source.canonicalMap (corolla n)
      (corolla_wellFormed n)).componentCount =
        if n = 0 then 0 else 1 := by
  by_cases hn : n = 0
  · subst n
    classical
    simp [Source.MapCode.componentCount]
    intro flag
    exact Fin.elim0 flag
  · have hpositive : 0 < n := Nat.pos_of_ne_zero hn
    have hconnected := canonicalMap_corolla_connected n hpositive
    have hdarts : 0 < n + n := by omega
    rw [Source.MapCode.componentCount_eq_one_of_connected
      _ hconnected hdarts]
    simp [hn]

/-- The canonical radial map has total genus zero at every arity,
including the empty map. -/
theorem canonicalMap_corolla_hasTotalGenus_zero (n : ℕ) :
    (Source.canonicalMap (corolla n)
      (corolla_wellFormed n)).HasTotalGenus 0 := by
  constructor
  · exact Source.ShapeCode.canonicalMap_wellFormed
      (corolla n) (corolla_wellFormed n)
  · rw [Source.MapCode.eulerCharacteristic,
      canonicalMap_corolla_vertexCount,
      canonicalMap_corolla_faceCount,
      canonicalMap_corolla_componentCount]
    simp only [Source.MapCode.edgeCount]
    change ((if n = 0 then 0 else 2 : ℕ) : ℤ) + (n : ℤ) -
      (((n + n) / 2 : ℕ) : ℤ) =
        2 * ((if n = 0 then 0 else 1 : ℕ) : ℤ) - 2 * (0 : ℤ)
    by_cases hn : n = 0
    · subst n
      norm_num
    · simp only [ite_eq_right hn]
      omega

end ShapeCode

namespace OrderedGadget

universe u

/-- An arbitrary tensor as a typed numeric corolla. -/
def corolla {R : Type u} (domainCardinality arity : ℕ)
    (tensor : (Fin arity → Domain domainCardinality) → R) :
    OrderedGadget R domainCardinality arity where
  shape := ShapeCode.corolla arity
  boundaryCount_eq := rfl
  wellFormed := ShapeCode.corolla_wellFormed arity
  signature := fun _ inputs => tensor (fun port => inputs (Fin.rev port))

@[simp]
theorem corolla_itemCount {R : Type u}
    (domainCardinality arity : ℕ)
    (tensor : (Fin arity → Domain domainCardinality) → R) :
    (corolla domainCardinality arity tensor).itemCount = 4 * arity + 1 := by
  exact ShapeCode.corolla_itemCount arity

/-- Every tensor has a componentwise outer-plane numeric corolla,
including nullary tensors. -/
theorem corolla_isComponentwiseOuterPlane {R : Type u}
    (domainCardinality arity : ℕ)
    (tensor : (Fin arity → Domain domainCardinality) → R) :
    (corolla domainCardinality arity tensor).IsComponentwiseOuterPlane := by
  exact ShapeCode.canonicalMap_corolla_hasTotalGenus_zero arity

/-- The numeric corolla evaluates to its assigned tensor in the given port
order, including arity zero and an empty domain. -/
theorem evaluate_corolla {R : Type u} [CommSemiring R]
    (domainCardinality arity : ℕ)
    (tensor : (Fin arity → Domain domainCardinality) → R)
    (assignment : Fin arity → Domain domainCardinality) :
    (corolla domainCardinality arity tensor).evaluate assignment =
      tensor assignment := by
  classical
  let gadget := corolla domainCardinality arity tensor
  let diagram := gadget.shape.denote gadget.wellFormed gadget.signature
  let values : Fin (arity + arity) → Domain domainCardinality :=
    Fin.addCases (fun port => assignment (Fin.rev port))
      (fun physical => assignment (Fin.rev physical))
  have hvaluesLeft (port : Fin arity) :
      values (Fin.castAdd arity port) =
        assignment (Fin.rev port) := by
    exact Fin.addCases_left port
  have hvaluesRight (physical : Fin arity) :
      values (Fin.natAdd arity physical) =
        assignment (Fin.rev physical) := by
    exact Fin.addCases_right physical
  have hboundary : assignment ∘ gadget.boundaryEquiv = assignment := by
    funext boundary
    rfl
  have hcompatible
      (test : Fin (arity + arity) → Domain domainCardinality) :
      diagram.Compatible test assignment ↔ test = values := by
    change
      ((∀ flag : Fin (arity + arity),
        test ((ShapeCode.corolla arity).pairing flag) = test flag) ∧
        ∀ boundary : Fin arity,
          test ((ShapeCode.corolla arity).boundaryFlag boundary) =
            assignment boundary) ↔ test = values
    constructor
    · rintro ⟨hpair, houter⟩
      funext flag
      refine Fin.addCases ?_ ?_ flag
      · intro port
        have hp := hpair (Fin.castAdd arity port)
        rw [ShapeCode.corolla_pairing_castAdd] at hp
        rw [hvaluesLeft]
        have hb : test (Fin.natAdd arity port) =
            assignment (Fin.rev port) := by
          simpa [ShapeCode.corolla, Fin.rev_rev] using
            houter (Fin.rev port)
        exact hp.symm.trans hb
      · intro physical
        have hb : test (Fin.natAdd arity physical) =
            assignment (Fin.rev physical) := by
          simpa [ShapeCode.corolla, Fin.rev_rev] using
            houter (Fin.rev physical)
        rw [hvaluesRight]
        exact hb
    · intro h
      subst test
      constructor
      · intro flag
        refine Fin.addCases ?_ ?_ flag
        · intro port
          rw [ShapeCode.corolla_pairing_castAdd,
            hvaluesRight, hvaluesLeft]
        · intro physical
          rw [ShapeCode.corolla_pairing_natAdd,
            hvaluesLeft, hvaluesRight]
      · intro boundary
        change values (Fin.natAdd arity (Fin.rev boundary)) =
          assignment boundary
        rw [hvaluesRight, Fin.rev_rev]
  have hweight : diagram.assignmentWeight values =
      tensor assignment := by
    change
      (∏ _vertex : Fin 1,
        tensor (fun port : Fin arity =>
          values (Fin.castAdd arity (Fin.rev port)))) =
        tensor assignment
    rw [Fin.prod_univ_one]
    congr 1
    funext port
    rw [hvaluesLeft, Fin.rev_rev]
  unfold OrderedGadget.evaluate
  rw [hboundary]
  change diagram.evaluate assignment = tensor assignment
  unfold HalfEdge.evaluate
  calc
    _ = ∑ test : Fin (arity + arity) → Domain domainCardinality,
        if test = values then tensor assignment else 0 := by
      apply Finset.sum_congr rfl
      intro test _
      by_cases h : test = values
      · subst test
        have hc : diagram.Compatible values assignment :=
          (hcompatible values).mpr rfl
        simp only [ite_eq_left hc, hweight]
        change (domainCardinality : R) ^ 0 * tensor assignment =
          tensor assignment
        simp
      · have hc : ¬ diagram.Compatible test assignment := by
          intro hc
          exact h ((hcompatible test).mp hc)
        simp only [ite_eq_right hc]
        split_ifs with h'
        · exact (h h').elim
        · rfl
    _ = tensor assignment := by simp

end OrderedGadget

end Undec.Core.Holant.Diagram
