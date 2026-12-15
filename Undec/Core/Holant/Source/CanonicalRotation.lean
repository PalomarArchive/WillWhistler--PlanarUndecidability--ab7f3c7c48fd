module

public import Undec.Core.Holant.Source.EmbeddedComponents
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Canonical rotations from ordered shape tables

A well-formed `ShapeCode` already partitions every flag into exactly one
ordered tensor port or one ordered boundary position.  Consequently its
counterclockwise predecessor rotation is not extra mathematical data: it is
the conjugate of cyclic predecessor on those ordered slots.

This module makes that fact explicit.  It constructs the slot/flag
equivalence, the canonical embedded shape, and the uniqueness theorem for
any well-formed embedded rotation.  Later source-preserving diagram
operations can therefore focus on pairing and face/genus behaviour rather
than carrying duplicate local-rotation choices.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

open Undec.Core.Holant.Diagram

/-- Every flag slot is either an ordered port of an internal vertex or an
ordered position at the distinguished boundary vertex. -/
abbrev FlagSlot (code : ShapeCode) :=
  (Σ vertex : Fin code.vertexCount,
    Fin (code.arity vertex)) ⊕
      Fin code.boundaryCount

/-- The flag occupying an internal or boundary slot. -/
def flagOfSlot (code : ShapeCode) :
    FlagSlot code → Fin code.flagCount
  | Sum.inl ⟨vertex, port⟩ =>
      code.portFlag vertex port
  | Sum.inr boundary =>
      code.boundaryFlag boundary

/-- Distinct ordered slots contain distinct flags. -/
theorem flagOfSlot_injective
    (code : ShapeCode)
    (hwellFormed : code.WellFormed) :
    Function.Injective (flagOfSlot code) := by
  intro first second hequal
  cases first with
  | inl first =>
      rcases first with ⟨firstVertex, firstPort⟩
      cases second with
      | inl second =>
          rcases second with
            ⟨secondVertex, secondPort⟩
          change
            code.portFlag firstVertex firstPort =
              code.portFlag secondVertex secondPort at hequal
          have hattach :=
            congrArg code.attach hequal
          rw [hwellFormed.attach_portFlag,
            hwellFormed.attach_portFlag] at hattach
          have hvertex :
              firstVertex = secondVertex :=
            Sum.inl.inj hattach
          subst secondVertex
          have hport :
              firstPort = secondPort :=
            hwellFormed.portFlag_injective
              firstVertex hequal
          subst secondPort
          rfl
      | inr secondBoundary =>
          change
            code.portFlag firstVertex firstPort =
              code.boundaryFlag secondBoundary at hequal
          have hattach :=
            congrArg code.attach hequal
          rw [hwellFormed.attach_portFlag,
            hwellFormed.attach_boundaryFlag] at hattach
          exact (Sum.inl_ne_inr hattach).elim
  | inr firstBoundary =>
      cases second with
      | inl second =>
          rcases second with
            ⟨secondVertex, secondPort⟩
          change
            code.boundaryFlag firstBoundary =
              code.portFlag secondVertex secondPort at hequal
          have hattach :=
            congrArg code.attach hequal
          rw [hwellFormed.attach_boundaryFlag,
            hwellFormed.attach_portFlag] at hattach
          exact (Sum.inr_ne_inl hattach).elim
      | inr secondBoundary =>
          change
            code.boundaryFlag firstBoundary =
              code.boundaryFlag secondBoundary at hequal
          have hattach :=
            congrArg code.attach hequal
          rw [hwellFormed.attach_boundaryFlag,
            hwellFormed.attach_boundaryFlag] at hattach
          have hboundary :
              firstBoundary = secondBoundary :=
            Sum.inr.inj hattach
          subst secondBoundary
          rfl

/-- Every flag occurs in an internal or boundary slot. -/
theorem flagOfSlot_surjective
    (code : ShapeCode)
    (hwellFormed : code.WellFormed) :
    Function.Surjective (flagOfSlot code) := by
  intro flag
  cases hattach : code.attach flag with
  | inl vertex =>
      obtain ⟨port, hport⟩ :=
        hwellFormed.portFlag_complete
          vertex flag hattach
      exact
        ⟨Sum.inl ⟨vertex, port⟩, hport⟩
  | inr boundary =>
      have hflag :=
        hwellFormed.boundaryFlag_complete
          boundary flag hattach
      exact
        ⟨Sum.inr boundary, hflag.symm⟩

/-- A well-formed shape's ordered slots are canonically equivalent to all
its flags. -/
noncomputable def flagSlotEquiv
    (code : ShapeCode)
    (hwellFormed : code.WellFormed) :
    FlagSlot code ≃ Fin code.flagCount :=
  Equiv.ofBijective (flagOfSlot code)
    ⟨flagOfSlot_injective code hwellFormed,
      flagOfSlot_surjective code hwellFormed⟩

@[simp]
theorem flagSlotEquiv_apply_port
    (code : ShapeCode)
    (hwellFormed : code.WellFormed)
    (vertex : Fin code.vertexCount)
    (port : Fin (code.arity vertex)) :
    flagSlotEquiv code hwellFormed
        (Sum.inl ⟨vertex, port⟩) =
      code.portFlag vertex port :=
  rfl

@[simp]
theorem flagSlotEquiv_apply_boundary
    (code : ShapeCode)
    (hwellFormed : code.WellFormed)
    (boundary : Fin code.boundaryCount) :
    flagSlotEquiv code hwellFormed
        (Sum.inr boundary) =
      code.boundaryFlag boundary :=
  rfl

@[simp]
theorem flagSlotEquiv_symm_port
    (code : ShapeCode)
    (hwellFormed : code.WellFormed)
    (vertex : Fin code.vertexCount)
    (port : Fin (code.arity vertex)) :
    (flagSlotEquiv code hwellFormed).symm
        (code.portFlag vertex port) =
      Sum.inl ⟨vertex, port⟩ :=
  (flagSlotEquiv code hwellFormed).symm_apply_eq.mpr
    rfl

@[simp]
theorem flagSlotEquiv_symm_boundary
    (code : ShapeCode)
    (hwellFormed : code.WellFormed)
    (boundary : Fin code.boundaryCount) :
    (flagSlotEquiv code hwellFormed).symm
        (code.boundaryFlag boundary) =
      Sum.inr boundary :=
  (flagSlotEquiv code hwellFormed).symm_apply_eq.mpr
    rfl

/-- Cyclic predecessor on a finite order is exactly inverse finite
rotation. -/
theorem finRotate_symm_eq_iff_isCyclicPredecessor
    {count : ℕ} (first second : Fin count) :
    (finRotate count).symm first = second ↔
      IsCyclicPredecessor first second := by
  cases count with
  | zero =>
      exact Fin.elim0 first
  | succ n =>
      let last : Fin (n + 1) := Fin.last n
      haveI : NeZero (n + 1) :=
        ⟨Nat.succ_ne_zero n⟩
      have hzero :
          (finRotate (n + 1)).symm
              (0 : Fin (n + 1)) =
            last := by
        apply (finRotate (n + 1)).injective
        simp [last]
      constructor
      · intro hequal
        by_cases hfirst : first.val = 0
        · left
          refine ⟨hfirst, ?_⟩
          have hfirstZero :
              first = (0 : Fin (n + 1)) :=
            Fin.ext hfirst
          subst first
          rw [hzero] at hequal
          subst second
          simp [last]
        · right
          have hvalue :=
            coe_finRotate_symm_of_ne_zero
              (i := first)
              (Fin.ne_of_val_ne hfirst)
          rw [hequal] at hvalue
          omega
      · intro hpredecessor
        rcases hpredecessor with
          ⟨hfirst, hsecond⟩ | hsuccessor
        · have hfirstZero :
              first = (0 : Fin (n + 1)) :=
            Fin.ext hfirst
          have hsecondLast :
              second = last := by
            apply Fin.ext
            simp only [last, Fin.val_last]
            omega
          subst first
          subst second
          exact hzero
        · have hfirstNonzero :
              first ≠ (0 : Fin (n + 1)) := by
            intro hequal
            subst first
            simp only [Fin.val_zero] at hsuccessor
            omega
          apply Fin.ext
          rw [coe_finRotate_symm_of_ne_zero
            hfirstNonzero]
          omega

/-- Cyclic predecessor independently on every internal port cycle and on the
distinguished boundary cycle. -/
def slotPredecessor (code : ShapeCode) :
    Equiv.Perm (FlagSlot code) :=
  Equiv.sumCongr
    (Equiv.sigmaCongrRight fun vertex =>
      (finRotate (code.arity vertex)).symm)
    (finRotate code.boundaryCount).symm

/-- Canonical flag rotation obtained by transporting cyclic predecessor
through the complete slot/flag equivalence. -/
noncomputable def canonicalRotation
    (code : ShapeCode)
    (hwellFormed : code.WellFormed) :
    Equiv.Perm (Fin code.flagCount) :=
  (flagSlotEquiv code hwellFormed).symm.trans
    ((slotPredecessor code).trans
      (flagSlotEquiv code hwellFormed))

@[simp]
theorem canonicalRotation_port
    (code : ShapeCode)
    (hwellFormed : code.WellFormed)
    (vertex : Fin code.vertexCount)
    (port : Fin (code.arity vertex)) :
    canonicalRotation code hwellFormed
        (code.portFlag vertex port) =
      code.portFlag vertex
        ((finRotate (code.arity vertex)).symm port) := by
  simp [canonicalRotation, slotPredecessor]

@[simp]
theorem canonicalRotation_boundary
    (code : ShapeCode)
    (hwellFormed : code.WellFormed)
    (boundary : Fin code.boundaryCount) :
    canonicalRotation code hwellFormed
        (code.boundaryFlag boundary) =
      code.boundaryFlag
        ((finRotate code.boundaryCount).symm boundary) := by
  simp [canonicalRotation, slotPredecessor]

/-- A well-formed shape equipped with its canonical rotation. -/
noncomputable def canonicalEmbeddedShapeCode
    (code : ShapeCode)
    (hwellFormed : code.WellFormed) :
    EmbeddedShapeCode where
  shape := code
  rotation := canonicalRotation code hwellFormed

/-- The canonical rotation satisfies the complete embedded-shape invariant. -/
theorem canonicalEmbeddedShapeCode_wellFormed
    (code : ShapeCode)
    (hwellFormed : code.WellFormed) :
    (canonicalEmbeddedShapeCode
      code hwellFormed).WellFormed := by
  constructor
  · exact hwellFormed
  · exact
      (canonicalRotation code hwellFormed).bijective
  · intro vertex firstPort secondPort
    change Fin code.vertexCount at vertex
    change Fin (code.arity vertex) at firstPort
    change Fin (code.arity vertex) at secondPort
    change
      canonicalRotation code hwellFormed
          (code.portFlag vertex firstPort) =
          code.portFlag vertex secondPort ↔
        IsCyclicPredecessor firstPort secondPort
    rw [canonicalRotation_port]
    constructor
    · intro hequal
      apply
        (finRotate_symm_eq_iff_isCyclicPredecessor
          firstPort secondPort).mp
      exact
        hwellFormed.portFlag_injective
          vertex hequal
    · intro hpredecessor
      apply congrArg (code.portFlag vertex)
      exact
        (finRotate_symm_eq_iff_isCyclicPredecessor
          firstPort secondPort).mpr hpredecessor
  · intro firstBoundary secondBoundary
    change Fin code.boundaryCount at firstBoundary
    change Fin code.boundaryCount at secondBoundary
    change
      canonicalRotation code hwellFormed
          (code.boundaryFlag firstBoundary) =
          code.boundaryFlag secondBoundary ↔
        IsCyclicPredecessor
          firstBoundary secondBoundary
    rw [canonicalRotation_boundary]
    have hinjective :
        Function.Injective code.boundaryFlag := by
      intro first second hequal
      have hfirst :=
        hwellFormed.attach_boundaryFlag first
      have hsecond :=
        hwellFormed.attach_boundaryFlag second
      rw [hequal, hsecond] at hfirst
      exact (Sum.inr.inj hfirst).symm
    constructor
    · intro hequal
      apply
        (finRotate_symm_eq_iff_isCyclicPredecessor
          firstBoundary secondBoundary).mp
      exact hinjective hequal
    · intro hpredecessor
      apply congrArg code.boundaryFlag
      exact
        (finRotate_symm_eq_iff_isCyclicPredecessor
          firstBoundary secondBoundary).mpr
            hpredecessor

/-- Every valid embedded rotation is definitionally the canonical rotation
forced by the ordered shape tables. -/
theorem rotation_eq_canonical
    (embedded : EmbeddedShapeCode)
    (hwellFormed : embedded.WellFormed) :
    embedded.rotation =
      canonicalRotation embedded.shape
        hwellFormed.shape_wellFormed := by
  funext flag
  let slots :=
    flagSlotEquiv embedded.shape
      hwellFormed.shape_wellFormed
  obtain ⟨slot, rfl⟩ := slots.surjective flag
  cases slot with
  | inl slot =>
      rcases slot with ⟨vertex, port⟩
      change
        embedded.rotation
            (embedded.shape.portFlag vertex port) =
          canonicalRotation embedded.shape
            hwellFormed.shape_wellFormed
              (embedded.shape.portFlag vertex port)
      have hcanonical :
          canonicalRotation embedded.shape
              hwellFormed.shape_wellFormed
              (embedded.shape.portFlag vertex port) =
            embedded.shape.portFlag vertex
              ((finRotate
                (embedded.shape.arity vertex)).symm port) := by
        simp [canonicalRotation, slotPredecessor]
      rw [hcanonical]
      apply
        (hwellFormed.rotation_portFlag
          vertex port
            ((finRotate
              (embedded.shape.arity vertex)).symm port)).mpr
      exact
        (finRotate_symm_eq_iff_isCyclicPredecessor
          port
          ((finRotate
            (embedded.shape.arity vertex)).symm port)).mp rfl
  | inr boundary =>
      change
        embedded.rotation
            (embedded.shape.boundaryFlag boundary) =
          canonicalRotation embedded.shape
            hwellFormed.shape_wellFormed
              (embedded.shape.boundaryFlag boundary)
      have hcanonical :
          canonicalRotation embedded.shape
              hwellFormed.shape_wellFormed
              (embedded.shape.boundaryFlag boundary) =
            embedded.shape.boundaryFlag
              ((finRotate
                embedded.shape.boundaryCount).symm boundary) := by
        simp [canonicalRotation, slotPredecessor]
      rw [hcanonical]
      apply
        (hwellFormed.rotation_boundaryFlag
          boundary
            ((finRotate
              embedded.shape.boundaryCount).symm boundary)).mpr
      exact
        (finRotate_symm_eq_iff_isCyclicPredecessor
          boundary
          ((finRotate
            embedded.shape.boundaryCount).symm boundary)).mp rfl

/-- The boundary-closed map forced by a well-formed shape's ordered slots. -/
noncomputable def canonicalMap
    (code : ShapeCode)
    (hwellFormed : code.WellFormed) :
    MapCode :=
  (canonicalEmbeddedShapeCode
    code hwellFormed).toMapCode

/-- Every valid embedded code has exactly the canonical boundary-closed map
of its underlying ordered shape. -/
theorem toMapCode_eq_canonicalMap
    (embedded : EmbeddedShapeCode)
    (hwellFormed : embedded.WellFormed) :
    embedded.toMapCode =
      canonicalMap embedded.shape
        hwellFormed.shape_wellFormed := by
  have hrotation :=
    rotation_eq_canonical embedded hwellFormed
  unfold canonicalMap
    canonicalEmbeddedShapeCode
    EmbeddedShapeCode.toMapCode
  congr

/-- With structural validity fixed, connected genus is a property of the
underlying ordered shape's canonical map. -/
theorem hasGenus_iff_canonicalMap
    (embedded : EmbeddedShapeCode)
    (hwellFormed : embedded.WellFormed)
    (genus : ℕ) :
    embedded.HasGenus genus ↔
      (canonicalMap embedded.shape
        hwellFormed.shape_wellFormed).HasGenus genus := by
  unfold EmbeddedShapeCode.HasGenus
  rw [toMapCode_eq_canonicalMap
    embedded hwellFormed]
  simp [hwellFormed]

/-- With structural validity fixed, componentwise total genus is a property
of the underlying ordered shape's canonical map. -/
theorem hasTotalGenus_iff_canonicalMap
    (embedded : EmbeddedShapeCode)
    (hwellFormed : embedded.WellFormed)
    (totalGenus : ℕ) :
    embedded.HasTotalGenus totalGenus ↔
      (canonicalMap embedded.shape
        hwellFormed.shape_wellFormed).HasTotalGenus
          totalGenus := by
  unfold EmbeddedShapeCode.HasTotalGenus
  rw [toMapCode_eq_canonicalMap
    embedded hwellFormed]
  simp [hwellFormed]

/-- With structural validity fixed, connected outer-planarity is a property
of the underlying ordered shape's canonical map. -/
theorem isOuterPlane_iff_canonicalMap
    (embedded : EmbeddedShapeCode)
    (hwellFormed : embedded.WellFormed) :
    embedded.IsOuterPlane ↔
      (canonicalMap embedded.shape
        hwellFormed.shape_wellFormed).IsPlane := by
  unfold EmbeddedShapeCode.IsOuterPlane
  rw [toMapCode_eq_canonicalMap
    embedded hwellFormed]
  simp [hwellFormed]

/-- With structural validity fixed, general componentwise outer-planarity is
a property of the underlying ordered shape's canonical map. -/
theorem isComponentwiseOuterPlane_iff_canonicalMap
    (embedded : EmbeddedShapeCode)
    (hwellFormed : embedded.WellFormed) :
    embedded.IsComponentwiseOuterPlane ↔
      (canonicalMap embedded.shape
        hwellFormed.shape_wellFormed).HasTotalGenus 0 := by
  unfold EmbeddedShapeCode.IsComponentwiseOuterPlane
  exact
    hasTotalGenus_iff_canonicalMap
      embedded hwellFormed 0

end Undec.Core.Holant.Source
