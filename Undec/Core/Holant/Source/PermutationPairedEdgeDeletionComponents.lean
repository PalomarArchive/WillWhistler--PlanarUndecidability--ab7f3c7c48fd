module

public import Undec.Core.Holant.Source.GeneratedComponents
public import Undec.Core.Holant.Source.PermutationEdgePairContraction

/-!
# Components after deleting a paired edge inside one rotation cycle

The two edge darts already lie in one rotation cycle, and that cycle
has a surviving dart. Deleting the paired darts and bypassing them in
the rotation preserves the generated component quotient. This is the
component-count step needed for non-loop edge contraction after the
two endpoint cycles have been spliced.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.PermutationSystem

open Permutation

variable {α : Type*} [DecidableEq α]

/-- Delete a complete two-dart pairing orbit and bypass its points in
the vertex rotation. -/
def erasePairedEdge
    (system : PermutationSystem α)
    (first second : α) (hdistinct : first ≠ second) :
    PermutationSystem (PairSurvivor first second) where
  left := erasePair system.left first second hdistinct
  right := erasePair system.right first second hdistinct

/-- A surviving representative for the two deleted darts. All other
darts represent themselves. -/
def pairedDeletionRepresentative
    (first second : α)
    (anchor : PairSurvivor first second)
    (point : α) : PairSurvivor first second :=
  if h : point ≠ first ∧ point ≠ second then ⟨point, h⟩ else anchor

theorem pairedDeletionRepresentative_kept
    (first second : α)
    (anchor point : PairSurvivor first second) :
    pairedDeletionRepresentative first second anchor point.val = point := by
  simp [pairedDeletionRepresentative, point.prop]

/-- Every old dart and its chosen survivor are in the same old
rotation cycle, provided both deleted darts lie in the anchor's cycle. -/
theorem pairedDeletionRepresentative_sameCycle
    (system : PermutationSystem α)
    (first second : α)
    (anchor : PairSurvivor first second)
    (hfirst : system.left.SameCycle first anchor.val)
    (hsecond : system.left.SameCycle second anchor.val)
    (point : α) :
    system.left.SameCycle point
      (pairedDeletionRepresentative first second anchor point).val := by
  by_cases hkept : point ≠ first ∧ point ≠ second
  · simpa [pairedDeletionRepresentative, hkept] using
      (Equiv.Perm.SameCycle.refl system.left point)
  · have hdeleted : point = first ∨ point = second := by
      tauto
    rcases hdeleted with rfl | rfl
    · simpa [pairedDeletionRepresentative] using hfirst
    · simpa [pairedDeletionRepresentative] using hsecond

variable [Fintype α]

/-- The original two-generator connectivity is exactly survivor
connectivity after the paired edge is deleted. Both removed darts use
the same surviving anchor in their common rotation cycle. -/
theorem connected_iff_erasePairedEdge
    (system : PermutationSystem α)
    (first second : α) (hdistinct : first ≠ second)
    (hpair : system.right first = second)
    (hinvolutive : Function.Involutive system.right)
    (anchor : PairSurvivor first second)
    (hfirst : system.left.SameCycle first anchor.val)
    (hsecond : system.left.SameCycle second anchor.val)
    (x y : α) :
    system.Connected x y ↔
      (system.erasePairedEdge first second hdistinct).Connected
        (pairedDeletionRepresentative first second anchor x)
        (pairedDeletionRepresentative first second anchor y) := by
  let reduced := system.erasePairedEdge first second hdistinct
  let representative := pairedDeletionRepresentative first second anchor
  have hcycle (point : α) :
      system.left.SameCycle point (representative point).val :=
    pairedDeletionRepresentative_sameCycle system first second anchor
      hfirst hsecond point
  have hrightFirst : system.right second = first := by
    rw [← hpair]
    exact hinvolutive first
  have hforwardStep (source target : α)
      (hstep : system.Step source target) :
      reduced.Connected (representative source)
        (representative target) := by
    rcases hstep with hleft | hright
    · change system.left source = target at hleft
      have hsourceTarget : system.left.SameCycle source target :=
        ⟨1, by simpa using hleft⟩
      have hrep : system.left.SameCycle
          (representative source).val
          (representative target).val :=
        (hcycle source).symm.trans
          (hsourceTarget.trans (hcycle target))
      exact reduced.connected_of_left_sameCycle
        ((sameCycle_erasePair_iff system.left first second hdistinct
          (representative source) (representative target)).mpr hrep)
    · have htarget : target = system.right source := hright.symm
      subst target
      by_cases hsourceFirst : source = first
      · subst source
        rw [hpair]
        change reduced.Connected
          (representative first) (representative second)
        simpa [representative, pairedDeletionRepresentative] using
          (Relation.EqvGen.refl anchor)
      · by_cases hsourceSecond : source = second
        · subst source
          rw [hrightFirst]
          change reduced.Connected
            (representative second) (representative first)
          simpa [representative, pairedDeletionRepresentative] using
            (Relation.EqvGen.refl anchor)
        · have hsourceKept : source ≠ first ∧ source ≠ second :=
            ⟨hsourceFirst, hsourceSecond⟩
          let kept : PairSurvivor first second := ⟨source, hsourceKept⟩
          have htargetKept :=
            pairedSurvivor_image_ne system.right first second hpair
              hinvolutive kept
          let image : PairSurvivor first second :=
            ⟨system.right source, htargetKept⟩
          have htargetKept' :
              system.right source ≠ first ∧
                system.right source ≠ second := by
            simpa [kept] using htargetKept
          have hrepSource : representative source = kept := by
            simp [representative, pairedDeletionRepresentative,
              hsourceKept, kept]
          have hrepTarget :
              representative (system.right source) = image := by
            simp [representative, pairedDeletionRepresentative,
              htargetKept', image]
          rw [hrepSource, hrepTarget]
          exact reduced.connected_of_right_sameCycle
            ((sameCycle_erasePair_iff system.right first second
              hdistinct kept image).mpr
                ⟨1, by simp [image, kept]⟩)
  have hforward : system.Connected x y →
      reduced.Connected (representative x) (representative y) := by
    intro hconnected
    exact eqvGen_map_of_rel representative hforwardStep hconnected
  have hbackStep
      (source target : PairSurvivor first second)
      (hstep : reduced.Step source target) :
      system.Connected source.val target.val := by
    rcases hstep with hleft | hright
    · change erasePair system.left first second hdistinct source = target at hleft
      exact system.connected_of_left_sameCycle
        ((sameCycle_erasePair_iff system.left first second hdistinct
          source target).mp ⟨1, by simpa using hleft⟩)
    · change erasePair system.right first second hdistinct source = target at hright
      exact system.connected_of_right_sameCycle
        ((sameCycle_erasePair_iff system.right first second hdistinct
          source target).mp ⟨1, by simpa using hright⟩)
  have hback {source target : PairSurvivor first second}
      (hconnected : reduced.Connected source target) :
      system.Connected source.val target.val :=
    eqvGen_map_of_rel Subtype.val hbackStep hconnected
  constructor
  · exact hforward
  · intro hconnected
    have hretained := hback hconnected
    exact Relation.EqvGen.trans _ _ _
      (system.connected_of_left_sameCycle (hcycle x))
      (Relation.EqvGen.trans _ _ _ hretained
        (system.connected_of_left_sameCycle (hcycle y)).symm)

/-- Explicit equivalence of the old and survivor generated-component
quotients. A deleted dart is represented by a surviving dart on the
same joined vertex cycle. -/
noncomputable def componentQuotientEquiv_erasePairedEdge
    (system : PermutationSystem α)
    (first second : α) (hdistinct : first ≠ second)
    (hpair : system.right first = second)
    (hinvolutive : Function.Involutive system.right)
    (anchor : PairSurvivor first second)
    (hfirst : system.left.SameCycle first anchor.val)
    (hsecond : system.left.SameCycle second anchor.val) :
    system.ComponentQuotient ≃
      (system.erasePairedEdge first second hdistinct).ComponentQuotient where
  toFun := Quotient.lift
    (fun point => Quotient.mk _
      (pairedDeletionRepresentative first second anchor point))
    (by
      intro x y hconnected
      apply Quotient.sound
      exact (connected_iff_erasePairedEdge system first second
        hdistinct hpair hinvolutive anchor hfirst hsecond x y).mp
        hconnected)
  invFun := Quotient.lift
    (fun point : PairSurvivor first second =>
      Quotient.mk _ point.val)
    (by
      intro x y hconnected
      change (system.erasePairedEdge first second hdistinct).Connected x y
        at hconnected
      apply Quotient.sound
      have hfull :=
        (connected_iff_erasePairedEdge system first second
          hdistinct hpair hinvolutive anchor hfirst hsecond
          x.val y.val).mpr
      have hrel :
          (system.erasePairedEdge first second hdistinct).Connected
            (pairedDeletionRepresentative first second anchor x.val)
            (pairedDeletionRepresentative first second anchor y.val) := by
        simpa only [pairedDeletionRepresentative_kept] using hconnected
      exact hfull hrel)
  left_inv := by
    intro quotient
    induction quotient using Quotient.inductionOn with
    | h point =>
        apply Quotient.sound
        exact (system.connected_of_left_sameCycle
          (pairedDeletionRepresentative_sameCycle system first second
            anchor hfirst hsecond point)).symm
  right_inv := by
    intro quotient
    induction quotient using Quotient.inductionOn with
    | h point =>
        change Quotient.mk _
          (pairedDeletionRepresentative first second anchor point.val) =
            Quotient.mk _ point
        rw [pairedDeletionRepresentative_kept]

/-- Deleting a complete paired edge from a nonempty rotation cycle
preserves the exact number of generated components. -/
theorem componentCount_erasePairedEdge
    (system : PermutationSystem α)
    (first second : α) (hdistinct : first ≠ second)
    (hpair : system.right first = second)
    (hinvolutive : Function.Involutive system.right)
    (anchor : PairSurvivor first second)
    (hfirst : system.left.SameCycle first anchor.val)
    (hsecond : system.left.SameCycle second anchor.val) :
    (system.erasePairedEdge first second hdistinct).componentCount =
      system.componentCount := by
  unfold componentCount
  exact (Nat.card_congr
    (componentQuotientEquiv_erasePairedEdge system first second
      hdistinct hpair hinvolutive anchor hfirst hsecond)).symm

end Undec.Core.Holant.Source.PermutationSystem
