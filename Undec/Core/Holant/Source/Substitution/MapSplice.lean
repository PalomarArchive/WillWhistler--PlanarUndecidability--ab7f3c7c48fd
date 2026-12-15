module

public import Undec.Core.Holant.Diagram.CodeGlue
public import Undec.Core.Holant.Source.HalfEdgePairing
public import Undec.Core.Holant.Source.Substitution.PermutationSplice

/-!
# Edge-pairing splice for map gluing

Pair gluing deletes two displayed boundary darts.  Its open branch rewires
their far partners; its closed branch deletes an already complete edge.
Both branches are one permutation construction:

1. multiply the old pairing by the transposition of the displayed darts;
2. delete those two darts by cycle bypass.

This module proves the exact pointwise formula and identifies it with the
semantic half-edge implementation.  Rotation and face permutations are
handled separately.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.Permutation

variable {α : Type*}

/-- Uniform two-dart splice of a pairing permutation. -/
def splicePairing [DecidableEq α]
    (pairing : Equiv.Perm α)
    (first second : α) (hdistinct : first ≠ second) :
    Equiv.Perm (PairSurvivor first second) :=
  erasePair
    (Equiv.swap first second * pairing)
    first second hdistinct

/-- After deleting only `first`, the transposed pairing has the displayed
three-way rewiring formula. -/
theorem erasePoint_swap_mul_pairing_apply_val
    [DecidableEq α]
    (pairing : Equiv.Perm α)
    (hinvolutive : Function.Involutive pairing)
    (hfixedPointFree : ∀ point, pairing point ≠ point)
    (first second : α) (hdistinct : first ≠ second)
    (candidate : {point : α // point ≠ first}) :
    (erasePoint
        (Equiv.swap first second * pairing)
        first candidate).val =
      if pairing candidate.val = second then
        pairing first
      else if pairing candidate.val = first then
        second
      else
        pairing candidate.val := by
  rw [erasePoint_apply_val]
  by_cases hsecond :
      pairing candidate.val = second
  · have hcandidate :
        candidate.val = pairing second := by
      calc
        candidate.val =
            pairing (pairing candidate.val) :=
          (hinvolutive candidate.val).symm
        _ = pairing second := by rw [hsecond]
    have hfirstPairingNeSecond :
        pairing first ≠ second := by
      intro hequal
      have :
          candidate.val = first := by
        rw [hcandidate, ← hequal,
          hinvolutive]
      exact candidate.prop this
    have hfirstPairingNeFirst :
        pairing first ≠ first :=
      hfixedPointFree first
    have htransposedCandidate :
        (Equiv.swap first second * pairing)
            candidate.val =
          first := by
      simp [Equiv.Perm.mul_apply, hsecond]
    have htransposedFirst :
        (Equiv.swap first second * pairing)
            first =
          pairing first := by
      simp [Equiv.Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne
          hfirstPairingNeFirst
          hfirstPairingNeSecond]
    rw [ite_eq_left htransposedCandidate,
      htransposedFirst, ite_eq_left hsecond]
  · by_cases hfirst :
        pairing candidate.val = first
    · have htransposedCandidate :
          (Equiv.swap first second * pairing)
              candidate.val =
            second := by
        simp [Equiv.Perm.mul_apply, hfirst]
      rw [ite_eq_right (by
          rw [htransposedCandidate]
          exact hdistinct.symm),
        ite_eq_right hsecond, ite_eq_left hfirst,
        htransposedCandidate]
    · have htransposedCandidate :
          (Equiv.swap first second * pairing)
              candidate.val =
            pairing candidate.val := by
        simp [Equiv.Perm.mul_apply,
          Equiv.swap_apply_of_ne_of_ne
            hfirst hsecond]
      rw [ite_eq_right (by
          rw [htransposedCandidate]
          exact hfirst),
        ite_eq_right hsecond, ite_eq_right hfirst,
        htransposedCandidate]

/-- Uniform pointwise pairing splice.

If a surviving point was paired to `first` or `second`, it is rewired to the
other removed point's far partner.  Otherwise its pairing is unchanged.
The same formula covers the closed-edge branch because no survivor can then
have either removed point as partner. -/
theorem splicePairing_apply_val
    [DecidableEq α]
    (pairing : Equiv.Perm α)
    (hinvolutive : Function.Involutive pairing)
    (hfixedPointFree : ∀ point, pairing point ≠ point)
    (first second : α) (hdistinct : first ≠ second)
    (candidate : PairSurvivor first second) :
    (splicePairing
        pairing first second hdistinct candidate).val =
      if pairing candidate.val = first then
        pairing second
      else if pairing candidate.val = second then
        pairing first
      else
        pairing candidate.val := by
  unfold splicePairing
  rw [erasePair_apply_val]
  by_cases hpairedFirst :
      pairing candidate.val = first
  · have hpairedSecondNe :
        pairing candidate.val ≠ second := by
      intro hequal
      exact hdistinct
        (hpairedFirst.symm.trans hequal)
    have hpairingSecondNeSecond :
        pairing second ≠ second :=
      hfixedPointFree second
    have hpairingSecondNeFirst :
        pairing second ≠ first := by
      intro hequal
      have hcandidateSecond :
          candidate.val = second := by
        apply pairing.injective
        exact hpairedFirst.trans hequal.symm
      exact candidate.prop.2 hcandidateSecond
    have hstageCandidate :
        (erasePoint
          (Equiv.swap first second * pairing)
          first
          (pairSurvivorAfterFirst candidate)).val =
            second := by
      rw [erasePoint_swap_mul_pairing_apply_val
        pairing hinvolutive hfixedPointFree
        first second hdistinct]
      change
        (if pairing candidate.val = second then
          pairing first
        else if pairing candidate.val = first then
          second
        else pairing candidate.val) =
          second
      rw [ite_eq_right hpairedSecondNe,
        ite_eq_left hpairedFirst]
    have hstageSecond :
        (erasePoint
          (Equiv.swap first second * pairing)
          first
          (secondAfterFirst hdistinct)).val =
            pairing second := by
      rw [erasePoint_swap_mul_pairing_apply_val
        pairing hinvolutive hfixedPointFree
        first second hdistinct]
      change
        (if pairing second = second then
          pairing first
        else if pairing second = first then
          second
        else pairing second) =
          pairing second
      rw [ite_eq_right hpairingSecondNeSecond,
        ite_eq_right hpairingSecondNeFirst]
    rw [ite_eq_left (by
        apply Subtype.ext
        exact hstageCandidate),
      hstageSecond, ite_eq_left hpairedFirst]
  · by_cases hpairedSecond :
        pairing candidate.val = second
    · have hstageCandidate :
        (erasePoint
            (Equiv.swap first second * pairing)
            first
            (pairSurvivorAfterFirst candidate)).val =
              pairing first := by
        rw [erasePoint_swap_mul_pairing_apply_val
          pairing hinvolutive hfixedPointFree
          first second hdistinct]
        change
          (if pairing candidate.val = second then
            pairing first
          else if pairing candidate.val = first then
            second
          else pairing candidate.val) =
            pairing first
        rw [ite_eq_left hpairedSecond]
      have hpairingFirstNeSecond :
          pairing first ≠ second := by
        intro hclosed
        have hcandidateFirst :
            candidate.val = first := by
          apply pairing.injective
          rw [hpairedSecond, hclosed]
        exact candidate.prop.1 hcandidateFirst
      have hstageCandidateNe :
          erasePoint
              (Equiv.swap first second * pairing)
              first
              (pairSurvivorAfterFirst candidate) ≠
            secondAfterFirst hdistinct := by
        intro hequal
        have hvalue :=
          congrArg Subtype.val hequal
        rw [hstageCandidate] at hvalue
        exact hpairingFirstNeSecond hvalue
      rw [ite_eq_right hstageCandidateNe,
        hstageCandidate, ite_eq_right hpairedFirst,
        ite_eq_left hpairedSecond]
    · have hstageCandidate :
          (erasePoint
            (Equiv.swap first second * pairing)
            first
            (pairSurvivorAfterFirst candidate)).val =
              pairing candidate.val := by
        rw [erasePoint_swap_mul_pairing_apply_val
          pairing hinvolutive hfixedPointFree
          first second hdistinct]
        change
          (if pairing candidate.val = second then
            pairing first
          else if pairing candidate.val = first then
            second
          else pairing candidate.val) =
            pairing candidate.val
        rw [ite_eq_right hpairedSecond,
          ite_eq_right hpairedFirst]
      have hstageCandidateNe :
          erasePoint
              (Equiv.swap first second * pairing)
              first
              (pairSurvivorAfterFirst candidate) ≠
            secondAfterFirst hdistinct := by
        intro hequal
        have hvalue :=
          congrArg Subtype.val hequal
        rw [hstageCandidate] at hvalue
        exact hpairedSecond hvalue
      rw [ite_eq_right hstageCandidateNe,
        hstageCandidate, ite_eq_right hpairedFirst,
        ite_eq_right hpairedSecond]

end Undec.Core.Holant.Source.Permutation

namespace Undec.Core.Holant.Source

open Undec.Core.Holant.Diagram

namespace HalfEdge

universe u

variable {R : Type u} {domainCardinality : ℕ}
variable {Boundary : Type}
variable [Fintype Boundary] [DecidableEq Boundary]

/-- In the open-edge branch, abstract pairing splice is literally the
existing semantic far-end rewiring. -/
theorem splicePairing_eq_rewire
    (diagram : HalfEdge R domainCardinality Boundary)
    (first second : Boundary)
    (hdistinct : first ≠ second)
    (hopen :
      diagram.pairing (diagram.boundaryFlag first) ≠
        diagram.boundaryFlag second) :
    Permutation.splicePairing
        (pairingPermutation diagram)
        (diagram.boundaryFlag first)
        (diagram.boundaryFlag second)
        (fun hequal =>
          hdistinct
            (diagram.boundaryFlag_injective hequal)) =
      ⟨diagram.rewire hopen,
        diagram.rewire hopen,
        diagram.rewire_involutive hdistinct hopen,
        diagram.rewire_involutive hdistinct hopen⟩ := by
  ext flag
  rw [Permutation.splicePairing_apply_val
    (pairingPermutation diagram)
    diagram.pairing_involutive
    diagram.pairing_fixedPointFree
    (diagram.boundaryFlag first)
    (diagram.boundaryFlag second)
    (fun hequal =>
      hdistinct
        (diagram.boundaryFlag_injective hequal))]
  change
    (if
        diagram.pairing flag.val =
          diagram.boundaryFlag first
      then
        diagram.pairing
          (diagram.boundaryFlag second)
      else if
          diagram.pairing flag.val =
            diagram.boundaryFlag second
        then
          diagram.pairing
            (diagram.boundaryFlag first)
        else diagram.pairing flag.val) =
      (diagram.rewire hopen flag).val
  unfold HalfEdge.rewire
  split
  · rfl
  · split <;> rfl

/-- Open-edge correspondence stated directly through the semantic glued
diagram's pairing permutation. -/
theorem splicePairing_eq_gluePairOpen
    (diagram : HalfEdge R domainCardinality Boundary)
    (first second : Boundary)
    (hdistinct : first ≠ second)
    (hopen :
      diagram.pairing (diagram.boundaryFlag first) ≠
        diagram.boundaryFlag second) :
    Permutation.splicePairing
        (pairingPermutation diagram)
        (diagram.boundaryFlag first)
        (diagram.boundaryFlag second)
        (fun hequal =>
          hdistinct
            (diagram.boundaryFlag_injective hequal)) =
      pairingPermutation
        (diagram.gluePairOpen
          first second hdistinct hopen) :=
  splicePairing_eq_rewire
    diagram first second hdistinct hopen

/-- In the closed-edge branch, the same abstract splice is literally the
pairing inherited by semantic closed-edge deletion. -/
theorem splicePairing_eq_gluePairClosed
    (diagram : HalfEdge R domainCardinality Boundary)
    (first second : Boundary)
    (hdistinct : first ≠ second)
    (hclosed :
      diagram.pairing (diagram.boundaryFlag first) =
        diagram.boundaryFlag second) :
    Permutation.splicePairing
        (pairingPermutation diagram)
        (diagram.boundaryFlag first)
        (diagram.boundaryFlag second)
        (fun hequal =>
          hdistinct
            (diagram.boundaryFlag_injective hequal)) =
      pairingPermutation
        (diagram.gluePairClosed
          first second hclosed) := by
  ext flag
  have hreverse :=
    diagram.pairing_boundaryFlag_comm hclosed
  have hnotFirst :
      diagram.pairing flag.val ≠
        diagram.boundaryFlag first := by
    intro hequal
    have hflag :
        flag.val =
          diagram.boundaryFlag second := by
      calc
        flag.val =
            diagram.pairing
              (diagram.pairing flag.val) :=
          (diagram.pairing_involutive flag.val).symm
        _ = diagram.pairing
              (diagram.boundaryFlag first) := by
          rw [hequal]
        _ = diagram.boundaryFlag second :=
          hclosed
    exact flag.prop.2 hflag
  have hnotSecond :
      diagram.pairing flag.val ≠
        diagram.boundaryFlag second := by
    intro hequal
    have hflag :
        flag.val =
          diagram.boundaryFlag first := by
      calc
        flag.val =
            diagram.pairing
              (diagram.pairing flag.val) :=
          (diagram.pairing_involutive flag.val).symm
        _ = diagram.pairing
              (diagram.boundaryFlag second) := by
          rw [hequal]
        _ = diagram.boundaryFlag first :=
          hreverse
    exact flag.prop.1 hflag
  rw [Permutation.splicePairing_apply_val
    (pairingPermutation diagram)
    diagram.pairing_involutive
    diagram.pairing_fixedPointFree
    (diagram.boundaryFlag first)
    (diagram.boundaryFlag second)
    (fun hequal =>
      hdistinct
        (diagram.boundaryFlag_injective hequal))]
  change
    (if
        diagram.pairing flag.val =
          diagram.boundaryFlag first
      then
        diagram.pairing
          (diagram.boundaryFlag second)
      else if
          diagram.pairing flag.val =
            diagram.boundaryFlag second
        then
          diagram.pairing
            (diagram.boundaryFlag first)
        else diagram.pairing flag.val) =
      diagram.pairing flag.val
  rw [ite_eq_right hnotFirst, ite_eq_right hnotSecond]

end HalfEdge

namespace ShapeCode

/-- Canonical dependent pair gluing transports the abstract pairing splice
through its order-preserving survivor equivalence. -/
theorem gluePair_pairing_intertwines_splice
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (first second : Fin code.boundaryCount)
    (hdistinct : first ≠ second)
    (survivor :
      {flag : Fin code.flagCount //
        flag ≠ code.boundaryFlag first ∧
          flag ≠ code.boundaryFlag second}) :
    (code.gluePair hwellFormed
        first second hdistinct).pairing
        (code.survivingFlagEquiv hwellFormed
          first second hdistinct survivor) =
      code.survivingFlagEquiv hwellFormed
        first second hdistinct
        (Permutation.splicePairing
          (HalfEdge.pairingPermutation
            (code.structuralDiagram hwellFormed))
          (code.boundaryFlag first)
          (code.boundaryFlag second)
          (code.selectedBoundaryFlags_ne
            hwellFormed first second hdistinct)
          survivor) := by
  let diagram :=
    code.structuralDiagram hwellFormed
  let flagEquiv :=
    code.survivingFlagEquiv hwellFormed
      first second hdistinct
  by_cases hclosed :
      code.pairing (code.boundaryFlag first) =
        code.boundaryFlag second
  · have hsplice :=
      HalfEdge.splicePairing_eq_gluePairClosed
        diagram first second hdistinct hclosed
    unfold ShapeCode.gluePair
    simp only [dite_eq_left hclosed]
    congr 1
    rw [(code.survivingFlagEquiv hwellFormed
      first second hdistinct).symm_apply_apply]
    exact
      (congrArg
        (fun permutation => permutation survivor)
        hsplice).symm
  · have hsplice :=
      HalfEdge.splicePairing_eq_gluePairOpen
        diagram first second hdistinct hclosed
    unfold ShapeCode.gluePair
    simp only [dite_eq_right hclosed]
    congr 1
    rw [(code.survivingFlagEquiv hwellFormed
      first second hdistinct).symm_apply_apply]
    exact
      (congrArg
        (fun permutation => permutation survivor)
        hsplice).symm

end ShapeCode

end Undec.Core.Holant.Source
