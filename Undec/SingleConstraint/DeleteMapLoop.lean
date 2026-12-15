module

public import Undec.Network.MapMoves
public import Undec.Core.Holant.Source.PermutationEulerPairRemovalPlane

/-! Erasing a loop after contracting the equality vertices of a planar drawing. -/

@[expose] public section

namespace Undec.Core.Holant.Source.MapCode

open Permutation

private theorem erasePoint_mul_of_right_fixed {α : Type*} [DecidableEq α]
    (r p : Equiv.Perm α) (a : α) (fixed : p a = a) :
    erasePoint (r * p) a = erasePoint r a * erasePoint p a := by
  apply Equiv.ext
  intro x
  apply Subtype.ext
  have kept : p x.val ≠ a := fun eq => x.property (p.injective (eq.trans fixed.symm))
  simp only [erasePoint_apply_val, Equiv.Perm.mul_apply, fixed, ite_eq_right kept]

private theorem erasePair_mul_of_right_fixed {α : Type*} [DecidableEq α]
    (r p : Equiv.Perm α) {a b : α} (distinct : a ≠ b) (fa : p a = a) (fb : p b = b) :
    erasePair (r * p) a b distinct = erasePair r a b distinct * erasePair p a b distinct := by
  have fb' : erasePoint p a (secondAfterFirst distinct) = secondAfterFirst distinct := by
    apply Subtype.ext
    rw [erasePoint_apply_val]
    change (if p b = a then p a else p b) = b
    rw [fb, ite_eq_right distinct.symm]
  have nested : erasePairNested (r * p) a b distinct =
      erasePairNested r a b distinct * erasePairNested p a b distinct := by
    unfold erasePairNested
    rw [erasePoint_mul_of_right_fixed r p a fa, erasePoint_mul_of_right_fixed _ _ _ fb']
  ext x
  obtain ⟨x, rfl⟩ := (nestedPairSurvivorEquiv distinct).surjective x
  simp only [Equiv.Perm.mul_apply, ← nestedPairSurvivorEquiv_intertwines, nested]

private theorem erasePair_orbitCount_of_rotation_agreement {α : Type*} [Fintype α] [DecidableEq α]
    {r f : Equiv.Perm α} {a b : α} (distinct : a ≠ b) (loop : r.SameCycle a b)
    (anchor : PairSurvivor a b) (anchorCycle : r.SameCycle a anchor.val)
    (atA : f a = r a) (atB : f b = r b) : orbitCount (erasePair f a b distinct) = orbitCount f := by
  have moveA : r a ≠ a := fun fixed => distinct (loop.eq_of_left fixed)
  have moveB : r b ≠ b := fun fixed => distinct (loop.eq_of_right fixed)
  apply orbitCount_erasePair_of_both_moved f a b distinct (atA.trans_ne moveA)
  intro fixed
  have eq := congrArg Subtype.val fixed
  rw [erasePoint_apply_val] at eq
  change (if f b = a then f a else f b) = b at eq
  rw [atA, atB] at eq
  split_ifs at eq with hba
  · have double : r (r a) = a := by rw [eq, hba]
    obtain ⟨n, hn⟩ := anchorCycle
    rcases Equiv.Perm.zpow_apply_eq_of_apply_apply_eq_self double n with first | second
    · exact anchor.prop.1 (hn.symm.trans first)
    · exact anchor.prop.2 (hn.symm.trans (second.trans eq))
  · exact moveB eq

/-- Deleting a loop from a plane map leaves a plane map, even when its darts are not adjacent. -/
theorem deleteLoop_isPlanar (code : MapCode) (plane : code.IsPlanar) (a : Fin code.dartCount)
    (loop : (code.rotationPermutation plane.1).SameCycle a (code.pairing a)) :
    (code.deleteEdge plane.1 a).IsPlanar := by
  let w := plane.1
  let system := code.componentPermutationSystem w
  let r := code.rotationPermutation w
  let p := code.pairingPermutation w
  let b := code.pairing a
  have distinct : a ≠ b := (w.2.2 a).symm
  have moveA : r a ≠ a := fun fixed => distinct (loop.eq_of_left fixed)
  by_cases occupied : ∃ x : PairSurvivor a b, r.SameCycle a x.val
  · obtain ⟨anchor, anchorCycle⟩ := occupied
    have hinv : p * p = 1 := Equiv.ext fun i => w.2.1 i
    have hp : p a ≠ a := w.2.2 a
    have support : p.support = Finset.univ := by
      ext i
      simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true]
      exact w.2.2 i
    have edgeCard : p.support.card / 2 = code.edgeCount := by
      simp [support, MapCode.edgeCount]
    have oldPlane : (orbitCount r : ℤ) + (orbitCount (r * p) : ℤ) -
        (p.support.card / 2 : ℕ) = 2 * ((eulerComponentSystem r p).componentCount : ℤ) := by
      rw [edgeCard]
      have balance := (code.isPlanar_iff_componentEulerMeasure_eq_zero w).mp plane
      rw [code.componentEulerMeasure_eq_eulerPotential_add_edgeCount w] at balance
      change 2 * ((eulerComponentSystem r p).componentCount : ℤ) -
        (orbitCount r : ℤ) - (orbitCount (r * p) : ℤ) + (code.edgeCount : ℤ) = 0 at balance
      omega
    let pruned := removeInvolutionPair p a
    let reduced := eulerComponentSystem r pruned
    have afterRemoval := eulerOrbitEquality_removeInvolutionPair r p hinv a hp oldPlane
    change (orbitCount r : ℤ) + (orbitCount (r * pruned) : ℤ) -
      (pruned.support.card / 2 : ℕ) = 2 * (reduced.componentCount : ℤ) at afterRemoval
    have hcompare : reduced.swapRight a b = system := by
      apply PermutationSystem.ext
      · rfl
      · exact swap_mul_removeInvolutionPair hinv a
    have compon : system.componentCount = reduced.componentCount := by
      rw [← hcompare]
      apply reduced.componentCount_swapRight_eq_of_connected
      · exact reduced.connected_of_left_sameCycle loop
      · rw [hcompare]
        exact system.connected_of_left_sameCycle loop
    let erased := system.erasePairedEdge a b distinct
    have eraseCompon : erased.componentCount = system.componentCount :=
      system.componentCount_erasePairedEdge a b distinct rfl w.2.1 anchor anchorCycle
        (loop.symm.trans anchorCycle)
    have keepVertex : orbitCount (erasePair r a b distinct) = orbitCount r :=
      erasePair_orbitCount_of_rotation_agreement distinct loop anchor anchorCycle rfl rfl
    have pruneA : pruned a = a := removeInvolutionPair_apply_selected hinv a
    have pruneB : pruned b = b := removeInvolutionPair_apply_partner p a
    have keepFace : orbitCount (erasePair (r * pruned) a b distinct) = orbitCount (r * pruned) :=
      erasePair_orbitCount_of_rotation_agreement (r := r) distinct loop anchor anchorCycle
        (by simp only [Equiv.Perm.mul_apply, pruneA]) (by simp only [Equiv.Perm.mul_apply, pruneB])
    have samePair : erasePair p a b distinct = erasePair pruned a b distinct := by
      apply Equiv.ext
      intro x
      apply Subtype.ext
      have keep := pairedSurvivor_image_ne p a b rfl w.2.1 x
      have same : pruned x.val = p x.val := removeInvolutionPair_apply_other x.property.1 x.property.2
      rw [erasePair_paired_apply_val p a b distinct rfl w.2.1,
        erasePair_apply_of_image_ne _ _ _ _ _ (same.trans_ne keep.1) (same.trans_ne keep.2)]
      exact same.symm
    let output := code.deleteEdge w a
    have outputWell := code.deleteEdge_wellFormed w a
    let relabel : (output.componentPermutationSystem outputWell).Isomorphism erased :=
      ⟨code.deleteEdgeSurvivors w a, code.deleteEdge_rotation w a, fun x => by
        apply Subtype.ext
        change (code.deleteEdgeSurvivors w a (output.pairing x)).val =
          (erasePair p a b distinct (code.deleteEdgeSurvivors w a x)).val
        rw [erasePair_paired_apply_val p a b distinct rfl w.2.1]
        exact code.deleteEdge_pairing w a x⟩
    have edge : output.edgeCount = pruned.support.card / 2 := by
      have deleted := code.deleteEdge_edgeCount_add_one w a
      have retained := removeInvolutionPair_support_half_add_one hinv hp
      exact Nat.add_right_cancel (deleted.trans (edgeCard.symm.trans retained.symm))
    apply (output.isPlanar_iff_componentEulerMeasure_eq_zero outputWell).mpr
    rw [output.componentEulerMeasure_eq_eulerPotential_add_edgeCount outputWell,
      relabel.eulerPotential_eq, edge]
    change 2 * (erased.componentCount : ℤ) - (orbitCount (erasePair r a b distinct) : ℤ) -
      (orbitCount (erasePair r a b distinct * erasePair p a b distinct) : ℤ) +
      (pruned.support.card / 2 : ℕ) = 0
    rw [eraseCompon, compon, keepVertex, samePair, ← erasePair_mul_of_right_fixed r pruned distinct pruneA pruneB,
      keepFace]
    omega
  · have adjacent : r a = b := by
      by_contra notNext
      exact occupied ⟨⟨r a, moveA, notNext⟩, ⟨1, by simp⟩⟩
    exact (code.deleteEdge_isPlanar_iff_adjacent w a adjacent).mpr plane

end Undec.Core.Holant.Source.MapCode
