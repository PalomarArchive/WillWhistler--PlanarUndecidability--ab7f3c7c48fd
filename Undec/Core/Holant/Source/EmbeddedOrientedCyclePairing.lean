module

public import Undec.Core.Holant.Source.PermutationCrossPairingTrace
public import Undec.Core.Holant.Source.PermutationTraceEmbedding

/-!
# Orientation-compatible cycle pairing inside a larger carrier

The pure oriented interface calculation lives on `Fin n ⊕ Fin n`.  A real
map contains many other darts, so its two displayed interface cycles form
only an embedded subcarrier.  This module transports the exact swap
schedule through an arbitrary embedding and proves safety in the ambient
two-permutation system.

The assumptions are precisely local:

* the embedding semiconjugates the two separate predecessor cycles to the
  ambient left generator; and
* the two displayed sides are initially in distinct ambient generated
  components.

The first mapped swap is therefore a component merge.  Every subsequent
mapped swap is a left-cycle split, obtained by mapping the small carrier's
explicit two-step cycle witness.  No map, diagram, Euler characteristic,
surface, planarity, or substitution declaration appears here.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

namespace PermutationSystem

variable {γ : Type*}

/-- The orientation-compatible interface schedule mapped into an arbitrary
ambient carrier. -/
def embeddedOrientedCutSwapTrace
    (n : ℕ)
    (embedding :
      (Fin n ⊕ Fin n) ↪ γ) :
    List (SwapInstruction γ) :=
  mapSwapTrace embedding
    (orientedCutSwapTrace n)

/-- Point-list form of the safe-trace constructor after embedding the
corresponding cross-pair instructions.  This keeps an audit obligation
indexed by the original interface positions rather than by opaque mapped
instruction records. -/
theorem safeRotationTrace_map_crossSwapTrace_of_prefix
    {α β : Type*}
    [Fintype γ] [DecidableEq γ]
    [DecidableEq α] [DecidableEq β]
    (embedding : (α ⊕ β) ↪ γ)
    (equivalence : α ≃ β)
    (points : List α)
    (system : PermutationSystem γ)
    (hsafe :
      ∀ prior point suffix,
        points = prior ++ point :: suffix →
          SafeRotationInstruction
            ((crossSwapInstruction
              equivalence point).map
                embedding)
            (applySwapTrace
              (mapSwapTrace embedding
                (crossSwapTrace
                  equivalence prior))
              system)) :
    SafeRotationTrace
      (mapSwapTrace embedding
        (crossSwapTrace equivalence points))
      system := by
  induction points generalizing system with
  | nil =>
      exact SafeRotationTrace.nil system
  | cons point remaining
      inductionHypothesis =>
      apply SafeRotationTrace.cons
      · simpa [crossSwapTrace,
          mapSwapTrace,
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
          List.map_cons, mapSwapTrace,
          applySwapTrace] using
          hcurrent

/-- An embedded orientation-compatible schedule is safe under exactly the
displayed cycle and component-separation hypotheses. -/
theorem safeRotationTrace_embeddedOrientedCutSwapTrace
    [Fintype γ] [DecidableEq γ]
    (n : ℕ)
    (embedding :
      (Fin n ⊕ Fin n) ↪ γ)
    (system : PermutationSystem γ)
    (hrotation :
      Function.Semiconj embedding
        (Permutation.separateInterfaceRotation n)
        system.left)
    (hseparate :
      ∀ position : Fin n,
        ¬ system.Connected
          (embedding (.inl position))
          (embedding
            (.inr
              (((finRotate n).trans
                Fin.revPerm) position)))) :
    SafeRotationTrace
      (embeddedOrientedCutSwapTrace
        n embedding)
      system := by
  rw [embeddedOrientedCutSwapTrace,
    orientedCutSwapTrace,
    List.ofFn_id]
  apply
    safeRotationTrace_map_crossSwapTrace_of_prefix
  intro prior position suffix
    hdecomposition
  by_cases hprior :
      prior = []
  · subst prior
    simpa [crossSwapTrace,
      mapSwapTrace,
      applySwapTrace,
      crossSwapInstruction,
      SwapInstruction.map] using
      SafeRotationInstruction.merge
        system
        (embedding (.inl position))
        (embedding
          (.inr
            (((finRotate n).trans
              Fin.revPerm) position)))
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
    let interfaceSystem :
        PermutationSystem
          (Fin n ⊕ Fin n) :=
      { left :=
          Permutation.separateInterfaceRotation n
        right := 1 }
    have hsmallSame :
        (applySwapTrace
              (crossSwapTrace
                ((finRotate n).trans
                  Fin.revPerm)
                prior)
              interfaceSystem).left.SameCycle
          (.inl position)
          (.inr
            (((finRotate n).trans
              Fin.revPerm) position)) := by
      rw [
        applySwapTrace_crossSwapTrace
          ((finRotate n).trans
            Fin.revPerm)
          prior hnodup interfaceSystem]
      exact
        Permutation.sameCycle_partialCross_mul_separateInterfaceRotation
          n prior.toFinset position
          hcurrentNot hpredecessor
    have hintertwines :
        Function.Semiconj embedding
          (applySwapTrace
            (crossSwapTrace
              ((finRotate n).trans
                Fin.revPerm)
              prior)
            interfaceSystem).left
          (applySwapTrace
            (mapSwapTrace embedding
              (crossSwapTrace
                ((finRotate n).trans
                  Fin.revPerm)
                prior))
            system).left :=
      applySwapTrace_left_semiconj
        embedding
        (crossSwapTrace
          ((finRotate n).trans
            Fin.revPerm)
          prior)
        interfaceSystem system hrotation
    have hambientSame :
        (applySwapTrace
              (mapSwapTrace embedding
                (crossSwapTrace
                  ((finRotate n).trans
                    Fin.revPerm)
                  prior))
              system).left.SameCycle
          (embedding (.inl position))
          (embedding
            (.inr
              (((finRotate n).trans
                Fin.revPerm) position))) :=
      Permutation.sameCycle_map_of_semiconj
        embedding
        (applySwapTrace
          (crossSwapTrace
            ((finRotate n).trans
              Fin.revPerm)
            prior)
          interfaceSystem).left
        (applySwapTrace
          (mapSwapTrace embedding
            (crossSwapTrace
              ((finRotate n).trans
                Fin.revPerm)
              prior))
          system).left
        hintertwines hsmallSame
    simpa [crossSwapInstruction,
      SwapInstruction.map] using
      SafeRotationInstruction.split
        (applySwapTrace
          (mapSwapTrace embedding
            (crossSwapTrace
              ((finRotate n).trans
                Fin.revPerm)
              prior))
          system)
        (embedding (.inl position))
        (embedding
          (.inr
            (((finRotate n).trans
              Fin.revPerm) position)))
        hambientSame

/-- The embedded orientation-compatible schedule weakly decreases ambient
Euler potential. -/
theorem eulerPotential_apply_embeddedOrientedCutSwapTrace_le
    [Fintype γ] [DecidableEq γ]
    (n : ℕ)
    (embedding :
      (Fin n ⊕ Fin n) ↪ γ)
    (system : PermutationSystem γ)
    (hrotation :
      Function.Semiconj embedding
        (Permutation.separateInterfaceRotation n)
        system.left)
    (hseparate :
      ∀ position : Fin n,
        ¬ system.Connected
          (embedding (.inl position))
          (embedding
            (.inr
              (((finRotate n).trans
                Fin.revPerm) position)))) :
    (applySwapTrace
        (embeddedOrientedCutSwapTrace
          n embedding)
        system).eulerPotential ≤
      system.eulerPotential :=
  eulerPotential_applySwapTrace_le_of_safe
    (embeddedOrientedCutSwapTrace
      n embedding)
    system
    (safeRotationTrace_embeddedOrientedCutSwapTrace
      n embedding system
      hrotation hseparate)

end PermutationSystem

end Undec.Core.Holant.Source
