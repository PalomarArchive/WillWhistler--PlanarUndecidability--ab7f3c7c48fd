module

public import Undec.Core.Holant.Source.MapFiniteCornerJoinBoundarySemiconjugacy

/-!
# Unused corner targets through a fixed-dart join packet

Joining other corners does not change the rotation target of a fixed
corner. The proof uses injectivity of the current rotation, which
persists under every raw corner join. This lets a physical packet
precompute its distinct W/N/E/S target labels from the initial map.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.FixedDartMap

theorem rotationTarget_injective
    {n : ℕ} (state : FixedDartMap n)
    (hwell : state.val.WellFormed) :
    Function.Injective state.rotationTarget := by
  rcases state with ⟨code, hcount⟩
  cases hcount
  exact hwell.1.1

theorem join_rotationTarget_of_fresh
    {n : ℕ} (state : FixedDartMap n)
    (hwell : state.val.WellFormed)
    (site : Fin n × Fin n) (probe : Fin n)
    (hfirst : probe ≠ site.1) (hsecond : probe ≠ site.2) :
    (state.join site).rotationTarget probe =
      state.rotationTarget probe := by
  rw [state.join_rotationTarget site probe]
  apply Equiv.swap_apply_of_ne_of_ne
  · intro h
    exact hfirst ((state.rotationTarget_injective hwell) h)
  · intro h
    exact hsecond ((state.rotationTarget_injective hwell) h)

theorem joinFold_rotationTarget_of_fresh
    {n : ℕ} (state : FixedDartMap n)
    (hwell : state.val.WellFormed)
    (sites : List (Fin n × Fin n)) (probe : Fin n)
    (hfresh : ∀ site ∈ sites,
      probe ≠ site.1 ∧ probe ≠ site.2) :
    (state.joinFold sites).rotationTarget probe =
      state.rotationTarget probe := by
  induction sites generalizing state with
  | nil => rfl
  | cons site rest ih =>
      have hhead := hfresh site (by simp)
      have htail : ∀ item ∈ rest,
          probe ≠ item.1 ∧ probe ≠ item.2 := by
        intro item hitem
        exact hfresh item (by simp [hitem])
      change ((state.join site).joinFold rest).rotationTarget probe =
        state.rotationTarget probe
      exact (ih (state.join site)
        (state.join_wellFormed hwell site) htail).trans
          (state.join_rotationTarget_of_fresh
            hwell site probe hhead.1 hhead.2)

def LabeledPacketFresh
    {n : ℕ} {α : Type*}
    (earlier later : (Fin n × Fin n) × (α × α)) : Prop :=
  later.1.1 ≠ earlier.1.1 ∧
    later.1.1 ≠ earlier.1.2 ∧
    later.1.2 ≠ earlier.1.1 ∧
    later.1.2 ≠ earlier.1.2

/-- Pairwise distinct physical corner sites make all later target
labels stable. A labeled schedule therefore needs only initial
target identifications and a checked freshness certificate. -/
theorem labeledBoundaryJoinSchedule_of_fresh
    {n : ℕ} {α : Type*}
    (state : FixedDartMap n)
    (hwell : state.val.WellFormed)
    (embed : α → Fin n)
    (packet : List ((Fin n × Fin n) × (α × α)))
    (hinitial : ∀ entry ∈ packet,
      state.rotationTarget entry.1.1 = embed entry.2.1 ∧
      state.rotationTarget entry.1.2 = embed entry.2.2)
    (hfresh : packet.Pairwise LabeledPacketFresh) :
    LabeledBoundaryJoinSchedule embed state packet := by
  induction packet generalizing state with
  | nil => trivial
  | cons entry rest ih =>
      have hhead := hinitial entry (by simp)
      have hrestInitial : ∀ item ∈ rest,
          (state.join entry.1).rotationTarget item.1.1 = embed item.2.1 ∧
          (state.join entry.1).rotationTarget item.1.2 = embed item.2.2 := by
        intro item hitem
        have hold := hinitial item (by simp [hitem])
        have hdistinct := (List.pairwise_cons.mp hfresh).1 item hitem
        constructor
        · rw [state.join_rotationTarget_of_fresh hwell entry.1
            item.1.1 hdistinct.1 hdistinct.2.1]
          exact hold.1
        · rw [state.join_rotationTarget_of_fresh hwell entry.1
            item.1.2 hdistinct.2.2.1 hdistinct.2.2.2]
          exact hold.2
      exact ⟨hhead.1, hhead.2,
        ih (state.join entry.1) (state.join_wellFormed hwell entry.1)
          hrestInitial (List.pairwise_cons.mp hfresh).2⟩

end Undec.Core.Holant.Source.FixedDartMap
