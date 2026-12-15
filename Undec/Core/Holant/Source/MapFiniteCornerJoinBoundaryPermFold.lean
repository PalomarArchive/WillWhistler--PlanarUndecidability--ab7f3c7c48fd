module

public import Undec.Core.Holant.Source.MapFiniteCornerJoinBoundarySemiconjugacy
public import Undec.Core.Holant.Source.PermutationMarkedSegmentSwap
public import Undec.Core.Holant.Source.PermutationFreshSwapFold
public import Undec.Core.Holant.Source.MapFiniteCornerJoinFreshTarget

/-!
# Permutation form of a labeled boundary join fold

`FixedDartMap.boundaryStepFold` is the function-valued compact face
successor used by the physical semiconjugacy theorem. Since its
initial successor is a permutation and every join swaps two outputs,
the same fold has a canonical `Equiv.Perm` form. The pointwise bridge
lets marked first-return arguments use the actual boundary schedule.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.FixedDartMap

open Equiv Equiv.Perm
open Undec.Core.Holant.Source.Permutation

def boundaryPermFold
    {n : ℕ} {α : Type*} [DecidableEq α]
    (start : Equiv.Perm α)
    (packet : List ((Fin n × Fin n) × (α × α))) :
    Equiv.Perm α :=
  packet.foldl (fun current entry =>
    swap entry.2.1 entry.2.2 * current) start

theorem boundaryPermFold_apply
    {n : ℕ} {α : Type*} [DecidableEq α]
    (start : Equiv.Perm α)
    (packet : List ((Fin n × Fin n) × (α × α)))
    (point : α) :
    boundaryPermFold start packet point =
      boundaryStepFold (fun x => start x) packet point := by
  induction packet generalizing start with
  | nil => rfl
  | cons entry rest ih =>
      change boundaryPermFold
          (swap entry.2.1 entry.2.2 * start) rest point =
        boundaryStepFold
          (fun x => swap entry.2.1 entry.2.2 (start x))
          rest point
      exact ih _

theorem boundaryPermFold_eq_swapFoldFrom
    {n : ℕ} {α : Type*} [DecidableEq α]
    (start : Equiv.Perm α)
    (packet : List ((Fin n × Fin n) × (α × α))) :
    boundaryPermFold start packet =
      swapFoldFrom start (packet.map Prod.snd) := by
  induction packet generalizing start with
  | nil => rfl
  | cons entry rest ih =>
      change boundaryPermFold
          (swap entry.2.1 entry.2.2 * start) rest =
        swapFoldFrom
          (swap entry.2.1 entry.2.2 * start)
          (rest.map Prod.snd)
      exact ih _

/-- Distinct physical corner sites have distinct compact target
labels when their initial rotation targets are known. -/
theorem labelFresh_of_siteFresh
    {n : ℕ} {α : Type*}
    (state : FixedDartMap n) (hwell : state.val.WellFormed)
    (embed : α → Fin n)
    (earlier later : (Fin n × Fin n) × (α × α))
    (hearlier :
      state.rotationTarget earlier.1.1 = embed earlier.2.1 ∧
      state.rotationTarget earlier.1.2 = embed earlier.2.2)
    (hlater :
      state.rotationTarget later.1.1 = embed later.2.1 ∧
      state.rotationTarget later.1.2 = embed later.2.2)
    (hfresh : LabeledPacketFresh earlier later) :
    FreshPair earlier.2 later.2 := by
  have hinjective := state.rotationTarget_injective hwell
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro heq
    apply hfresh.1
    apply hinjective
    rw [hlater.1, hearlier.1, heq]
  · intro heq
    apply hfresh.2.1
    apply hinjective
    rw [hlater.1, hearlier.2, heq]
  · intro heq
    apply hfresh.2.2.1
    apply hinjective
    rw [hlater.2, hearlier.1, heq]
  · intro heq
    apply hfresh.2.2.2
    apply hinjective
    rw [hlater.2, hearlier.2, heq]

theorem labelPairwise_of_siteFresh
    {n : ℕ} {α : Type*} [DecidableEq α]
    (state : FixedDartMap n) (hwell : state.val.WellFormed)
    (embed : α → Fin n)
    (packet : List ((Fin n × Fin n) × (α × α)))
    (hinitial : ∀ entry ∈ packet,
      state.rotationTarget entry.1.1 = embed entry.2.1 ∧
      state.rotationTarget entry.1.2 = embed entry.2.2)
    (hfresh : packet.Pairwise LabeledPacketFresh) :
    (packet.map Prod.snd).Pairwise FreshPair := by
  induction packet with
  | nil => simp
  | cons entry rest ih =>
      have hhead := hinitial entry (by simp)
      have htail : ∀ item ∈ rest,
          state.rotationTarget item.1.1 = embed item.2.1 ∧
          state.rotationTarget item.1.2 = embed item.2.2 := by
        intro item hitem
        exact hinitial item (by simp [hitem])
      have hpair := List.pairwise_cons.mp hfresh
      apply List.pairwise_cons.mpr
      constructor
      · intro labels hlabels
        obtain ⟨item, hitem, rfl⟩ := List.mem_map.mp hlabels
        exact labelFresh_of_siteFresh state hwell embed
          entry item hhead (htail item hitem)
            (hpair.1 item hitem)
      · exact ih htail hpair.2

/-- A labeled join packet whose two targets are marked at every step
transports the exact first-return permutation by the same output
swaps as the compact boundary face successor. -/
theorem boundaryPermFold_firstReturn
    {n : ℕ} {α : Type*} [DecidableEq α]
    (start next : Equiv.Perm α)
    (marked : Set α)
    (packet : List ((Fin n × Fin n) × (α × α)))
    (hmarked : ∀ entry ∈ packet,
      entry.2.1 ∈ marked ∧ entry.2.2 ∈ marked)
    (hreturn : FirstReturnOnMarked start marked next) :
    FirstReturnOnMarked
      (boundaryPermFold start packet) marked
      (boundaryPermFold next packet) := by
  induction packet generalizing start next with
  | nil => exact hreturn
  | cons entry rest ih =>
      have hhead := hmarked entry (by simp)
      have htail : ∀ item ∈ rest,
          item.2.1 ∈ marked ∧ item.2.2 ∈ marked := by
        intro item hitem
        exact hmarked item (by simp [hitem])
      change FirstReturnOnMarked
        (boundaryPermFold
          (swap entry.2.1 entry.2.2 * start) rest) marked
        (boundaryPermFold
          (swap entry.2.1 entry.2.2 * next) rest)
      exact ih _ _ htail
        (FirstReturnOnMarked.swap start marked next
          entry.2.1 entry.2.2 hhead.1 hhead.2 hreturn)

/-- Closure of the marked set is preserved by a packet of swaps at
marked targets. -/
theorem boundaryPermFold_markedClosed
    {n : ℕ} {α : Type*} [DecidableEq α]
    (next : Equiv.Perm α) (marked : Set α)
    (packet : List ((Fin n × Fin n) × (α × α)))
    (hmarked : ∀ entry ∈ packet,
      entry.2.1 ∈ marked ∧ entry.2.2 ∈ marked)
    (hclosed : ∀ point ∈ marked, next point ∈ marked) :
    ∀ point ∈ marked,
      boundaryPermFold next packet point ∈ marked := by
  induction packet generalizing next with
  | nil => exact hclosed
  | cons entry rest ih =>
      have hhead := hmarked entry (by simp)
      have htail : ∀ item ∈ rest,
          item.2.1 ∈ marked ∧ item.2.2 ∈ marked := by
        intro item hitem
        exact hmarked item (by simp [hitem])
      change ∀ point ∈ marked,
        boundaryPermFold
          (swap entry.2.1 entry.2.2 * next) rest point ∈ marked
      apply ih _ htail
      intro point hpoint
      have hnext := hclosed point hpoint
      by_cases hfirst : next point = entry.2.1
      · simpa [hfirst] using hhead.2
      by_cases hsecond : next point = entry.2.2
      · simpa [hsecond] using hhead.1
      · simpa [Equiv.swap_apply_of_ne_of_ne hfirst hsecond]
          using hnext

/-- The physical fold's full-map face step is the embedded action of
the compact permutation fold. -/
theorem joinFold_labeledBoundaryPermFaceStep
    {n : ℕ} {α : Type*} [DecidableEq α]
    (state : FixedDartMap n)
    (embed : α → Fin n) (hinjective : Function.Injective embed)
    (start : Equiv.Perm α)
    (hstart : ∀ point,
      state.faceStep (embed point) = embed (start point))
    (packet : List ((Fin n × Fin n) × (α × α)))
    (hpacket : LabeledBoundaryJoinSchedule embed state packet)
    (point : α) :
    (state.joinFold (packet.map Prod.fst)).faceStep
        (embed point) =
      embed (boundaryPermFold start packet point) := by
  rw [boundaryPermFold_apply]
  exact state.joinFold_labeledBoundaryFaceStep
    embed hinjective (fun x => start x) hstart packet hpacket point

end Undec.Core.Holant.Source.FixedDartMap
