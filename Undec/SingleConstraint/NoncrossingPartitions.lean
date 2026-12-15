module

public import Undec.SingleConstraint.GadgetContents
public import Mathlib.Data.List.TakeWhile

/-! The combinatorics of noncrossing partitions of a cyclic list. -/

@[expose] public section

namespace Undec.SingleConstraint

/-- A list of block labels is noncrossing if its cyclic order contains no
four positions alternating between two distinct blocks. A linear
enumeration suffices since the smallest of four alternating positions
can be chosen first. -/
def NoncrossingLabels {α : Type} (labels : List α) : Prop :=
  ∀ a b, a ≠ b → ¬ List.Sublist [a, b, a, b] labels

theorem NoncrossingLabels.sublist {α : Type} {small large : List α}
    (plane : NoncrossingLabels large) (sub : List.Sublist small large) : NoncrossingLabels small :=
  fun a b distinct bad => plane a b distinct (bad.trans sub)

private theorem cross_of_gap {α : Type} {front gap suffix : List α} {a b : α}
    (ha : a ∈ front) (hb : b ∈ gap) (hc : b ∈ suffix) :
    List.Sublist [a, b, a, b] (front ++ gap ++ a :: suffix) := by
  have start := (List.singleton_sublist.mpr ha).append (List.singleton_sublist.mpr hb)
  have finish := (List.singleton_sublist.mpr hc).cons_cons a
  exact start.append finish

private theorem exists_interval_block_of_length {α : Type} [DecidableEq α] (n : ℕ) :
    ∀ labels : List α, labels.length = n → labels ≠ [] → NoncrossingLabels labels →
      ∃ (a : α) (before after : List α) (size : ℕ),
        0 < size ∧ labels = before ++ List.replicate size a ++ after ∧ a ∉ before ++ after := by
  induction n using Nat.strong_induction_on with
  | h n smaller => ?_
  intro labels length nonempty plane
  rcases labels with _ | ⟨a, rest⟩
  · exact (nonempty rfl).elim
  let isA (x : α) : Bool := decide (x = a)
  let run := (a :: rest).takeWhile isA
  let rest' := (a :: rest).dropWhile isA
  have whole : run ++ rest' = a :: rest := List.takeWhile_append_dropWhile
  have aMem : a ∈ run := by simp [run, isA]
  have runSame (b : α) (hb : b ∈ run) : b = a := by
    have eq := List.mem_takeWhile_imp (p := isA) (l := a :: rest) hb
    simpa only [isA, decide_eq_true_eq] using eq
  by_cases noA : a ∈ rest'
  · let notA (x : α) : Bool := decide (x ≠ a)
    let gap := rest'.takeWhile notA
    let tail := rest'.dropWhile notA
    have regroup : gap ++ tail = rest' := List.takeWhile_append_dropWhile
    have gapSame (b : α) (hb : b ∈ gap) : b ≠ a := by
      have eq := List.mem_takeWhile_imp (p := notA) (l := rest') hb
      simpa only [notA, decide_eq_true_eq] using eq
    have gapNotA : a ∉ gap := fun hm => gapSame a hm rfl
    have tailNonempty : tail ≠ [] := by
      intro empty
      apply gapNotA
      have eq : gap = rest' := (List.append_nil _).symm.trans ((congrArg (gap ++ ·) empty).symm.trans regroup)
      exact eq.symm ▸ noA
    obtain ⟨b, suffix, tailEq⟩ := List.exists_cons_of_ne_nil tailNonempty
    have lastRoot : b = a := by
      have stop := List.head_dropWhile_not notA (l := rest') tailNonempty
      have bHead : tail.head tailNonempty = b := by simp [tailEq]
      change notA (tail.head tailNonempty) = false at stop
      rw [bHead] at stop
      change decide (b ≠ a) = false at stop
      simpa using stop
    subst b
    have words : a :: rest = run ++ gap ++ a :: suffix := by
      rw [List.append_assoc, ← tailEq, regroup, whole]
    have gapNonempty : gap ≠ [] := by
      intro empty
      have restStarts : rest' = a :: suffix := by simpa only [empty, List.nil_append, tailEq] using regroup.symm
      have stop := List.head?_dropWhile_not isA (a :: rest)
      change (match rest'.head? with | some x => isA x = false | none => True) at stop
      simp [restStarts, isA] at stop
    have gapSub : List.Sublist gap (a :: rest) := by
      rw [words]
      exact (List.sublist_append_right run gap).trans (List.sublist_append_left (run ++ gap) (a :: suffix))
    have gapDisjoint (b : α) (hb : b ∈ gap) : b ∉ run ++ a :: suffix := by
      have different : b ≠ a := gapSame b hb
      intro outside
      rcases List.mem_append.mp outside with inRun | afterGap
      · exact different (runSame b inRun)
      · rcases List.mem_cons.mp afterGap with rfl | hs
        · exact different rfl
        · exact plane a b different.symm (words.symm ▸ cross_of_gap aMem hb hs)
    have shorter : gap.length < n := by
      have size := congrArg List.length words
      simp only [List.length_cons, List.length_append] at length size
      omega
    obtain ⟨b, before, after, size, positive, gapEq, outside⟩ :=
      smaller gap.length shorter gap rfl gapNonempty (plane.sublist gapSub)
    have bMem : b ∈ gap := by rw [gapEq]; simp [List.mem_replicate, positive.ne']
    refine ⟨b, run ++ before, after ++ a :: suffix, size, positive, ?_, ?_⟩
    · rw [words, gapEq]
      simp only [List.append_assoc]
    · intro mem
      have external := gapDisjoint b bMem
      simp only [List.mem_append] at mem external outside
      tauto
  · refine ⟨a, [], rest', run.length, List.length_pos_of_mem aMem, ?_, by simpa using noA⟩
    have same : run = List.replicate run.length a := List.eq_replicate_of_mem runSame
    simpa only [List.nil_append, ← same] using whole.symm

/-- A nonempty noncrossing partition has a complete block that occupies
an interval. Removing that block leaves a shorter noncrossing list. -/
theorem NoncrossingLabels.exists_interval_block {α : Type} [DecidableEq α]
    (labels : List α) (nonempty : labels ≠ []) (plane : NoncrossingLabels labels) :
    ∃ (a : α) (before after : List α) (size : ℕ),
      0 < size ∧ labels = before ++ List.replicate size a ++ after ∧ a ∉ before ++ after :=
  exists_interval_block_of_length labels.length labels rfl nonempty plane

end Undec.SingleConstraint
