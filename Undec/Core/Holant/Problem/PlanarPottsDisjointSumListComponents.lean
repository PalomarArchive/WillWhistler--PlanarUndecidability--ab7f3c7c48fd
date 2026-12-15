module

public import Undec.Core.Holant.Problem.PlanarPottsDisjointSumList
public import Undec.Core.Holant.Source.MapDisjointSumConnectedSides
public import Undec.Core.Holant.Source.MapDisjointSumJoin
public import Undec.Core.Holant.Source.MapFixedDartComponentPairCongr
public import Mathlib.Tactic

/-!
# Component separation in a numbered left fold of disjoint maps

The first map occupies a fixed initial interval of the final fold. No
later disjoint summand can connect a dart in that interval to a dart
outside it. The proof works for arbitrary well-formed summands and does
not require individual connectedness or a planar embedding.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts

open Undec.Core.Holant.Source

theorem disjointSumList_wellFormed
    (head : MapCode) (tail : List MapCode)
    (hhead : head.WellFormed)
    (htail : ∀ code ∈ tail, code.WellFormed) :
    (disjointSumList head tail).WellFormed := by
  unfold disjointSumList
  induction tail generalizing head with
  | nil => simpa using hhead
  | cons next rest ih =>
      simp only [List.foldl_cons]
      exact ih (head.disjointSum next)
        (head.disjointSum_wellFormed next hhead
          (htail next (by simp)))
        (fun code hmem => htail code (by simp [hmem]))

theorem disjointSumList_append_singleton
    (head : MapCode) (tail : List MapCode) (next : MapCode) :
    disjointSumList head (tail ++ [next]) =
      (disjointSumList head tail).disjointSum next := by
  simp [disjointSumList]

theorem disjointSumList_notConnected_initial_interval
    (head : MapCode) (tail : List MapCode)
    (hhead : head.WellFormed)
    (htail : ∀ code ∈ tail, code.WellFormed)
    (first second : Fin (disjointSumList head tail).dartCount)
    (hfirst : first.val < head.dartCount)
    (hsecond : head.dartCount ≤ second.val) :
    ¬ ((disjointSumList head tail).componentPermutationSystem
      (disjointSumList_wellFormed head tail hhead htail)).Connected
        first second := by
  induction tail using List.reverseRecOn with
  | nil =>
      simp [disjointSumList] at hsecond
      omega
  | append_singleton pre next ih =>
      let before := disjointSumList head pre
      have hprefix : ∀ code ∈ pre, code.WellFormed := by
        intro code hmem
        exact htail code (by simp [hmem])
      have hnext : next.WellFormed :=
        htail next (by simp)
      have hbefore := disjointSumList_wellFormed head pre hhead hprefix
      have hcount : head.dartCount ≤ before.dartCount := by
        rw [disjointSumList_dartCount]
        omega
      have heq : disjointSumList head (pre ++ [next]) =
          before.disjointSum next :=
        disjointSumList_append_singleton head pre next
      let first' : Fin (before.disjointSum next).dartCount :=
        Fin.cast (congrArg MapCode.dartCount heq) first
      let second' : Fin (before.disjointSum next).dartCount :=
        Fin.cast (congrArg MapCode.dartCount heq) second
      have hfirstVal : first'.val = first.val := by simp [first']
      have hsecondVal : second'.val = second.val := by simp [second']
      have hresult :
          ¬ ((before.disjointSum next).componentPermutationSystem
              (before.disjointSum_wellFormed next hbefore hnext)).Connected
                first' second' := by
        by_cases hinside : second'.val < before.dartCount
        · let firstBefore : Fin before.dartCount :=
            ⟨first'.val, by omega⟩
          let secondBefore : Fin before.dartCount :=
            ⟨second'.val, hinside⟩
          have hfirstEq : first' =
              finSumFinEquiv (Sum.inl firstBefore :
                Fin before.dartCount ⊕ Fin next.dartCount) := by
            apply Fin.ext
            rfl
          have hsecondEq : second' =
              finSumFinEquiv (Sum.inl secondBefore :
                Fin before.dartCount ⊕ Fin next.dartCount) := by
            apply Fin.ext
            rfl
          rw [hfirstEq, hsecondEq,
            before.disjointSum_connected_left_iff next hbefore hnext]
          exact ih hprefix firstBefore secondBefore
            (by simpa [firstBefore, hfirstVal] using hfirst)
            (by simpa [secondBefore, hsecondVal] using hsecond)
        · let firstBefore : Fin before.dartCount :=
            ⟨first'.val, by omega⟩
          let secondNext : Fin next.dartCount :=
            ⟨second'.val - before.dartCount, by
              have hbound := second'.isLt
              change second'.val < before.dartCount + next.dartCount at hbound
              omega⟩
          have hfirstEq : first' =
              finSumFinEquiv (Sum.inl firstBefore :
                Fin before.dartCount ⊕ Fin next.dartCount) := by
            apply Fin.ext
            rfl
          have hsecondEq : second' =
              finSumFinEquiv (Sum.inr secondNext :
                Fin before.dartCount ⊕ Fin next.dartCount) := by
            apply Fin.ext
            simp [secondNext]
            omega
          rw [hfirstEq, hsecondEq]
          exact before.disjointSum_not_connected_left_right next
            hbefore hnext firstBefore secondNext
      let folded : FixedDartMap
          (disjointSumList head (pre ++ [next])).dartCount :=
        ⟨before.disjointSum next,
          congrArg MapCode.dartCount heq.symm⟩
      let literal : FixedDartMap
          (disjointSumList head (pre ++ [next])).dartCount :=
        ⟨disjointSumList head (pre ++ [next]), rfl⟩
      have hfixed : folded = literal := Subtype.ext heq.symm
      have htransport := FixedDartMap.notConnected_fixed_of_eq
        folded literal hfixed
        (before.disjointSum_wellFormed next hbefore hnext)
        (disjointSumList_wellFormed head (pre ++ [next]) hhead htail)
        first second (by simpa [folded, first', second'] using hresult)
      simpa [literal] using htransport

end Undec.Core.Holant.Problem.Potts
