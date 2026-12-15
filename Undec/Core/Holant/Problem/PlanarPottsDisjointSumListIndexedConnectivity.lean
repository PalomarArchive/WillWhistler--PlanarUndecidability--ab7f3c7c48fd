module

public import Undec.Core.Holant.Problem.PlanarPottsDisjointSumListIndexedRotation
public import Undec.Core.Holant.Source.MapDisjointSumConnectedSides
public import Undec.Core.Holant.Source.MapFiniteCornerJoinDistinctVertexConnectivity
public import Undec.Core.Holant.Source.MapComponentReachability
public import Mathlib.Tactic

/-!
# Connectivity inside an indexed disjoint-sum block

The variable-size list fold does not change connectivity within any
one of its blocks. This is the component counterpart of the literal
indexed rotation theorem and permits fixed inside connected gadgets to
be treated as connected subgraphs of a global numbered forest.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts

open Undec.Core.Holant.Source

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem disjointSumList_connected_prefix
    (head : MapCode) (tail : List MapCode)
    (hhead : head.WellFormed)
    (htail : ∀ code ∈ tail, code.WellFormed)
    (first second : Fin head.dartCount)
    (hlocal : (head.componentPermutationSystem hhead).Connected
      first second) :
    ((disjointSumList head tail).componentPermutationSystem
      (disjointSumList_wellFormed head tail hhead htail)).Connected
        (disjointSumListPrefixDart head tail first)
        (disjointSumListPrefixDart head tail second) := by
  induction tail generalizing head with
  | nil => simpa [disjointSumList, disjointSumListPrefixDart] using hlocal
  | cons next rest ih =>
      let middle := head.disjointSum next
      have hnext : next.WellFormed := htail next (by simp)
      have hmiddle : middle.WellFormed :=
        head.disjointSum_wellFormed next hhead hnext
      have hrest : ∀ code ∈ rest, code.WellFormed := by
        intro code hmem
        exact htail code (by simp [hmem])
      have hmiddleConnected :
          (middle.componentPermutationSystem hmiddle).Connected
            (finSumFinEquiv (Sum.inl first))
            (finSumFinEquiv (Sum.inl second)) :=
        (head.disjointSum_connected_left_iff next hhead hnext
          first second).2 hlocal
      have hfirst : disjointSumListPrefixDart head (next :: rest) first =
          disjointSumListPrefixDart middle rest
            (finSumFinEquiv (Sum.inl first)) := Fin.ext rfl
      have hsecond : disjointSumListPrefixDart head (next :: rest) second =
          disjointSumListPrefixDart middle rest
            (finSumFinEquiv (Sum.inl second)) := Fin.ext rfl
      change ((disjointSumList middle rest).componentPermutationSystem
        (disjointSumList_wellFormed middle rest hmiddle hrest)).Connected
          (disjointSumListPrefixDart head (next :: rest) first)
          (disjointSumListPrefixDart head (next :: rest) second)
      rw [hfirst, hsecond]
      exact ih middle hmiddle hrest _ _ hmiddleConnected

/-- Connectivity in any indexed tail block survives the complete
numbered left fold, even when block dart counts differ. -/
theorem disjointSumList_connected_block
    (head : MapCode) (tail : List MapCode)
    (hhead : head.WellFormed)
    (htail : ∀ code ∈ tail, code.WellFormed)
    (index : Fin tail.length)
    (first second : Fin tail[index.val].dartCount)
    (hlocal :
      (tail[index.val].componentPermutationSystem
        (htail tail[index.val] (List.getElem_mem ..))).Connected
          first second) :
    ((disjointSumList head tail).componentPermutationSystem
      (disjointSumList_wellFormed head tail hhead htail)).Connected
        (disjointSumListBlockDart head tail index first)
        (disjointSumListBlockDart head tail index second) := by
  induction tail generalizing head with
  | nil => exact Fin.elim0 index
  | cons block rest ih =>
      cases index using Fin.cases with
      | zero =>
          change Fin block.dartCount at first second
          have hblock : block.WellFormed := htail block (by simp)
          have hmiddle : (head.disjointSum block).WellFormed :=
            head.disjointSum_wellFormed block hhead hblock
          have hrest : ∀ code ∈ rest, code.WellFormed := by
            intro code hmem
            exact htail code (by simp [hmem])
          have hwithin :
              ((head.disjointSum block).componentPermutationSystem
                hmiddle).Connected
                  (finSumFinEquiv (Sum.inr first))
                  (finSumFinEquiv (Sum.inr second)) :=
            (head.disjointSum_connected_right_iff block hhead hblock
              first second).2 hlocal
          have hprefix := disjointSumList_connected_prefix
            (head.disjointSum block) rest hmiddle hrest
            (finSumFinEquiv (Sum.inr first))
            (finSumFinEquiv (Sum.inr second)) hwithin
          change ((disjointSumList (head.disjointSum block) rest).componentPermutationSystem
            (disjointSumList_wellFormed (head.disjointSum block)
              rest hmiddle hrest)).Connected
                (disjointSumListBlockDart head (block :: rest) 0 first)
                (disjointSumListBlockDart head (block :: rest) 0 second)
          simpa only [disjointSumListBlockDart_cons_zero] using hprefix
      | succ index =>
          change Fin rest[index.val].dartCount at first second
          have hblock : block.WellFormed := htail block (by simp)
          have hmiddle : (head.disjointSum block).WellFormed :=
            head.disjointSum_wellFormed block hhead hblock
          have hrest : ∀ code ∈ rest, code.WellFormed := by
            intro code hmem
            exact htail code (by simp [hmem])
          have hnext := ih (head.disjointSum block) hmiddle hrest
            index first second hlocal
          change ((disjointSumList (head.disjointSum block) rest).componentPermutationSystem
            (disjointSumList_wellFormed (head.disjointSum block)
              rest hmiddle hrest)).Connected
                (disjointSumListBlockDart head (block :: rest)
                  index.succ first)
                (disjointSumListBlockDart head (block :: rest)
                  index.succ second)
          simpa only [disjointSumListBlockDart_cons_succ] using hnext

/-- Every dart beyond the initial head interval lies in exactly some
numbered tail block. The statement allows variable block sizes. -/
theorem disjointSumListBlockDart_exists
    (head : MapCode) (tail : List MapCode)
    (dart : Fin (disjointSumList head tail).dartCount)
    (hhead : head.dartCount ≤ dart.val) :
    ∃ index : Fin tail.length,
      ∃ inside : Fin tail[index.val].dartCount,
        disjointSumListBlockDart head tail index inside = dart := by
  induction tail generalizing head with
  | nil =>
      have hdart : dart.val < head.dartCount := by
        simpa [disjointSumList] using dart.isLt
      omega
  | cons block rest ih =>
      by_cases hfirst : dart.val < head.dartCount + block.dartCount
      · let inside : Fin block.dartCount :=
          ⟨dart.val - head.dartCount, by omega⟩
        refine ⟨0, inside, ?_⟩
        apply Fin.ext
        change head.dartCount + (dart.val - head.dartCount) = dart.val
        omega
      · let middle := head.disjointSum block
        let dart' : Fin (disjointSumList middle rest).dartCount :=
          ⟨dart.val, by
            change dart.val <
              (disjointSumList head (block :: rest)).dartCount
            exact dart.isLt⟩
        have hmiddle : middle.dartCount ≤ dart'.val := by
          change head.dartCount + block.dartCount ≤ dart.val
          omega
        obtain ⟨index, inside, heq⟩ := ih middle dart' hmiddle
        refine ⟨index.succ, inside, ?_⟩
        apply Fin.ext
        calc
          (disjointSumListBlockDart head (block :: rest)
              index.succ inside).val =
              (disjointSumListBlockDart middle rest index inside).val :=
            congrArg Fin.val
              (disjointSumListBlockDart_cons_succ
                head block rest index inside)
          _ = dart'.val := congrArg Fin.val heq
          _ = dart.val := rfl

/-- A connected graph of connected, nonempty numbered blocks becomes
one connected map after its prescribed vertex joins. The only dynamic
assumption is that each join uses distinct current vertex orbits;
face geometry is absent from this statement. -/
theorem disjointSumList_joinFold_connected_of_block_links
    (head : MapCode) (tail : List MapCode)
    (hhead : head.WellFormed)
    (hheadzero : head.dartCount = 0)
    (htail : ∀ code ∈ tail, code.WellFormed)
    (htailConnected : ∀ code ∈ tail, code.Connected)
    (htailPositive : ∀ index : Fin tail.length,
      0 < tail[index.val].dartCount)
    (sites : List
      (Fin (disjointSumList head tail).dartCount ×
        Fin (disjointSumList head tail).dartCount))
    (hseparate :
      FixedDartMap.DistinctVertexJoinSchedule
        (⟨disjointSumList head tail, rfl⟩ :
          FixedDartMap ((disjointSumList head tail).dartCount))
        (disjointSumList_wellFormed head tail hhead htail) sites)
    (link : Fin tail.length → Fin tail.length → Prop)
    (hlinks : ∀ first second, link first second →
      ∃ (left : Fin tail[first.val].dartCount)
        (right : Fin tail[second.val].dartCount)
        (site : Fin (disjointSumList head tail).dartCount ×
          Fin (disjointSumList head tail).dartCount),
        site ∈ sites ∧
          site.1 = disjointSumListBlockDart head tail first left ∧
          site.2 = disjointSumListBlockDart head tail second right)
    (hindexConnected : ∀ first second : Fin tail.length,
      Relation.EqvGen link first second) :
    (FixedDartMap.joinFold
      (⟨disjointSumList head tail, rfl⟩ :
        FixedDartMap ((disjointSumList head tail).dartCount))
      sites).val.Connected := by
  let code := disjointSumList head tail
  let hcode : code.WellFormed :=
    disjointSumList_wellFormed head tail hhead htail
  let initial : FixedDartMap code.dartCount := ⟨code, rfl⟩
  let final := initial.joinFold sites
  let hfinal : final.val.WellFormed :=
    initial.joinFold_wellFormed hcode sites
  let liftDart (dart : Fin code.dartCount) : Fin final.val.dartCount :=
    Fin.cast final.property.symm dart
  let representative (index : Fin tail.length) :
      Fin tail[index.val].dartCount := ⟨0, htailPositive index⟩
  have hblock (index : Fin tail.length)
      (first second : Fin tail[index.val].dartCount) :
      (final.val.componentPermutationSystem hfinal).Connected
        (liftDart (disjointSumListBlockDart head tail index first))
        (liftDart (disjointSumListBlockDart head tail index second)) := by
    have hlocal :
        (tail[index.val].componentPermutationSystem
          (htail tail[index.val] (List.getElem_mem ..))).Connected
            first second := by
      have h := htailConnected tail[index.val] (List.getElem_mem ..)
      exact (tail[index.val].mem_reachableFrom_iff_eqvGen
        (htail tail[index.val] (List.getElem_mem ..)) first second).1
          (h first second)
    have hforest := disjointSumList_connected_block head tail
      hhead htail index first second hlocal
    exact initial.joinFold_connected_of_connected hcode sites
      hseparate _ _ hforest
  have hlink (first second : Fin tail.length)
      (h : link first second) :
      (final.val.componentPermutationSystem hfinal).Connected
        (liftDart (disjointSumListBlockDart head tail first
          (representative first)))
        (liftDart (disjointSumListBlockDart head tail second
          (representative second))) := by
    obtain ⟨left, right, site, hsite, hleft, hright⟩ :=
      hlinks first second h
    have hjoined := initial.joinFold_connected_of_site hcode sites
      hseparate site hsite
    rw [hleft, hright] at hjoined
    exact Relation.EqvGen.trans _ _ _
      (hblock first (representative first) left)
      (Relation.EqvGen.trans _ _ _ hjoined
        (hblock second right (representative second)))
  have hpath (first second : Fin tail.length)
      (h : Relation.EqvGen link first second) :
      (final.val.componentPermutationSystem hfinal).Connected
        (liftDart (disjointSumListBlockDart head tail first
          (representative first)))
        (liftDart (disjointSumListBlockDart head tail second
          (representative second))) := by
    induction h with
    | rel first second h => exact hlink first second h
    | refl first => exact Relation.EqvGen.refl _
    | symm first second _ ih => exact ih.symm
    | trans first middle second _ _ ih₁ ih₂ =>
        exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  have hall (first second : Fin code.dartCount) :
      (final.val.componentPermutationSystem hfinal).Connected
        (liftDart first) (liftDart second) := by
    have hfirstBound : head.dartCount ≤ first.val := by omega
    have hsecondBound : head.dartCount ≤ second.val := by omega
    obtain ⟨firstIndex, firstLocal, hfirst⟩ :=
      disjointSumListBlockDart_exists head tail first hfirstBound
    obtain ⟨secondIndex, secondLocal, hsecond⟩ :=
      disjointSumListBlockDart_exists head tail second hsecondBound
    rw [← hfirst, ← hsecond]
    exact Relation.EqvGen.trans _ _ _
      (hblock firstIndex firstLocal (representative firstIndex))
      (Relation.EqvGen.trans _ _ _
        (hpath firstIndex secondIndex
          (hindexConnected firstIndex secondIndex))
        (hblock secondIndex (representative secondIndex)
          secondLocal))
  change ∀ first second, second ∈ final.val.reachableFrom first
  intro first second
  apply (final.val.mem_reachableFrom_iff_eqvGen hfinal first second).2
  let first' : Fin code.dartCount := Fin.cast final.property first
  let second' : Fin code.dartCount := Fin.cast final.property second
  have h := hall first' second'
  have h' : (final.val.componentPermutationSystem hfinal).Connected
      first second := by simpa [liftDart, first', second'] using h
  exact Permutation.eqvGen_map_of_rel id
    (fun source target hstep =>
      Relation.EqvGen.rel _ _
        ((final.val.componentPermutationSystem_step_iff
          hfinal source target).1 hstep)) h'

end Undec.Core.Holant.Problem.Potts
