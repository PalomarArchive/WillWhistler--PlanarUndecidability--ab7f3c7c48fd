module

public import Undec.Core.Holant.Problem.PlanarPottsDisjointSumList
public import Undec.Core.Holant.Problem.PlanarPottsDisjointSumTablesProgram
public import Undec.Core.Holant.Problem.PlanarPottsMixedPortJoinTraceSize
public import Undec.Core.Holant.Complexity.Structured.PhysicalMonomialBudget
public import Mathlib.Tactic

/-!
# Physical size bound for accumulating disjoint map components

The first map's raw rows and a framed list of later maps pay for every
intermediate disjoint sum. A source-computed quadratic cap is enough
for the standard-TM2 list fold.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts

open Undec.Core.Holant.Source
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Complexity.TM2ThreadedListFold

local notation "N" => natBitEncoding
local notation "NL" => listBitEncoding N
local notation "Rows" => prodBitEncoding NL NL
local notation "Source" => prodBitEncoding Rows (listBitEncoding Rows)

private theorem rawPottsTables_dartCount_le_size
    (code : MapCode) :
    code.dartCount ≤ (Rows).size (rawPottsTables code) := by
  have hlen := length_le_listBitEncodingSize N
    (rawPottsTables code).1
  have hcount : (rawPottsTables code).1.length =
      code.dartCount := by simp [rawPottsTables]
  rw [hcount] at hlen
  change code.dartCount ≤ (NL).size (rawPottsTables code).1 at hlen
  simp only [prodBitEncoding_size]
  omega

private theorem sum_dartCount_le_framedListSize
    (tail : List MapCode) :
    (tail.map MapCode.dartCount).sum ≤
      (listBitEncoding Rows).size
        (tail.map rawPottsTables) := by
  induction tail with
  | nil => simp [listBitEncoding_size, listEncodingTokenCount]
  | cons code rest ih =>
      have hsingle := rawPottsTables_dartCount_le_size code
      simp only [List.map_cons, List.sum_cons,
        listBitEncoding_size, listEncodingTokenCount] at ⊢
      have hrest :
          (rest.map MapCode.dartCount).sum ≤
            2 * listEncodingTokenCount Rows
              (rest.map rawPottsTables) := by
        simpa only [listBitEncoding_size] using ih
      omega

private theorem sum_dartCount_take_le
    (tail : List MapCode) (count : ℕ) :
    ((tail.take count).map MapCode.dartCount).sum ≤
      (tail.map MapCode.dartCount).sum := by
  have hsplit := List.take_append_drop count tail
  have hmaps : tail.map MapCode.dartCount =
      (tail.take count).map MapCode.dartCount ++
        (tail.drop count).map MapCode.dartCount := by
    rw [← List.map_append, hsplit]
  rw [hmaps, List.sum_append]
  omega

theorem disjointSumList_prefixDartCount_le_sourceSize
    (head : MapCode) (tail : List MapCode) (count : ℕ) :
    (disjointSumList head (tail.take count)).dartCount ≤
      (Source).size (rawPottsTables head,
        tail.map rawPottsTables) := by
  have hhead := rawPottsTables_dartCount_le_size head
  have htail := sum_dartCount_le_framedListSize tail
  have htake := sum_dartCount_take_le tail count
  rw [disjointSumList_dartCount]
  have hsource : (Source).size (rawPottsTables head,
        tail.map rawPottsTables) =
      2 * (Rows).size (rawPottsTables head) + 1 +
        (listBitEncoding Rows).size (tail.map rawPottsTables) := by
    simp only [prodBitEncoding_size]
  rw [hsource]
  omega

theorem disjointSumList_consumedPrefix
    (head : MapCode) (tail : List MapCode)
    (consumed remaining : List (List ℕ × List ℕ))
    (hsplit : tail.map rawPottsTables = consumed ++ remaining) :
    stateAfter disjointSumTablesProgram.run
      (rawPottsTables head) consumed =
      rawPottsTables (disjointSumList head
        (tail.take consumed.length)) := by
  have hcount : consumed.length ≤ tail.length := by
    have hlen := congrArg List.length hsplit
    simp at hlen
    omega
  have htake : consumed =
      (tail.map rawPottsTables).take consumed.length := by
    rw [hsplit]
    simp
  have hconsumed : consumed =
      (tail.take consumed.length).map rawPottsTables := by
    simpa only [List.map_take] using htake
  conv_lhs => rw [hconsumed]
  change ((tail.take consumed.length).map rawPottsTables).foldl
      (fun rows next => disjointSumTablesProgram.run (rows, next))
      (rawPottsTables head) = _
  simp only [disjointSumTablesProgram_run]
  exact disjointSumList_numericTables head (tail.take consumed.length)

/-- Every actual prefix table fits a quadratic cap computed from the
complete framed input packet, even for a long component list. -/
theorem disjointSumList_prefixSize_le_source
    (head : MapCode) (tail : List MapCode)
    (consumed remaining : List (List ℕ × List ℕ))
    (hsplit : tail.map rawPottsTables = consumed ++ remaining) :
    (Rows).size (stateAfter disjointSumTablesProgram.run
      (rawPottsTables head) consumed) ≤
      100 * ((Source).size (rawPottsTables head,
        tail.map rawPottsTables) + 1) ^ 2 := by
  let s := (Source).size (rawPottsTables head,
    tail.map rawPottsTables)
  have hn := disjointSumList_prefixDartCount_le_sourceSize
    head tail consumed.length
  have hsize := rawPottsTables_fixed_framedSize_le
    (disjointSumList head (tail.take consumed.length))
  rw [disjointSumList_consumedPrefix
    head tail consumed remaining hsplit]
  have hmul :
      (disjointSumList head (tail.take consumed.length)).dartCount *
          ((disjointSumList head (tail.take consumed.length)).dartCount + 1) ≤
        s * (s + 1) := Nat.mul_le_mul hn (by omega)
  nlinarith

end Undec.Core.Holant.Problem.Potts
