module

public import Undec.Core.Holant.Problem.CountingOneInThreeCrossoverNumericScheduleProgram

/-!
# Uniform numeric support for a physical crossover schedule

Every join merely exchanges old rotation successors; the fixed cell
contributes successors below the old rotation length plus 72. Thus
malformed site indices cannot manufacture large table values. These
facts are used to derive an input-paid cap for the standard-TM2 fold.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts.CrossoverNumericScheduleBound

open Undec.Core.Holant
open Undec.Core.Holant.Problem.Potts
open Undec.Core.Holant.Source
open Undec.Core.Holant.Complexity.TM2ThreadedListFold
open CrossoverNumericScheduleProgram

local notation "N" => natBitEncoding
local notation "Row" => listBitEncoding N
local notation "Rows" => prodBitEncoding Row Row

def TableBound (tables : List ℕ × List ℕ) (limit : ℕ) : Prop :=
  tables.1.length ≤ limit ∧ tables.2.length ≤ limit ∧
    (∀ value ∈ tables.1, value ≤ limit) ∧
    (∀ value ∈ tables.2, value ≤ limit)

private theorem getD_le_of_bound
    (row : List ℕ) (limit index : ℕ)
    (hrow : ∀ value ∈ row, value ≤ limit) :
    row[index]?.getD 0 ≤ limit := by
  cases hget : row[index]? with
  | none => simp
  | some value =>
      have hmem : value ∈ row := List.mem_of_getElem? hget
      simpa [hget] using hrow value hmem

/-- Exchanging two numeric rotation successors preserves both row
lengths and every existing numeric upper bound, including out-of-range
corner indices. -/
theorem joinVertexNumericTables_bound
    (tables : List ℕ × List ℕ) (limit first second : ℕ)
    (hbound : TableBound tables limit) :
    TableBound (joinVertexNumericTables first second tables) limit := by
  rcases hbound with ⟨hrotationLength, hpairingLength,
    hrotation, hpairing⟩
  let firstSuccessor := tables.1[first]?.getD 0
  let secondSuccessor := tables.1[second]?.getD 0
  have hfirst : firstSuccessor ≤ limit :=
    getD_le_of_bound tables.1 limit first hrotation
  have hsecond : secondSuccessor ≤ limit :=
    getD_le_of_bound tables.1 limit second hrotation
  refine ⟨?_, hpairingLength, ?_, hpairing⟩
  · simp [joinVertexNumericTables]
    exact hrotationLength
  · intro value hvalue
    change value ∈
      (tables.1.set first secondSuccessor).set second
        firstSuccessor at hvalue
    rcases List.mem_or_eq_of_mem_set hvalue with hfirstSet | rfl
    · rcases List.mem_or_eq_of_mem_set hfirstSet with hold | rfl
      · exact hrotation value hold
      · exact hsecond
    · exact hfirst

/-- A transfer consists of two numeric joins and therefore has the
same support invariant. -/
theorem transferNumericTables_bound
    (tables : List ℕ × List ℕ) (limit predecessor selected target : ℕ)
    (hbound : TableBound tables limit) :
    TableBound
      (transferNumericTables predecessor selected target tables)
      limit :=
  joinVertexNumericTables_bound _ _ selected target
    (joinVertexNumericTables_bound _ _ predecessor selected hbound)

private theorem cell_bound :
    TableBound (rawPottsTables oneInThreeCrossoverIncidenceCode) 72 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change 72 ≤ 72
    omega
  · change 72 ≤ 72
    omega
  · intro value hvalue
    obtain ⟨dart, rfl⟩ := List.mem_ofFn.mp hvalue
    exact (oneInThreeCrossoverIncidenceCode.rotation dart).isLt.le
  · intro value hvalue
    obtain ⟨dart, rfl⟩ := List.mem_ofFn.mp hvalue
    exact (oneInThreeCrossoverIncidenceCode.pairing dart).isLt.le

private theorem disjointSumNumericTables_bound
    (left right : List ℕ × List ℕ)
    (limit increment : ℕ)
    (hleft : TableBound left limit)
    (hright : TableBound right increment) :
    TableBound (disjointSumNumericTables left right)
      (limit + increment) := by
  rcases hleft with ⟨hleftRotLength, hleftPairLength,
    hleftRot, hleftPair⟩
  rcases hright with ⟨hrightRotLength, hrightPairLength,
    hrightRot, hrightPair⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [disjointSumNumericTables, List.length_append,
      List.length_map]
    omega
  · simp only [disjointSumNumericTables, List.length_append,
      List.length_map]
    omega
  · intro value hvalue
    simp only [disjointSumNumericTables,
      List.mem_append, List.mem_map] at hvalue
    rcases hvalue with hold | ⟨fresh, hfresh, rfl⟩
    · exact (hleftRot value hold).trans (Nat.le_add_right ..)
    · have h := hrightRot fresh hfresh
      omega
  · intro value hvalue
    simp only [disjointSumNumericTables,
      List.mem_append, List.mem_map] at hvalue
    rcases hvalue with hold | ⟨fresh, hfresh, rfl⟩
    · exact (hleftPair value hold).trans (Nat.le_add_right ..)
    · have h := hrightPair fresh hfresh
      omega

/-- A complete numeric splice adds exactly 72 table entries and
raises a common numeric support bound by at most 72, regardless of
malformed supplied site indices. -/
theorem crossoverSpliceNumericTablesAtInputX_bound
    (tables : List ℕ × List ℕ) (limit : ℕ)
    (corner x y predecessorX predecessorY : ℕ)
    (hbound : TableBound tables limit) :
    TableBound
      (crossoverSpliceNumericTablesAtInputX corner
        x y predecessorX predecessorY tables)
      (limit + 72) := by
  unfold crossoverSpliceNumericTablesAtInputX
  dsimp only
  have hsum : TableBound
      (disjointSumNumericTables tables
        (rawPottsTables oneInThreeCrossoverIncidenceCode))
      (limit + 72) :=
    disjointSumNumericTables_bound tables _ limit 72
      hbound cell_bound
  exact transferNumericTables_bound _ _ predecessorY y _
    (transferNumericTables_bound _ _ predecessorX x _
      (joinVertexNumericTables_bound _ _ y _
        (joinVertexNumericTables_bound _ _ x _ hsum)))

/-- The complete literal schedule, on every supplied corner and site
word, retains the support bound with exactly 72 of headroom per
consumed entry. -/
theorem stateAfter_bound
    (initial : List ℕ × List ℕ)
    (entries : List (ℕ × ((ℕ × ℕ) × (ℕ × ℕ))))
    (limit : ℕ) (hinitial : TableBound initial limit) :
    TableBound (stateAfter step.run initial entries)
      (limit + 72 * entries.length) := by
  induction entries generalizing initial limit with
  | nil =>
      simpa [stateAfter] using hinitial
  | cons entry remaining ih =>
      rcases entry with ⟨corner, ⟨x, y⟩, ⟨px, py⟩⟩
      have hstep : TableBound
          (step.run (initial, (corner, ((x, y), (px, py)))))
          (limit + 72) := by
        rw [step_run]
        exact crossoverSpliceNumericTablesAtInputX_bound
          initial limit corner x y px py hinitial
      have hrest := ih
        (step.run (initial, (corner, ((x, y), (px, py)))))
        (limit + 72) hstep
      simpa [stateAfter, Nat.mul_succ, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm] using hrest

/-- The complete binary framing of two bounded rows is quadratic in
the common numeric bound. -/
theorem TableBound.size_le
    (tables : List ℕ × List ℕ) (limit : ℕ)
    (hbound : TableBound tables limit) :
    (Rows).size tables ≤ 8 * (limit + 1) ^ 2 := by
  rcases hbound with ⟨hrotLen, hpairLen, hrot, hpair⟩
  have hbits (value : ℕ) (hvalue : value ≤ limit) :
      (N).size value ≤ limit := by
    rw [natBitEncoding_size_eq_natSize]
    exact (Nat.size_le_size hvalue).trans
      (Nat.size_le.mpr Nat.lt_two_pow_self)
  have hrotSize := listBitEncoding_size_le N tables.1 limit
    (fun value hmem => hbits value (hrot value hmem))
  have hpairSize := listBitEncoding_size_le N tables.2 limit
    (fun value hmem => hbits value (hpair value hmem))
  simp only [prodBitEncoding_size]
  nlinarith

/-- The cap derived from the initial numeric bound and the number of
physically framed schedule entries covers every ordinary prefix. -/
theorem prefix_size_le_sourceCap
    (initial : List ℕ × List ℕ)
    (entries : List (ℕ × ((ℕ × ℕ) × (ℕ × ℕ))))
    (initialLimit : ℕ)
    (hinitial : TableBound initial initialLimit) :
    ∀ consumed remaining,
      entries = consumed ++ remaining →
      (Rows).size (stateAfter step.run initial consumed) ≤
        8 * (initialLimit + 72 * entries.length + 1) ^ 2 := by
  intro consumed remaining hsplit
  have hbound := stateAfter_bound initial consumed
    initialLimit hinitial
  have hsize := hbound.size_le
  have hlength : consumed.length ≤ entries.length := by
    rw [hsplit]
    simp
  have hbase : initialLimit + 72 * consumed.length + 1 ≤
      initialLimit + 72 * entries.length + 1 := by
    omega
  exact hsize.trans (by gcongr)

/-- A raw finite combinatorial map supplies its own common numeric
bound: every successor is a dart of its table. -/
theorem rawPottsTables_bound (code : MapCode) :
    TableBound (rawPottsTables code) code.dartCount := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [rawPottsTables]
  · simp [rawPottsTables]
  · intro value hvalue
    obtain ⟨dart, rfl⟩ := List.mem_ofFn.mp hvalue
    exact (code.rotation dart).isLt.le
  · intro value hvalue
    obtain ⟨dart, rfl⟩ := List.mem_ofFn.mp hvalue
    exact (code.pairing dart).isLt.le

/-- For a genuine initial map, its framed dart count and the framed
schedule length determine the cap; no numeric value certificate is
needed. -/
theorem raw_prefix_size_le_sourceCap
    (code : MapCode)
    (entries : List (ℕ × ((ℕ × ℕ) × (ℕ × ℕ)))) :
    ∀ consumed remaining,
      entries = consumed ++ remaining →
      (Rows).size
        (stateAfter step.run (rawPottsTables code) consumed) ≤
      8 * (code.dartCount + 72 * entries.length + 1) ^ 2 :=
  prefix_size_le_sourceCap (rawPottsTables code)
    entries code.dartCount (rawPottsTables_bound code)

end Undec.Core.Holant.Problem.Potts.CrossoverNumericScheduleBound
