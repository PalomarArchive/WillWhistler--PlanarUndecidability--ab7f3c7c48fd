module

public import Undec.Core.Holant.Diagram.RawGlueFoldMachineStep
public import Undec.Core.Holant.Diagram.RawGlueFoldSize

/-!
# Invariants for every physical prefix of interface gluing

The generic threaded-list TM2 requires a size bound after every input-list
prefix.  This module establishes the structural facts behind that bound for
the certified conditional pair-glue step, independently of whether the
boundary-table entry is meaningful.  The numeric polynomial estimate and
the final host composition are kept separate.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.RawShapeCode

/-- All representation facts preserved by any sequence of pair glues,
with `steps` counting physical driver entries consumed so far. -/
structure GlueFoldTableInvariant
    (initial current : RawShapeCode)
    (steps : ℕ) : Prop where
  flagCountLe : current.flagCount ≤ initial.flagCount
  vertexCountEq : current.vertexCount = initial.vertexCount
  boundaryCountLe : current.boundaryCount ≤ initial.boundaryCount
  circlesLe : current.circles ≤ initial.circles + steps
  itemCountLe : current.itemCount ≤ initial.itemCount
  rowsEq : current.serialise.length = initial.serialise.length
  payload :
    TablePayloadBitSizeBound current (bitEncoding.size initial)

/-- The initial record satisfies all prefix invariants. -/
theorem GlueFoldTableInvariant.refl
    (code : RawShapeCode) :
    GlueFoldTableInvariant code code 0 := by
  exact
    { flagCountLe := le_refl _
      vertexCountEq := rfl
      boundaryCountLe := le_refl _
      circlesLe := by omega
      itemCountLe := le_refl _
      rowsEq := rfl
      payload := tablePayloadBitSizeBound code }

/-- One arbitrary raw pair glue advances all prefix invariants. -/
theorem GlueFoldTableInvariant.gluePair
    {initial current : RawShapeCode}
    {steps : ℕ}
    (h : GlueFoldTableInvariant initial current steps)
    (firstBoundary secondBoundary : ℕ) :
    GlueFoldTableInvariant initial
      (current.gluePair firstBoundary secondBoundary)
      (steps + 1) := by
  exact
    { flagCountLe := by
        rw [RawShapeCode.gluePair_flagCount]
        exact (Nat.sub_le _ _).trans h.flagCountLe
      vertexCountEq := by
        rw [RawShapeCode.gluePair_vertexCount]
        exact h.vertexCountEq
      boundaryCountLe := by
        rw [RawShapeCode.gluePair_boundaryCount]
        exact (Nat.sub_le _ _).trans h.boundaryCountLe
      circlesLe := by
        have hstep := gluePair_circles_le
          current firstBoundary secondBoundary
        have hprev := h.circlesLe
        omega
      itemCountLe :=
        (gluePair_itemCount_le current
          firstBoundary secondBoundary).trans
          h.itemCountLe
      rowsEq := by
        rw [gluePair_serialise_length]
        exact h.rowsEq
      payload := h.payload.gluePair
        firstBoundary secondBoundary }

/-- Bounds for the complete threaded state after a physical prefix. -/
structure GlueFoldIntermediateInvariant
    (initial : RawShapeCode)
    (outer arity steps : ℕ)
    (state : GlueFoldMachineState) : Prop where
  outerEq : state.1.1 = outer
  remainingLe : state.1.2 ≤ arity
  tables : GlueFoldTableInvariant initial state.2 steps

/-- One conditional fold step preserves all state and table invariants.
The driver entry is deliberately opaque. -/
theorem GlueFoldIntermediateInvariant.step
    {initial : RawShapeCode}
    {outer arity steps : ℕ}
    {state : GlueFoldMachineState}
    (h : GlueFoldIntermediateInvariant
      initial outer arity steps state)
    (entry : ℕ) :
    GlueFoldIntermediateInvariant
      initial outer arity (steps + 1)
      (glueFoldMachineStep (state, entry)) := by
  rcases state with ⟨⟨currentOuter, remaining⟩, current⟩
  have hOuter : currentOuter = outer := h.outerEq
  have hRemaining : remaining ≤ arity := h.remainingLe
  have hTables :
      GlueFoldTableInvariant initial current steps :=
    h.tables
  by_cases hzero : remaining = 0
  · have hnext : GlueFoldIntermediateInvariant
          initial outer arity (steps + 1)
          ((currentOuter, remaining), current) :=
        { outerEq := hOuter
          remainingLe := hRemaining
          tables :=
            { flagCountLe := hTables.flagCountLe
              vertexCountEq := hTables.vertexCountEq
              boundaryCountLe := hTables.boundaryCountLe
              circlesLe := by
                change current.circles ≤
                  initial.circles + (steps + 1)
                exact hTables.circlesLe.trans (by omega)
              itemCountLe := hTables.itemCountLe
              rowsEq := hTables.rowsEq
              payload := hTables.payload } }
    simpa [glueFoldMachineStep, hzero] using hnext
  · have hnext : GlueFoldIntermediateInvariant
        initial outer arity (steps + 1)
        ((currentOuter, remaining - 1),
          current.gluePair
            (currentOuter + (remaining - 1))
            (currentOuter + remaining +
              (remaining - 1))) :=
      { outerEq := hOuter
        remainingLe := by
          exact (Nat.sub_le _ _).trans hRemaining
        tables :=
          hTables.gluePair
            (currentOuter + (remaining - 1))
            (currentOuter + remaining +
              (remaining - 1)) }
    simpa [glueFoldMachineStep, hzero] using hnext

/-- Every prefix of an arbitrary framed driver has a structurally bounded
intermediate state, including prefixes longer than the requested arity. -/
theorem glueFoldMachineStep_prefixInvariant
    (code : RawShapeCode)
    (outer arity : ℕ)
    (consumed : List ℕ) :
    GlueFoldIntermediateInvariant
      code outer arity consumed.length
      (Undec.Core.Holant.Complexity.TM2ThreadedListFold.stateAfter
        glueFoldMachineStep
        ((outer, arity), code) consumed) := by
  induction consumed using List.reverseRecOn with
  | nil =>
      exact
        { outerEq := rfl
          remainingLe := le_refl _
          tables := GlueFoldTableInvariant.refl code }
  | append_singleton consumedPrefix entry ih =>
      simpa only [List.length_append, List.length_singleton,
        Nat.add_zero,
        Undec.Core.Holant.Complexity.TM2ThreadedListFold.stateAfter_append_singleton]
        using ih.step entry

/-- Every scalar and table entry of an intermediate raw record has binary
length bounded by the original record length and the number of consumed
physical driver entries. -/
theorem GlueFoldTableInvariant.entryBitSize_le
    {initial current : RawShapeCode}
    {steps : ℕ}
    (h : GlueFoldTableInvariant initial current steps)
    {row : List ℕ}
    (hrow : row ∈ current.serialise)
    {entry : ℕ}
    (hentry : entry ∈ row) :
    natBitEncoding.size entry ≤
      bitEncoding.size initial +
        natBitEncoding.size steps + 1 := by
  let size := bitEncoding.size initial
  have hpayload := h.payload
  simp only [serialise, List.mem_append,
    List.mem_cons, List.not_mem_nil,
    or_false] at hrow
  rcases hrow with hfixed | hport
  · rcases hfixed with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [List.mem_singleton] at hentry
      subst entry
      exact
        (natBitEncoding_size_mono h.flagCountLe).trans
          ((flagCount_bitSize_le initial).trans
            (by omega))
    · simp only [List.mem_singleton] at hentry
      subst entry
      rw [h.vertexCountEq]
      exact
        (vertexCount_bitSize_le initial).trans
          (by omega)
    · simp only [List.mem_singleton] at hentry
      subst entry
      exact
        (natBitEncoding_size_mono h.boundaryCountLe).trans
          ((boundaryCount_bitSize_le initial).trans
            (by omega))
    · simp only [List.mem_singleton] at hentry
      subst entry
      exact
        (natBitEncoding_size_mono h.circlesLe).trans
          ((natBitEncoding_size_add_le
            initial.circles steps).trans
              (by
                have hcircles := circles_bitSize_le initial
                omega))
    · exact (hpayload.attach hentry).trans (by omega)
    · exact (hpayload.pairing hentry).trans (by omega)
    · exact (hpayload.arity hentry).trans (by omega)
    · exact (hpayload.boundaryFlag hentry).trans (by omega)
  · exact (hpayload.portFlag hport hentry).trans
      (by omega)

/-- Cubic-style aggregate bit bound for each intermediate diagram, before
the simple size accounting for the two retained counters is applied. -/
theorem GlueFoldTableInvariant.bitSize_le
    {initial current : RawShapeCode}
    {steps : ℕ}
    (h : GlueFoldTableInvariant initial current steps) :
    let size := bitEncoding.size initial
    let stepsSize := natBitEncoding.size steps
    bitEncoding.size current ≤
      2 * (size *
          (2 * (size * (size + stepsSize + 2) + 1) + 1) + 1) := by
  dsimp only
  have hentry :=
    bitEncoding_size_le_of_entryBound current
      (bitEncoding.size initial +
        natBitEncoding.size steps + 1)
      (fun row hrow entry hmem =>
        h.entryBitSize_le hrow hmem)
  have hrows :
      current.serialise.length ≤
        bitEncoding.size initial := by
    rw [h.rowsEq]
    exact serialise_length_le_bitSize initial
  have hitems :
      current.itemCount ≤
        bitEncoding.size initial :=
    h.itemCountLe.trans (itemCount_le_bitSize initial)
  calc
    bitEncoding.size current ≤
        2 * (current.serialise.length *
            (2 * (current.itemCount *
                (bitEncoding.size initial +
                  natBitEncoding.size steps + 2) +
                1) + 1) + 1) := by
      simpa [Nat.add_assoc] using hentry
    _ ≤
        2 * (bitEncoding.size initial *
            (2 * (bitEncoding.size initial *
                (bitEncoding.size initial +
                  natBitEncoding.size steps + 2) +
                1) + 1) + 1) := by
      gcongr

end Undec.Core.Holant.Diagram.RawShapeCode
