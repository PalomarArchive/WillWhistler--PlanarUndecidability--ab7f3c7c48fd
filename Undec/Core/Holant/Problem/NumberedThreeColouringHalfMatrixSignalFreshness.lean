module

public import Undec.Core.Holant.Problem.NumberedThreeColouringHalfMatrixGlueSchedule
public import Mathlib.Tactic

/-!
# Each grid cell side supports at most one signal join

South joins use the south side of their source and north side of their
target; east joins use the east and west sides. The four groups of
used `(cell, side)` labels are disjoint, and every group has no
duplicates. This is the abstract freshness resource needed when
transporting literal Hunt port targets through the physical join fold.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.NumberedThreeColouringHalfMatrixSignalFreshness

open NumberedThreeColouringHalfMatrixSchedule
open NumberedThreeColouringHalfMatrixGlueSchedule

def southCells (n : ℕ) : List (ℕ × ℕ) :=
  (halfMatrixCells n).filter fun cell => cell.1 + 1 < n

def eastCells (n : ℕ) : List (ℕ × ℕ) :=
  (halfMatrixCells n).filter fun cell => cell.2 + 1 < cell.1

def southSourcePorts (n : ℕ) : List ((ℕ × ℕ) × Fin 4) :=
  (southCells n).map fun cell => (cell, 3)

def southTargetPorts (n : ℕ) : List ((ℕ × ℕ) × Fin 4) :=
  (southCells n).map fun cell => (south cell, 1)

def eastSourcePorts (n : ℕ) : List ((ℕ × ℕ) × Fin 4) :=
  (eastCells n).map fun cell => (cell, 2)

def eastTargetPorts (n : ℕ) : List ((ℕ × ℕ) × Fin 4) :=
  (eastCells n).map fun cell => (east cell, 0)

/-- Grouping by side makes endpoint freshness visible. Each of these
four lists contains the same endpoints as its join request family. -/
def allSignalPorts (n : ℕ) : List ((ℕ × ℕ) × Fin 4) :=
  ((southSourcePorts n ++ southTargetPorts n) ++ eastSourcePorts n) ++
    eastTargetPorts n

private theorem southCells_nodup (n : ℕ) :
    (southCells n).Nodup :=
  (halfMatrixCells_nodup n).filter _

private theorem eastCells_nodup (n : ℕ) :
    (eastCells n).Nodup :=
  (halfMatrixCells_nodup n).filter _

private theorem south_injective : Function.Injective south := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  simp only [south, Prod.mk.injEq] at h
  exact Prod.ext (by omega) h.2

private theorem east_injective : Function.Injective east := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  simp only [east, Prod.mk.injEq] at h
  exact Prod.ext h.1 (by omega)

private theorem sideMap_injective
    {α β : Type*} (f : α → β) (hf : Function.Injective f)
    (side : Fin 4) :
    Function.Injective (fun cell : α => (f cell, side)) := by
  intro first second heq
  exact hf (congrArg Prod.fst heq)

private theorem sideMap_disjoint
    {α β : Type*} (first second : List α)
    (f g : α → β) (firstSide secondSide : Fin 4)
    (hside : firstSide ≠ secondSide) :
    List.Disjoint
      (first.map fun cell => (f cell, firstSide))
      (second.map fun cell => (g cell, secondSide)) := by
  intro point hfirst hsecond
  obtain ⟨cell, _, rfl⟩ := List.mem_map.mp hfirst
  obtain ⟨other, _, heq⟩ := List.mem_map.mp hsecond
  exact hside (congrArg Prod.snd heq.symm)

theorem southSourcePorts_nodup (n : ℕ) :
    (southSourcePorts n).Nodup := by
  unfold southSourcePorts
  exact (southCells_nodup n).map
    (sideMap_injective id (fun _ _ h => h) 3)

theorem southTargetPorts_nodup (n : ℕ) :
    (southTargetPorts n).Nodup := by
  unfold southTargetPorts
  exact (southCells_nodup n).map
    (sideMap_injective south south_injective 1)

theorem eastSourcePorts_nodup (n : ℕ) :
    (eastSourcePorts n).Nodup := by
  unfold eastSourcePorts
  exact (eastCells_nodup n).map
    (sideMap_injective id (fun _ _ h => h) 2)

theorem eastTargetPorts_nodup (n : ℕ) :
    (eastTargetPorts n).Nodup := by
  unfold eastTargetPorts
  exact (eastCells_nodup n).map
    (sideMap_injective east east_injective 0)

theorem allSignalPorts_nodup (n : ℕ) :
    (allSignalPorts n).Nodup := by
  let sS := southSourcePorts n
  let sT := southTargetPorts n
  let eS := eastSourcePorts n
  let eT := eastTargetPorts n
  have hS : List.Disjoint sS sT := by
    exact sideMap_disjoint (southCells n) (southCells n)
      id south 3 1 (by decide)
  have hSE : List.Disjoint (sS ++ sT) eS := by
    intro point hleft hright
    rcases List.mem_append.mp hleft with h | h
    · exact (sideMap_disjoint (southCells n) (eastCells n)
        id id 3 2 (by decide)) h hright
    · exact (sideMap_disjoint (southCells n) (eastCells n)
        south id 1 2 (by decide)) h hright
  have hSET : List.Disjoint ((sS ++ sT) ++ eS) eT := by
    intro point hleft hright
    rcases List.mem_append.mp hleft with h | h
    · rcases List.mem_append.mp h with hs | ht
      · exact (sideMap_disjoint (southCells n) (eastCells n)
          id east 3 0 (by decide)) hs hright
      · exact (sideMap_disjoint (southCells n) (eastCells n)
          south east 1 0 (by decide)) ht hright
    · exact (sideMap_disjoint (eastCells n) (eastCells n)
        id east 2 0 (by decide)) h hright
  change (((sS ++ sT) ++ eS) ++ eT).Nodup
  exact ((southSourcePorts_nodup n).append
    (southTargetPorts_nodup n) hS).append
      (eastSourcePorts_nodup n) hSE |>.append
        (eastTargetPorts_nodup n) hSET

/-- Both endpoints of every south request occur in the fresh-port
inventory, with source side S and target side N. -/
theorem southJoin_endpoints_mem (n : ℕ)
    (first second : ℕ × ℕ)
    (hjoin : (first, second) ∈ southJoins n) :
    (first, (3 : Fin 4)) ∈ allSignalPorts n ∧
      (second, (1 : Fin 4)) ∈ allSignalPorts n := by
  obtain ⟨cell, hcell, hpair⟩ := List.mem_map.mp hjoin
  change cell ∈ southCells n at hcell
  have hfirst : first = cell := congrArg Prod.fst hpair.symm
  have hsecond : second = south cell := congrArg Prod.snd hpair.symm
  subst first
  subst second
  constructor
  · apply List.mem_append.mpr
    left
    apply List.mem_append.mpr
    left
    apply List.mem_append.mpr
    left
    exact List.mem_map.mpr ⟨cell, hcell, rfl⟩
  · apply List.mem_append.mpr
    left
    apply List.mem_append.mpr
    left
    apply List.mem_append.mpr
    right
    exact List.mem_map.mpr ⟨cell, hcell, rfl⟩

/-- Both endpoints of every east request occur in the fresh-port
inventory, with source side E and target side W. -/
theorem eastJoin_endpoints_mem (n : ℕ)
    (first second : ℕ × ℕ)
    (hjoin : (first, second) ∈ eastJoins n) :
    (first, (2 : Fin 4)) ∈ allSignalPorts n ∧
      (second, (0 : Fin 4)) ∈ allSignalPorts n := by
  obtain ⟨cell, hcell, hpair⟩ := List.mem_map.mp hjoin
  change cell ∈ eastCells n at hcell
  have hfirst : first = cell := congrArg Prod.fst hpair.symm
  have hsecond : second = east cell := congrArg Prod.snd hpair.symm
  subst first
  subst second
  constructor
  · apply List.mem_append.mpr
    left
    apply List.mem_append.mpr
    right
    exact List.mem_map.mpr ⟨cell, hcell, rfl⟩
  · apply List.mem_append.mpr
    right
    exact List.mem_map.mpr ⟨cell, hcell, rfl⟩

def diagonalCells (n : ℕ) : List (ℕ × ℕ) :=
  (halfMatrixCells n).filter fun cell =>
    decide (cell.2 + 1 = cell.1 ∧ cell.1 + 1 < n)

/-- The north port of the cell immediately below the diagonal. -/
def diagonalNorthPorts (n : ℕ) : List ((ℕ × ℕ) × Fin 4) :=
  (diagonalCells n).map fun cell => ((cell.1 + 1, cell.1), 1)

/-- The east port of the cell immediately above that bend. -/
def diagonalEastPorts (n : ℕ) : List ((ℕ × ℕ) × Fin 4) :=
  (diagonalCells n).map fun cell => (cell, 2)

def allSignalAndTurnPorts (n : ℕ) : List ((ℕ × ℕ) × Fin 4) :=
  (allSignalPorts n ++ diagonalNorthPorts n) ++
    diagonalEastPorts n

private theorem diagonalCells_nodup (n : ℕ) :
    (diagonalCells n).Nodup :=
  (halfMatrixCells_nodup n).filter _

theorem diagonalNorthPorts_nodup (n : ℕ) :
    (diagonalNorthPorts n).Nodup := by
  unfold diagonalNorthPorts
  -- The diagonal predicate fixes each omitted column from its row.
  apply (diagonalCells_nodup n).map_on
  intro first hfirst second hsecond heq
  have hfirstDiag : first.2 + 1 = first.1 := by
    exact (of_decide_eq_true (List.mem_filter.mp hfirst).2).1
  have hsecondDiag : second.2 + 1 = second.1 := by
    exact (of_decide_eq_true (List.mem_filter.mp hsecond).2).1
  have hrow := congrArg (fun p : ((ℕ × ℕ) × Fin 4) => p.1.2) heq
  change first.1 = second.1 at hrow
  apply Prod.ext
  · exact hrow
  · omega

theorem diagonalEastPorts_nodup (n : ℕ) :
    (diagonalEastPorts n).Nodup := by
  unfold diagonalEastPorts
  exact (diagonalCells_nodup n).map
    (sideMap_injective id (fun _ _ h => h) 2)

private theorem southTarget_diagonalNorth_disjoint (n : ℕ) :
    List.Disjoint (southTargetPorts n) (diagonalNorthPorts n) := by
  intro point hs ht
  obtain ⟨source, hsource, hsourceEq⟩ := List.mem_map.mp hs
  obtain ⟨turn, hturn, hturnEq⟩ := List.mem_map.mp ht
  have hsourceCell : source.2 < source.1 :=
    (halfMatrixCells_mem_iff n source.1 source.2).mp
      (List.mem_filter.mp hsource).1 |>.1
  have hturnDiag : turn.2 + 1 = turn.1 :=
    (of_decide_eq_true (List.mem_filter.mp hturn).2).1
  have hpair := hsourceEq.trans hturnEq.symm
  have hrow := congrArg (fun p : ((ℕ × ℕ) × Fin 4) => p.1.1) hpair
  have hcol := congrArg (fun p : ((ℕ × ℕ) × Fin 4) => p.1.2) hpair
  change source.1 + 1 = turn.1 + 1 at hrow
  change source.2 = turn.1 at hcol
  omega

private theorem eastSource_diagonalEast_disjoint (n : ℕ) :
    List.Disjoint (eastSourcePorts n) (diagonalEastPorts n) := by
  intro point hs ht
  obtain ⟨source, hsource, hsourceEq⟩ := List.mem_map.mp hs
  obtain ⟨turn, hturn, hturnEq⟩ := List.mem_map.mp ht
  have hsourceBelow : source.2 + 1 < source.1 :=
    of_decide_eq_true (List.mem_filter.mp hsource).2
  have hturnDiag : turn.2 + 1 = turn.1 :=
    (of_decide_eq_true (List.mem_filter.mp hturn).2).1
  have hpair := hsourceEq.trans hturnEq.symm
  have hcoords := congrArg (fun p : ((ℕ × ℕ) × Fin 4) => p.1) hpair
  change source = turn at hcoords
  have hfirst := congrArg Prod.fst hcoords
  have hsecond := congrArg Prod.snd hcoords
  omega

/-- Diagonal turns consume exactly the north/east ports that remain
unused by the south/east signal packet. No physical cell side is
scheduled twice, including all three join phases. -/
theorem allSignalAndTurnPorts_nodup (n : ℕ) :
    (allSignalAndTurnPorts n).Nodup := by
  have hSNorth : List.Disjoint (allSignalPorts n)
      (diagonalNorthPorts n) := by
    intro point hs ht
    rcases List.mem_append.mp hs with hleft | heastTarget
    · rcases List.mem_append.mp hleft with hleft | heastSource
      · rcases List.mem_append.mp hleft with hsouthSource | hsouthTarget
        · exact (sideMap_disjoint (southCells n) (diagonalCells n)
            id (fun c => (c.1 + 1, c.1)) 3 1 (by decide))
            hsouthSource ht
        · exact southTarget_diagonalNorth_disjoint n hsouthTarget ht
      · exact (sideMap_disjoint (eastCells n) (diagonalCells n)
          id (fun c => (c.1 + 1, c.1)) 2 1 (by decide))
          heastSource ht
    · exact (sideMap_disjoint (eastCells n) (diagonalCells n)
        east (fun c => (c.1 + 1, c.1)) 0 1 (by decide))
        heastTarget ht
  have hSEast : List.Disjoint (allSignalPorts n ++
      diagonalNorthPorts n) (diagonalEastPorts n) := by
    intro point hs ht
    rcases List.mem_append.mp hs with hsignal | hnorth
    · rcases List.mem_append.mp hsignal with hleft | heastTarget
      · rcases List.mem_append.mp hleft with hleft | heastSource
        · rcases List.mem_append.mp hleft with hsouthSource | hsouthTarget
          · exact (sideMap_disjoint (southCells n) (diagonalCells n)
              id id 3 2 (by decide)) hsouthSource ht
          · exact (sideMap_disjoint (southCells n) (diagonalCells n)
              south id 1 2 (by decide)) hsouthTarget ht
        · exact eastSource_diagonalEast_disjoint n heastSource ht
      · exact (sideMap_disjoint (eastCells n) (diagonalCells n)
          east id 0 2 (by decide)) heastTarget ht
    · exact (sideMap_disjoint (diagonalCells n) (diagonalCells n)
        (fun c => (c.1 + 1, c.1)) id 1 2 (by decide)) hnorth ht
  exact ((allSignalPorts_nodup n).append
    (diagonalNorthPorts_nodup n) hSNorth).append
      (diagonalEastPorts_nodup n) hSEast

/-- The two literal source/target side labels of any printed diagonal
turn belong to the global duplicate-free endpoint list. -/
theorem diagonalTurn_endpoints_mem (n : ℕ)
    (first second : ℕ × ℕ)
    (hturn : (first, second) ∈ diagonalTurns n) :
    (first, (1 : Fin 4)) ∈ allSignalAndTurnPorts n ∧
      (second, (2 : Fin 4)) ∈ allSignalAndTurnPorts n := by
  obtain ⟨cell, hcell, hpair⟩ := List.mem_map.mp hturn
  change cell ∈ diagonalCells n at hcell
  have hfirst : first = (cell.1 + 1, cell.1) :=
    congrArg Prod.fst hpair.symm
  have hsecond : second = cell := congrArg Prod.snd hpair.symm
  subst first
  subst second
  constructor
  · apply List.mem_append.mpr
    left
    apply List.mem_append.mpr
    right
    exact List.mem_map.mpr ⟨cell, hcell, rfl⟩
  · apply List.mem_append.mpr
    right
    exact List.mem_map.mpr ⟨cell, hcell, rfl⟩

theorem southJoin_endpoints_mem_full (n : ℕ)
    (first second : ℕ × ℕ)
    (hjoin : (first, second) ∈ southJoins n) :
    (first, (3 : Fin 4)) ∈ allSignalAndTurnPorts n ∧
      (second, (1 : Fin 4)) ∈ allSignalAndTurnPorts n := by
  obtain ⟨hfirst, hsecond⟩ := southJoin_endpoints_mem n first second hjoin
  exact ⟨List.mem_append.mpr (Or.inl
    (List.mem_append.mpr (Or.inl hfirst))),
    List.mem_append.mpr (Or.inl
      (List.mem_append.mpr (Or.inl hsecond)))⟩

theorem eastJoin_endpoints_mem_full (n : ℕ)
    (first second : ℕ × ℕ)
    (hjoin : (first, second) ∈ eastJoins n) :
    (first, (2 : Fin 4)) ∈ allSignalAndTurnPorts n ∧
      (second, (0 : Fin 4)) ∈ allSignalAndTurnPorts n := by
  obtain ⟨hfirst, hsecond⟩ := eastJoin_endpoints_mem n first second hjoin
  exact ⟨List.mem_append.mpr (Or.inl
    (List.mem_append.mpr (Or.inl hfirst))),
    List.mem_append.mpr (Or.inl
      (List.mem_append.mpr (Or.inl hsecond)))⟩

end Undec.Core.Holant.Problem.NumberedThreeColouringHalfMatrixSignalFreshness
