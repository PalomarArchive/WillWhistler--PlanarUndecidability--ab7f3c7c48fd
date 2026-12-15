module

public import Undec.Core.Holant.Problem.PlanarPottsDisjointSumListColourings
public import Undec.Core.Holant.Problem.NumberedThreeColouringHuntCellForestPorts

/-!
# Exact component colouring split of the fixed Hunt forest

The public writer allocates every 64/66-dart Hunt cell before any
signal join. A proper colouring of this literal disjoint-sum map is
exactly one independently proper colouring of each cell. The
equivalence is constructive at the subtype level and introduces no
factor or frame identification.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open Undec.Core.Holant.Problem.Potts
open Undec.Core.Holant.Problem.NumberedThreeColouringHuntCellTablesProgram

def CellColouring (code : MapCode) :=
  {colour : Fin code.dartCount → Fin 3 // ProperThreeColouring code colour}

/-- Nested product of one proper physical colouring per supplied map. -/
def ProperCellTables : List MapCode → Type
  | [] => PUnit.{1}
  | code :: rest => CellColouring code × ProperCellTables rest

/-- Read the proper colouring of one typed block in the nested
component product. -/
def ProperCellTables.get :
    (codes : List MapCode) → ProperCellTables codes →
      (index : Fin codes.length) → CellColouring codes[index.val]
  | [], _, index => Fin.elim0 index
  | code :: rest, family, index => by
      cases index using Fin.cases with
      | zero => exact family.1
      | succ tailIndex => exact ProperCellTables.get rest family.2 tailIndex

/-- The disjoint-sum map fold splits into the head colouring and the
ordered product of all tail colourings. -/
def properDisjointSumListEquiv
    (head : MapCode) (tail : List MapCode) :
    CellColouring (disjointSumList head tail) ≃
      CellColouring head × ProperCellTables tail := by
  induction tail generalizing head with
  | nil =>
      exact (Equiv.prodPUnit (CellColouring head)).symm
  | cons first rest ih =>
      change CellColouring (disjointSumList (head.disjointSum first) rest) ≃
        CellColouring head ×
          (CellColouring first × ProperCellTables rest)
      exact ((ih (head.disjointSum first)).trans
        (Equiv.prodCongr
          (properThreeColouringDisjointSumEquiv head first)
          (Equiv.refl _))).trans
        (Equiv.prodAssoc _ _ _)

/-- The zero-dart initial map contributes exactly one colouring. -/
def huntEmptyCodeColouringEquiv :
    CellColouring huntCellEmptyCode ≃ PUnit.{1} where
  toFun _ := PUnit.unit
  invFun _ := ⟨fun dart => Fin.elim0 dart, by
    constructor <;> intro dart <;> exact Fin.elim0 dart⟩
  left_inv colour := by
    apply Subtype.ext
    funext dart
    exact Fin.elim0 dart
  right_inv _ := rfl

/-- Actual proper forest colourings split into precisely one proper
colouring of every physical Hunt cell in request order. -/
def huntForestProperColouringEquiv
    (requests : List ((ℕ × ℕ) × Bool)) :
    CellColouring (huntCellForestCode requests) ≃
      ProperCellTables (huntCellBlockCodes requests) := by
  change CellColouring
      (disjointSumList huntCellEmptyCode (huntCellBlockCodes requests)) ≃
        ProperCellTables (huntCellBlockCodes requests)
  exact ((properDisjointSumListEquiv
    huntCellEmptyCode (huntCellBlockCodes requests)).trans
      (Equiv.prodCongr huntEmptyCodeColouringEquiv
        (Equiv.refl _))).trans
          (Equiv.punitProd (ProperCellTables (huntCellBlockCodes requests)))

/-- The head component of the split is the literal restriction to its
unchanged initial dart interval. -/
theorem properDisjointSumListEquiv_head_apply
    (head : MapCode) (tail : List MapCode)
    (colour : CellColouring (disjointSumList head tail))
    (dart : Fin head.dartCount) :
    ((properDisjointSumListEquiv head tail colour).1).1 dart =
      colour.1 (disjointSumListPrefixDart head tail dart) := by
  induction tail generalizing head with
  | nil => rfl
  | cons first rest ih =>
      let lifted : Fin (head.disjointSum first).dartCount :=
        finSumFinEquiv (Sum.inl dart)
      have h := ih (head.disjointSum first) colour lifted
      change ((properThreeColouringDisjointSumEquiv head first
        ((properDisjointSumListEquiv
          (head.disjointSum first) rest colour).1)).1).1 dart =
        colour.1 (disjointSumListPrefixDart head (first :: rest) dart)
      have hsite :
          disjointSumListPrefixDart head (first :: rest) dart =
            disjointSumListPrefixDart (head.disjointSum first) rest
              lifted := by
        apply Fin.ext
        rfl
      rw [hsite]
      change ((properDisjointSumListEquiv
        (head.disjointSum first) rest colour).1).1 lifted =
          colour.1 (disjointSumListPrefixDart
            (head.disjointSum first) rest lifted)
      exact h

/-- Every tail component in the nested split reads its actual
variable-length dart interval in the original forest table. -/
theorem properDisjointSumListEquiv_get_apply
    (head : MapCode) (tail : List MapCode)
    (colour : CellColouring (disjointSumList head tail))
    (index : Fin tail.length)
    (dart : Fin tail[index.val].dartCount) :
    (((properDisjointSumListEquiv head tail colour).2).get tail index).1
        dart =
      colour.1 (disjointSumListBlockDart head tail index dart) := by
  induction tail generalizing head with
  | nil => exact Fin.elim0 index
  | cons first rest ih =>
      cases index using Fin.cases with
      | zero =>
          change Fin first.dartCount at dart
          let lifted : Fin (head.disjointSum first).dartCount :=
            finSumFinEquiv (Sum.inr dart)
          have h := properDisjointSumListEquiv_head_apply
            (head.disjointSum first) rest colour lifted
          change ((properThreeColouringDisjointSumEquiv head first
            ((properDisjointSumListEquiv
              (head.disjointSum first) rest colour).1)).2).1 dart =
              colour.1 (disjointSumListBlockDart
                head (first :: rest) 0 dart)
          rw [disjointSumListBlockDart_cons_zero]
          change ((properDisjointSumListEquiv
            (head.disjointSum first) rest colour).1).1 lifted =
              colour.1 (disjointSumListPrefixDart
                (head.disjointSum first) rest lifted)
          exact h
      | succ index =>
          change Fin rest[index.val].dartCount at dart
          have h := ih (head.disjointSum first) colour index dart
          change (((properDisjointSumListEquiv
            (head.disjointSum first) rest colour).2).get rest index).1
              dart =
            colour.1 (disjointSumListBlockDart
              head (first :: rest) index.succ dart)
          rw [disjointSumListBlockDart_cons_succ]
          exact h

/-- The indexed block in the list of physical Hunt cells. -/
def huntForestCellBlockIndex
    (requests : List ((ℕ × ℕ) × Bool))
    (index : Fin requests.length) :
    Fin (huntCellBlockCodes requests).length :=
  ⟨index.val, by simpa [huntCellBlockCodes] using index.isLt⟩

/-- The local port dart, cast to the exact block code in the forest. -/
def huntForestCellLocalPort
    (requests : List ((ℕ × ℕ) × Bool))
    (index : Fin requests.length) (side : Fin 4) :
    Fin (huntCellBlockCodes requests)[
      (huntForestCellBlockIndex requests index).val].dartCount :=
  ⟨(huntCellLocalPort requests[index.val].2 side).val,
    by
      have hlocal :=
        (huntCellLocalPort requests[index.val].2 side).isLt
      simpa [huntForestCellBlockIndex, huntCellBlockCodes,
        huntCellCode_dartCount] using hlocal⟩

/-- The split cell colouring reads the same actual exterior dart as
the unsplit forest colouring. All variable marked offsets are included. -/
theorem huntForestProperColouringEquiv_port_apply
    (requests : List ((ℕ × ℕ) × Bool))
    (colour : CellColouring (huntCellForestCode requests))
    (index : Fin requests.length) (side : Fin 4) :
    (((huntForestProperColouringEquiv requests colour).get
      (huntCellBlockCodes requests)
      (huntForestCellBlockIndex requests index)).1
        (huntForestCellLocalPort requests index side)) =
      colour.1 (huntCellForestPort requests index side) := by
  let block := huntForestCellBlockIndex requests index
  let localDart := huntForestCellLocalPort requests index side
  have h := properDisjointSumListEquiv_get_apply
    huntCellEmptyCode (huntCellBlockCodes requests)
    colour block localDart
  have hdart :
      disjointSumListBlockDart huntCellEmptyCode
        (huntCellBlockCodes requests) block localDart =
      huntCellForestPort requests index side := by
    apply Fin.ext
    simp only [disjointSumListBlockDart, huntCellForestPort_val,
      huntCellEmptyCode, zero_add, block, localDart,
      huntForestCellBlockIndex, huntForestCellLocalPort,
      huntCellBlockOffset]
    have hlengths :
        (huntCellBlockCodes requests).map MapCode.dartCount =
          requests.map (fun request => huntCellDartCount request.2) := by
      simp [huntCellBlockCodes, List.map_map,
        Function.comp_def, huntCellCode_dartCount]
    rw [hlengths]
  change (((properDisjointSumListEquiv huntCellEmptyCode
      (huntCellBlockCodes requests) colour).2).get
        (huntCellBlockCodes requests) block).1 localDart =
      colour.1 (huntCellForestPort requests index side)
  exact h.trans (congrArg colour.1 hdart)

/-- The ordered W,N,E,S boundary of one independent cell colouring
in the exact forest product. -/
def ProperCellTables.huntBoundary
    (requests : List ((ℕ × ℕ) × Bool))
    (family : ProperCellTables (huntCellBlockCodes requests))
    (index : Fin requests.length) : Fin 4 → Fin 3 :=
  fun side =>
    ((family.get (huntCellBlockCodes requests)
      (huntForestCellBlockIndex requests index)).1
        (huntForestCellLocalPort requests index side))

theorem huntForestProperColouringEquiv_boundary
    (requests : List ((ℕ × ℕ) × Bool))
    (colour : CellColouring (huntCellForestCode requests))
    (index : Fin requests.length) (side : Fin 4) :
    (huntForestProperColouringEquiv requests colour).huntBoundary
        requests index side =
      colour.1 (huntCellForestPort requests index side) :=
  huntForestProperColouringEquiv_port_apply requests colour index side

end Undec.Core.Holant.Problem
