module

public import Undec.Core.Holant.Bridge.ChallengeClosedPairingUniform
public import Undec.Core.Holant.Complexity.Structured.FramedListLookup
public import Undec.Core.Holant.Complexity.Structured.RetainedWordRow

/-!
# Uniform lookup of a port's vertex row

Physical row indices come from the indexed framed-row host. They are
retained while each row's ports are traversed, yielding parallel ordered
edge and vertex-index lists. First-occurrence lookup then identifies the
vertex row for a requested edge, including the malformed-input default.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge.ClosedSideLookupUniform

open Undec.Core.Holant
open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured
open ClosedPortTableUniform

def pairEncoding : BitEncoding (ℕ × ℕ) :=
  prodBitEncoding natBitEncoding natBitEncoding

/-- Turn `(row index, edge)` into `(edge, row index)`. -/
noncomputable def ownerEntryClient :
    Program (ℕ × ℕ) (ℕ × ℕ)
      pairEncoding pairEncoding :=
  swapProduct natBitEncoding natBitEncoding

/-- One indexed flat row emits an `(edge, vertex)` pair at each port. -/
noncomputable def ownerRowClient :
    Program (Unit × (ℕ × FlatRow)) (List (ℕ × ℕ))
      (prodBitEncoding unitBitEncoding
        (prodBitEncoding natBitEncoding flatRowEncoding))
      (listBitEncoding pairEncoding) :=
  (retainedWordRow ownerEntryClient).comp
    ((Program.parallel
      (Program.identity natBitEncoding)
      (projectSecond natBitEncoding
        (listBitEncoding natBitEncoding))).comp
      (projectSecond unitBitEncoding
        (prodBitEncoding natBitEncoding flatRowEncoding)))

@[simp] theorem ownerRowClient_run
    (index : ℕ) (row : FlatRow) :
    ownerRowClient.run ((), (index, row)) =
      row.2.map fun edge => (edge, index) := by
  rfl

/-- The complete port-to-row relation, in physical row/port order. -/
def ownerPairs (rows : List FlatRow) : List (ℕ × ℕ) :=
  (rows.mapIdx fun index row =>
    row.2.map fun edge => (edge, index)).flatten

noncomputable def ownerPairsProgram :
    Program (List FlatRow) (List (ℕ × ℕ))
      (listBitEncoding flatRowEncoding)
      (listBitEncoding pairEncoding) :=
  ((flattenFramedList pairEncoding).comp
    ((indexedRetainedWordRow ownerRowClient).comp
      (attachUnit (listBitEncoding flatRowEncoding)))).transport
        ownerPairs
        (fun rows => by
          simp [ownerPairs, ownerRowClient_run])

/-- First vertex row carrying the edge, with zero if the edge is absent. -/
def vertexLookup (edge : ℕ) (rows : List FlatRow) : ℕ :=
  let pairs := ownerPairs rows
  (pairs.map Prod.snd)[(pairs.map Prod.fst).idxOf edge]?.getD 0

theorem ownerPairs_flattenRows {e : ℕ} (rows : List (Row e)) :
    ownerPairs (rows.map flattenRow) =
      (rowPortCandidates rows).map fun position =>
        ((edgeAt rows position).val, position.1.val) := by
  simp [ownerPairs, rowPortCandidates, flattenRow,
    List.mapIdx_eq_ofFn, List.map_ofFn, List.map_map,
    List.map_flatten]
  congr 1
  apply List.ofFn_inj.mpr
  funext i
  simp only [Function.comp_def]
  rw [List.map_ofFn]
  change (rows.get i).ports.map
      (fun x : Fin e => (x.val, i.val)) =
    List.ofFn (fun j : Fin (rows.get i).ports.length =>
      (((rows.get i).ports.get j).val, i.val))
  calc
    _ = (List.ofFn (rows.get i).ports.get).map
        (fun x : Fin e => (x.val, i.val)) := by
      rw [List.ofFn_get]
    _ = _ := by rw [List.map_ofFn]; rfl

noncomputable def pairsToRowsProgram :
    Program (List (ℕ × ℕ)) (List ℕ × List ℕ)
      (listBitEncoding pairEncoding)
      (prodBitEncoding
        (listBitEncoding natBitEncoding)
        (listBitEncoding natBitEncoding)) :=
  (mapFramedList
    (projectFirst natBitEncoding natBitEncoding)).fanout
  (mapFramedList
    (projectSecond natBitEncoding natBitEncoding))

/-- Uniform standard TM2 for lookup on a flat side of arbitrary size. -/
noncomputable def program :
    Program (ℕ × List FlatRow) ℕ
      (prodBitEncoding natBitEncoding
        (listBitEncoding flatRowEncoding))
      natBitEncoding :=
  let targetAndPairs :
      Program (ℕ × List FlatRow) (ℕ × List (ℕ × ℕ))
        (prodBitEncoding natBitEncoding
          (listBitEncoding flatRowEncoding))
        (prodBitEncoding natBitEncoding
          (listBitEncoding pairEncoding)) :=
    (projectFirst natBitEncoding
      (listBitEncoding flatRowEncoding)).fanout
    (ownerPairsProgram.comp
      (projectSecond natBitEncoding
        (listBitEncoding flatRowEncoding)))
  ((firstValueForKey natBitEncoding natBitEncoding 0).comp
    ((pairsToRowsProgram.mapSecond natBitEncoding).comp
      targetAndPairs)).transport
        (fun input => vertexLookup input.1 input.2)
        (fun input => by
          rcases input with ⟨edge, rows⟩
          rfl)

theorem vertexLookup_polytime :
    PolytimeComputable
      (prodBitEncoding natBitEncoding
        (listBitEncoding flatRowEncoding))
      natBitEncoding
      (fun input : ℕ × List FlatRow =>
        vertexLookup input.1 input.2) :=
  program.polytime

private theorem firstValue_eq_find?
    {α : Type} (entries : List α)
    (key : α → ℕ) (value : α → ℕ) (target : ℕ) :
    ((entries.map value)[(entries.map key).idxOf target]?).getD 0 =
      ((entries.find? fun entry => decide (key entry = target)).map
        value).getD 0 := by
  induction entries with
  | nil => rfl
  | cons entry entries ih =>
      by_cases hmatch : key entry = target
      · simp [hmatch]
      · simp [hmatch]
        simpa only [List.getElem?_map] using ih

/-- The flat-list lookup agrees with the raw closed-constructor search on
every input, including malformed codes and repeated edge occurrences. -/
theorem vertexLookup_eq_sideVertexLookup {e : ℕ}
    (rows : List (Row e)) (edge : Fin e) :
    vertexLookup edge.val (rows.map flattenRow) =
      sideVertexLookup rows edge := by
  have h := firstValue_eq_find?
    (rowPortCandidates rows)
    (fun position => (edgeAt rows position).val)
    (fun position => position.1.val) edge.val
  simpa [vertexLookup, ownerPairs_flattenRows,
    sideVertexLookup, List.map_map, Fin.ext_iff,
    Function.comp_def] using h

end Undec.Core.Holant.Bridge.ClosedSideLookupUniform
