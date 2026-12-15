module

public import Undec.Core.Holant.Statement.LagrangeClassCountProgram
public import Undec.Core.Holant.Complexity.Structured.FramedListEnumerate
public import Undec.Core.Holant.Complexity.Structured.RetainedWordRow

/-!
# Polynomial-time Lagrange recovery vector

The candidate list is enumerated by its actual physical frames. Each
index is paired with the retained candidate list and moment row, then
passed to the certified single-count program. The output order is the
candidate machine's order.
-/

@[expose] public section

namespace Undec.Core.Holant.Statement

open scoped Classical BigOperators
open Undec.Core.Holant.Complexity.Structured
open Polynomial

variable {d : ℕ} (P : Presentation d)

/-- One indexed candidate entry reads the retained nodes and moments
and recovers the count at that physical index. -/
noncomputable def Presentation.lagrangeRecoveryEntryProgram :
    Program ((List P.K × List P.K) × (ℕ × P.K)) P.K
      (prodBitEncoding
        (prodBitEncoding
          (listBitEncoding P.bitEncoding)
          (listBitEncoding P.bitEncoding))
        (prodBitEncoding natBitEncoding P.bitEncoding))
      P.bitEncoding := by
  let V := P.bitEncoding
  let R := listBitEncoding V
  let context := prodBitEncoding R R
  let numbered := prodBitEncoding natBitEncoding V
  let input := prodBitEncoding context numbered
  let retained := projectFirst context numbered
  let entry := projectSecond context numbered
  let index : Program ((List P.K × List P.K) × (ℕ × P.K))
      ℕ input natBitEncoding :=
    (projectFirst natBitEncoding V).comp entry
  let nodes : Program ((List P.K × List P.K) × (ℕ × P.K))
      (List P.K) input R :=
    (projectFirst R R).comp retained
  let moments : Program ((List P.K × List P.K) × (ℕ × P.K))
      (List P.K) input R :=
    (projectSecond R R).comp retained
  exact P.lagrangeClassCountProgram.comp
    ((index.fanout nodes).fanout moments)

@[simp] theorem Presentation.lagrangeRecoveryEntryProgram_run
    (nodes moments : List P.K) (index : ℕ) (value : P.K) :
    P.lagrangeRecoveryEntryProgram.run
        ((nodes, moments), (index, value)) =
      P.lagrangeClassCountProgram.run
        ((index, nodes), moments) := by
  simp [Presentation.lagrangeRecoveryEntryProgram]

/-- Recover all class counts from a candidate list and its power
moments, with one certified indexed calculation per candidate frame. -/
noncomputable def Presentation.lagrangeRecoveryVectorProgram :
    Program (List P.K × List P.K) (List P.K)
      (prodBitEncoding
        (listBitEncoding P.bitEncoding)
        (listBitEncoding P.bitEncoding))
      (listBitEncoding P.bitEncoding) := by
  let R := listBitEncoding P.bitEncoding
  let context := prodBitEncoding R R
  let nodes := projectFirst R R
  let numbered := (enumerateFramedList P.bitEncoding).comp nodes
  exact (retainedWordRow P.lagrangeRecoveryEntryProgram).comp
    ((Program.identity context).fanout numbered)

@[simp] theorem Presentation.lagrangeRecoveryVectorProgram_run
    (nodes moments : List P.K) :
    P.lagrangeRecoveryVectorProgram.run (nodes, moments) =
      nodes.mapIdx fun index _ =>
        P.lagrangeClassCountProgram.run
          ((index, nodes), moments) := by
  simp [Presentation.lagrangeRecoveryVectorProgram,
    List.mapIdx_eq_ofFn, List.map_ofFn,
    Function.comp_def]

/-- With an actual moment vector, every output entry is the
corresponding explicit Lagrange coefficient sum. -/
theorem Presentation.lagrangeRecoveryVectorProgram_run_ofFn
    (nodes : List P.K) (moments : Fin nodes.length → P.K) :
    P.lagrangeRecoveryVectorProgram.run
        (nodes, List.ofFn moments) =
      List.ofFn fun i : Fin nodes.length =>
        ∑ k : Fin nodes.length,
          (Lagrange.basis Finset.univ nodes.get i).coeff k.val *
            moments k := by
  rw [P.lagrangeRecoveryVectorProgram_run,
    List.mapIdx_eq_ofFn]
  apply List.ofFn_inj.mpr
  funext i
  rw [P.lagrangeClassCountProgram_run_fin
    nodes (List.ofFn moments) i]
  simp

end Undec.Core.Holant.Statement
