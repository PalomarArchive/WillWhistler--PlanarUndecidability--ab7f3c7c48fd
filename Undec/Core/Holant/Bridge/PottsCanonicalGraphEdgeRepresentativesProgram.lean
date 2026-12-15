module

public import Undec.Core.Holant.Bridge.PottsSourceOrderedAttachmentProgram
public import Undec.Core.Holant.Complexity.Structured.FramedListEnumerate
public import Undec.Core.Holant.Complexity.Structured.FramedListFilter
public import Undec.Core.Holant.Complexity.Structured.Natural

/-!
# Source-paid undirected edge representatives

The public pairing table contains two darts per graph edge. This
machine enumerates that table physically, retains precisely the
indices smaller than their partners, and prints the retained dart
numbers in source order.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Problem
open Undec.Core.Holant.Source
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "NL" => listBitEncoding N
local notation "NN" => prodBitEncoding N N

/-- The selected smaller dart of each paired public graph edge, in
increasing dart order. The program is total on arbitrary source words. -/
noncomputable def pottsCanonicalEdgeDartsProgram :
    Program PlanarPottsInput (List ℕ)
      pottsInputBitEncoding NL := by
  let pairing : Program _ _ pottsInputBitEncoding NL :=
    (projectSecond NL NL).comp pottsBitizedSourceTablesProgram
  let indexed : Program _ _ pottsInputBitEncoding
      (listBitEncoding NN) :=
    (enumerateFramedList N).comp pairing
  let selected : Program _ _ pottsInputBitEncoding
      (listBitEncoding NN) :=
    (filterFramedList lessThan).comp indexed
  exact (mapFramedList (projectFirst N N)).comp selected

theorem pottsCanonicalEdgeDartsProgram_run
    (input : PlanarPottsInput) :
    pottsCanonicalEdgeDartsProgram.run input =
      (((List.ofFn (fun dart : Fin input.val.dartCount =>
          (input.val.pairing dart).val)).mapIdx
            fun dart partner => (dart, partner)).filter
              (fun row : ℕ × ℕ => decide (row.1 < row.2))).map Prod.fst := by
  have hless : lessThan.run =
      (fun row : ℕ × ℕ => decide (row.1 < row.2)) := by
    funext ⟨first, second⟩
    exact lessThan_run first second
  have hfirst : (projectFirst N N).run =
      (Prod.fst : ℕ × ℕ → ℕ) := by
    funext row
    rfl
  simp [pottsCanonicalEdgeDartsProgram,
    Potts.numericPottsTables, hless, hfirst]

/-- The printed row is the canonical finite-map smaller-dart list,
after erasing the dependent bounds on its entries. -/
theorem pottsCanonicalEdgeDartsProgram_correct
    (input : PlanarPottsInput) :
    pottsCanonicalEdgeDartsProgram.run input =
      ((List.finRange input.val.dartCount).filter
        (fun dart => decide (dart < input.val.pairing dart))).map
          Fin.val := by
  rw [pottsCanonicalEdgeDartsProgram_run]
  have hindexed :
      ((List.ofFn (fun dart : Fin input.val.dartCount =>
          (input.val.pairing dart).val)).mapIdx
            fun dart partner => (dart, partner)) =
        List.ofFn (fun dart : Fin input.val.dartCount =>
          (dart.val, (input.val.pairing dart).val)) := by
    simp [List.mapIdx_eq_ofFn]
  rw [hindexed, List.ofFn_eq_map]
  induction List.finRange input.val.dartCount with
  | nil => rfl
  | cons dart rest ih =>
      by_cases h : dart < input.val.pairing dart
      · simp [List.filter, h, ih]
      · simp [List.filter, h, ih]

end Undec.Core.Holant.Bridge
