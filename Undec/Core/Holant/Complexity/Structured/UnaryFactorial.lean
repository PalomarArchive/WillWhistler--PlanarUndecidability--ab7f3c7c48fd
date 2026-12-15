module

public import Undec.Core.Holant.Complexity.Structured.NaturalListProduct
public import Undec.Core.Holant.Complexity.Structured.FramedListEnumerate
public import Undec.Core.Holant.Complexity.Structured.FramedListMap
public import Undec.Core.Holant.Complexity.Structured.Natural

/-!
# Factorial with a source-paid unary argument

Each input marker pays for one factor. The framed index enumerator
prints `0, …, n-1`; a binary successor turns these into `1, …, n`;
the costed natural-list product multiplies them. A binary-encoded
degree alone would not pay for the factorial's output bits.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.Structured

/-- The successor list of a range multiplies to its factorial. -/
private theorem range_successor_prod_eq_factorial (n : ℕ) :
    ((List.range n).map (· + 1)).prod = n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.map_append,
        List.prod_append, ih]
      simp [Nat.factorial_succ, Nat.mul_comm]

/-- A complete standard-TM2 factorial program, with its changing
argument represented by an actual list of unit markers. -/
noncomputable def factorialFromMarkers :
    Program (List Unit) ℕ
      (listBitEncoding unitBitEncoding)
      natBitEncoding := by
  let indices := enumerateFramedList unitBitEncoding
  let factors := mapFramedList
    (successor.comp
      (projectFirst natBitEncoding unitBitEncoding))
  exact (naturalListProduct.comp
    (factors.comp indices)).transport
      (fun markers => markers.length.factorial)
      (by
        intro markers
        have hindices :
            (markers.mapIdx fun index entry =>
              (index, entry)).map
                (fun pair => pair.1 + 1) =
              (List.range markers.length).map (· + 1) := by
          simp only [List.mapIdx_eq_ofFn,
            List.ofFn_eq_map,
            List.map_map, Function.comp_def]
          rw [← List.map_coe_finRange_eq_range]
          simp only [List.map_map, Function.comp_def]
        simp only [Program.comp_run,
          naturalListProduct_run, factors, indices,
          mapFramedList_run, enumerateFramedList_run]
        change
          (((markers.mapIdx fun index entry =>
              (index, entry)).map
                (fun pair => pair.1 + 1)).prod) =
            markers.length.factorial
        rw [hindices]
        exact range_successor_prod_eq_factorial markers.length)

@[simp] theorem factorialFromMarkers_run
    (markers : List Unit) :
    factorialFromMarkers.run markers =
      markers.length.factorial := rfl

end Undec.Core.Holant.Complexity.Structured
