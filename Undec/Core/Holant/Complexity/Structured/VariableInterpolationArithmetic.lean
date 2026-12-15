module

public import Undec.Core.Holant.Complexity.Structured.IntegerArithmetic
public import Undec.Core.Holant.Complexity.Structured.RationalNormalization
public import Undec.Core.Holant.Complexity.Structured.RationalListProduct
public import Undec.Core.Holant.Complexity.Structured.FramedListFlatten
public import Undec.Core.Holant.Complexity.Structured.FramedListSingleton
public import Undec.Core.Holant.Complexity.Structured.FramedListEnumerate
public import Undec.Core.Holant.Complexity.Structured.FramedListMap
public import Undec.Core.Holant.Complexity.Structured.RetainedWordRow

/-!
# Exact scalar arithmetic for variable-size interpolation

The Lagrange recovery formula uses binary natural indices as rational
nodes and one rational factor for every pair of distinct indices. These
fixed-size operations are compiled here; list enumeration, filtering,
products and sums are separate machine obligations.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.Structured

/-- Convert a canonical binary natural to an exact canonical rational. -/
noncomputable def naturalToRational :
    Program ℕ ℚ natBitEncoding ratBitEncoding :=
  (rationalNormalize.comp
    (naturalToInteger.fanout
      (constant natBitEncoding natBitEncoding 1))).transport
        (fun value => (value : ℚ))
        (by
          intro value
          simp [Rat.mkRat_one])

@[simp] theorem naturalToRational_run (value : ℕ) :
    naturalToRational.run value = (value : ℚ) :=
  rfl

/-- One factor of the Lagrange basis polynomial evaluated at `−1` on
consecutive integer nodes. Applications omit pairs with equal indices. -/
noncomputable def lagrangeNegOneFactor :
    Program (ℕ × ℕ) ℚ
      (prodBitEncoding natBitEncoding natBitEncoding)
      ratBitEncoding := by
  let pairEncoding :=
    prodBitEncoding natBitEncoding natBitEncoding
  let first := projectFirst natBitEncoding natBitEncoding
  let second := projectSecond natBitEncoding natBitEncoding
  let firstRat := naturalToRational.comp first
  let secondRat := naturalToRational.comp second
  let negativeOne := constant pairEncoding ratBitEncoding (-1)
  let numerator := rationalSubtraction.comp
    (negativeOne.fanout secondRat)
  let denominator := rationalSubtraction.comp
    (firstRat.fanout secondRat)
  exact (rationalDivision.comp
    (numerator.fanout denominator)).transport
      (fun pair =>
        ((-1 : ℚ) - (pair.2 : ℚ)) /
          ((pair.1 : ℚ) - (pair.2 : ℚ)))
      (by rintro ⟨leftIndex, rightIndex⟩;
          simp [firstRat, secondRat,
            numerator, denominator, negativeOne, first, second,
            projectFirst_run, projectSecond_run])

@[simp] theorem lagrangeNegOneFactor_run
    (first second : ℕ) :
    lagrangeNegOneFactor.run (first, second) =
      ((-1 : ℚ) - (second : ℚ)) /
        ((first : ℚ) - (second : ℚ)) :=
  rfl

/-- Emit no factor on the diagonal and one exact rational factor for
every off-diagonal pair. -/
noncomputable def lagrangeFactorEntry :
    Program (ℕ × ℕ) (List ℚ)
      (prodBitEncoding natBitEncoding natBitEncoding)
      (listBitEncoding ratBitEncoding) := by
  let pairEncoding :=
    prodBitEncoding natBitEncoding natBitEncoding
  let listEncoding := listBitEncoding ratBitEncoding
  let diagonal := equal
  let empty := constant pairEncoding listEncoding []
  let singleton :=
    (singletonFramedList ratBitEncoding).comp
      lagrangeNegOneFactor
  exact (selectByBool listEncoding).comp
    (diagonal.fanout (empty.fanout singleton))

@[simp] theorem lagrangeFactorEntry_run
    (first second : ℕ) :
    lagrangeFactorEntry.run (first, second) =
      if first = second then [] else
        [((-1 : ℚ) - (second : ℚ)) /
          ((first : ℚ) - (second : ℚ))] := by
  simp [lagrangeFactorEntry]

/-- One Lagrange weight from an indexed list of nodes. A retained-index
framed-row machine forms the factors; flattening removes the diagonal;
the input-length rational product computes the exact weight. -/
noncomputable def lagrangeWeightProgram :
    Program (ℕ × List ℕ) ℚ
      (prodBitEncoding natBitEncoding
        (listBitEncoding natBitEncoding))
      ratBitEncoding :=
  rationalListProduct.comp
    ((flattenFramedList ratBitEncoding).comp
      (retainedWordRow lagrangeFactorEntry))

@[simp] theorem lagrangeWeightProgram_run
    (index : ℕ) (nodes : List ℕ) :
    lagrangeWeightProgram.run (index, nodes) =
      ((nodes.map fun node =>
        if index = node then [] else
          [((-1 : ℚ) - (node : ℚ)) /
            ((index : ℚ) - (node : ℚ))]).flatten).prod := by
  simp [lagrangeWeightProgram]

/-- On a consecutive node row, the compiled weight is the mathematical
Lagrange basis product with the diagonal index removed. -/
theorem lagrangeWeightProgram_run_range
    {n : ℕ} (index : Fin n) :
    lagrangeWeightProgram.run (index.val, List.range n) =
      ∏ j ∈ (Finset.univ : Finset (Fin n)).erase index,
        ((-1 : ℚ) - (j.val : ℚ)) /
          ((index.val : ℚ) - (j.val : ℚ)) := by
  let factor (node : ℕ) : ℚ :=
    ((-1 : ℚ) - (node : ℚ)) /
      ((index.val : ℚ) - (node : ℚ))
  have hflatten :
      ((List.range n).map fun node =>
        if index.val = node then [] else [factor node]).flatten.prod =
      ((List.range n).map fun node =>
        if index.val = node then (1 : ℚ) else factor node).prod := by
    rw [List.prod_flatten, List.map_map]
    congr 1
    apply List.map_congr_left
    intro node _
    by_cases h : index.val = node <;> simp [h]
  dsimp [factor] at hflatten
  rw [lagrangeWeightProgram_run, hflatten]
  have hrow :
      ((List.range n).map fun node =>
        if index.val = node then (1 : ℚ) else factor node).prod =
      ∏ node ∈ Finset.range n,
        if index.val = node then (1 : ℚ) else factor node := by
    rw [← List.prod_toFinset _ List.nodup_range]
    rw [List.toFinset_range]
  rw [hrow, ← Fin.prod_univ_eq_prod_range]
  have hskip :
      (∏ j : Fin n,
        if index.val = j.val then (1 : ℚ) else factor j.val) =
      ∏ j ∈ (Finset.univ : Finset (Fin n)).erase index,
        if index.val = j.val then (1 : ℚ) else factor j.val := by
    apply (Finset.prod_erase
      (Finset.univ : Finset (Fin n))
      (f := fun j =>
        if index.val = j.val then (1 : ℚ) else factor j.val)
      (by simp)).symm
  rw [hskip]
  apply Finset.prod_congr rfl
  intro node hnode
  have hne : index.val ≠ node.val := by
    intro heq
    have : index = node := Fin.ext heq
    exact (Finset.mem_erase.mp hnode).1 this.symm
  simp [factor, hne]

/-- Exact Lagrange evaluation at `−1` from a framed list of sample
values. The list itself supplies the dimension and all index markers;
no binary-encoded dimension is trusted to pay for a large output. -/
noncomputable def lagrangeNegOneRecovery :
    Program (List ℚ) ℚ
      (listBitEncoding ratBitEncoding) ratBitEncoding := by
  let indexedEncoding :=
    prodBitEncoding natBitEncoding ratBitEncoding
  let nodeRowEncoding := listBitEncoding natBitEncoding
  let indexed := enumerateFramedList ratBitEncoding
  let nodes := (mapFramedList
    (projectFirst natBitEncoding ratBitEncoding)).comp indexed
  let context := nodes.fanout indexed
  let entryEncoding :=
    prodBitEncoding nodeRowEncoding indexedEncoding
  let nodeRow := projectFirst nodeRowEncoding indexedEncoding
  let entry := projectSecond nodeRowEncoding indexedEncoding
  let index :=
    (projectFirst natBitEncoding ratBitEncoding).comp entry
  let answer :=
    (projectSecond natBitEncoding ratBitEncoding).comp entry
  let weight := lagrangeWeightProgram.comp
    (index.fanout nodeRow)
  let product := rationalMultiplication.comp
    (answer.fanout weight)
  exact rationalListSum.comp
    ((retainedWordRow product).comp context)

/-- The compiled recovery machine computes the explicit indexed
Lagrange sum for every input list, including the empty list. -/
theorem lagrangeNegOneRecovery_run
    (answers : List ℚ) :
    lagrangeNegOneRecovery.run answers =
      ∑ index : Fin answers.length,
        answers.get index *
          (lagrangeWeightProgram.run
            (index.val, List.range answers.length)) := by
  simp only [lagrangeNegOneRecovery, Program.comp_run,
    rationalListSum_run, retainedWordRow_run,
    Program.fanout_run, enumerateFramedList_run,
    mapFramedList_run, projectFirst_run]
  rw [List.mapIdx_eq_ofFn, List.map_ofFn, List.sum_ofFn]
  simp [List.ofFn_eq_map, List.map_map,
    List.map_coe_finRange_eq_range, Function.comp_def]

theorem lagrangeNegOneRecovery_run_finset
    (answers : List ℚ) :
    lagrangeNegOneRecovery.run answers =
      ∑ index : Fin answers.length,
        answers.getD index.val 0 *
          ∏ node ∈ (Finset.univ :
              Finset (Fin answers.length)).erase index,
            ((-1 : ℚ) - (node.val : ℚ)) /
              ((index.val : ℚ) - (node.val : ℚ)) := by
  rw [lagrangeNegOneRecovery_run]
  apply Finset.sum_congr rfl
  intro index _
  rw [lagrangeWeightProgram_run_range]
  rw [List.getD_eq_getElem _ _ index.isLt]
  rfl

end Undec.Core.Holant.Complexity.Structured
