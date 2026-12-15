module

public import Undec.Core.Holant.Complexity.Structured.RetainedWordRow
public import Undec.Core.Holant.Complexity.Structured.FramedListFlatten
public import Undec.Core.Holant.Complexity.Structured.FramedListMap
public import Undec.Core.Holant.Complexity.Structured.FramedListAppend
public import Undec.Core.Holant.Complexity.Structured.FramedListSingleton
public import Undec.Core.Holant.Complexity.Structured.ProductRouting
public import Undec.Core.Holant.Complexity.Structured.Constant

/-!
# Cartesian products of physically framed lists

The retained-row host copies one complete right-hand list per left
entry, while the flatten host joins the rows. Both loops are paid for
by physical input frames. Iterating this construction a fixed number
of times gives a polynomial-time generator for a fixed-dimensional
grid of candidate count vectors.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.Structured

/-- All ordered pairs of elements from two framed input lists, in
left-major order. -/
noncomputable def cartesianFramedList
    {α β : Type} (first : BitEncoding α) (second : BitEncoding β) :
    Program (List α × List β) (List (α × β))
      (prodBitEncoding (listBitEncoding first)
        (listBitEncoding second))
      (listBitEncoding (prodBitEncoding first second)) := by
  let A := listBitEncoding first
  let B := listBitEncoding second
  let pair := prodBitEncoding first second
  let row : Program (List β × α) (List (α × β))
      (prodBitEncoding B first) (listBitEncoding pair) :=
    (retainedWordRow (Program.identity pair)).comp
      (swapProduct B first)
  exact ((flattenFramedList pair).comp
    (retainedWordRow row)).comp (swapProduct A B)

@[simp] theorem cartesianFramedList_run
    {α β : Type} (first : BitEncoding α) (second : BitEncoding β)
    (left : List α) (right : List β) :
    (cartesianFramedList first second).run (left, right) =
      left.flatMap (fun x => right.map (fun y => (x, y))) := by
  simp [cartesianFramedList, List.flatMap_def]

/-- Append one element to a framed list using only structured list
machines. -/
noncomputable def appendSingletonFramedList
    {α : Type} (encoding : BitEncoding α) :
    Program (List α × α) (List α)
      (prodBitEncoding (listBitEncoding encoding) encoding)
      (listBitEncoding encoding) :=
  (appendFramedList encoding).comp
    ((Program.identity (listBitEncoding encoding)).parallel
      (singletonFramedList encoding))

@[simp] theorem appendSingletonFramedList_run
    {α : Type} (encoding : BitEncoding α)
    (values : List α) (value : α) :
    (appendSingletonFramedList encoding).run (values, value) =
      values ++ [value] := by
  simp [appendSingletonFramedList]

/-- Enumerate length-`dimension` tuples from one physically framed
alphabet. The dimension is fixed when the program is built, so the
output cardinality is a fixed power of the input list length. -/
noncomputable def fixedCartesianPowerFramedList
    {α : Type} (encoding : BitEncoding α) :
    (dimension : ℕ) →
      Program (List α) (List (List α))
        (listBitEncoding encoding)
        (listBitEncoding (listBitEncoding encoding))
  | 0 => constant (listBitEncoding encoding)
      (listBitEncoding (listBitEncoding encoding)) [[]]
  | dimension + 1 =>
      (mapFramedList (appendSingletonFramedList encoding)).comp
        ((cartesianFramedList (listBitEncoding encoding) encoding).comp
          ((fixedCartesianPowerFramedList encoding dimension).fanout
            (Program.identity (listBitEncoding encoding))))

@[simp] theorem fixedCartesianPowerFramedList_run_zero
    {α : Type} (encoding : BitEncoding α) (values : List α) :
    (fixedCartesianPowerFramedList encoding 0).run values = [[]] :=
  rfl

@[simp] theorem fixedCartesianPowerFramedList_run_succ
    {α : Type} (encoding : BitEncoding α)
    (dimension : ℕ) (values : List α) :
    (fixedCartesianPowerFramedList encoding (dimension + 1)).run values =
      ((fixedCartesianPowerFramedList encoding dimension).run values).flatMap
        (fun initial => values.map (fun value => initial ++ [value])) := by
  simp [fixedCartesianPowerFramedList,
    List.map_flatMap, List.map_map, Function.comp_def]

/-- The physical output count is the stated fixed power. -/
theorem fixedCartesianPowerFramedList_length
    {α : Type} (encoding : BitEncoding α)
    (dimension : ℕ) (values : List α) :
    ((fixedCartesianPowerFramedList encoding dimension).run
      values).length = values.length ^ dimension := by
  induction dimension with
  | zero => simp
  | succ dimension ih =>
      rw [fixedCartesianPowerFramedList_run_succ,
        List.length_flatMap]
      simp only [List.length_map]
      have hsum (rows : List (List α)) :
          (rows.map fun _ => values.length).sum =
            rows.length * values.length := by
        induction rows with
        | nil => simp
        | cons row rows ihRows =>
            simp [Nat.succ_mul, Nat.add_comm]
      rw [hsum, ih, pow_succ]

/-- Every emitted row has exactly the chosen fixed dimension. -/
theorem fixedCartesianPowerFramedList_tuple_length
    {α : Type} (encoding : BitEncoding α)
    (dimension : ℕ) (values tuple : List α)
    (hmem : tuple ∈
      (fixedCartesianPowerFramedList encoding dimension).run values) :
    tuple.length = dimension := by
  induction dimension generalizing tuple with
  | zero =>
      have hnil : tuple = [] := by simpa using hmem
      simp [hnil]
  | succ dimension ih =>
      rw [fixedCartesianPowerFramedList_run_succ] at hmem
      obtain ⟨initial, hin, hmap⟩ := List.mem_flatMap.mp hmem
      obtain ⟨value, _, heq⟩ := List.mem_map.mp hmap
      subst tuple
      simp [ih initial hin]

/-- Every coordinate in an emitted tuple comes from the input
alphabet. -/
theorem fixedCartesianPowerFramedList_tuple_mem
    {α : Type} (encoding : BitEncoding α)
    (dimension : ℕ) (values tuple : List α)
    (hmem : tuple ∈
      (fixedCartesianPowerFramedList encoding dimension).run values) :
    ∀ value ∈ tuple, value ∈ values := by
  induction dimension generalizing tuple with
  | zero =>
      have hnil : tuple = [] := by simpa using hmem
      simp [hnil]
  | succ dimension ih =>
      rw [fixedCartesianPowerFramedList_run_succ] at hmem
      obtain ⟨initial, hin, hmap⟩ := List.mem_flatMap.mp hmem
      obtain ⟨last, hlast, heq⟩ := List.mem_map.mp hmap
      subst tuple
      intro value hvalue
      rcases List.mem_append.mp hvalue with hfirst | hlastValue
      · exact ih initial hin value hfirst
      · have heq : value = last := by simpa using hlastValue
        exact heq ▸ hlast

/-- Every tuple of the prescribed length whose entries belong to the
input list occurs in the generated grid. -/
theorem fixedCartesianPowerFramedList_mem_of_forall_mem
    {α : Type} (encoding : BitEncoding α)
    (dimension : ℕ) (values tuple : List α)
    (hlength : tuple.length = dimension)
    (hvalues : ∀ value ∈ tuple, value ∈ values) :
    tuple ∈
      (fixedCartesianPowerFramedList encoding dimension).run values := by
  induction dimension generalizing tuple with
  | zero =>
      have hnil : tuple = [] := List.length_eq_zero_iff.mp hlength
      subst tuple
      simp
  | succ dimension ih =>
      have hnonempty : tuple ≠ [] := by
        intro hnil
        simp [hnil] at hlength
      let initial := tuple.dropLast
      let last := tuple.getLast hnonempty
      have hsplit : initial ++ [last] = tuple :=
        List.dropLast_append_getLast hnonempty
      have hinLength : initial.length = dimension := by
        rw [← hsplit] at hlength
        simp at hlength
        omega
      have hinValues : ∀ value ∈ initial, value ∈ values := by
        intro value hmem
        apply hvalues value
        rw [← hsplit]
        exact List.mem_append.mpr (Or.inl hmem)
      have hlast : last ∈ values := by
        apply hvalues last
        rw [← hsplit]
        simp
      rw [fixedCartesianPowerFramedList_run_succ]
      apply List.mem_flatMap.mpr
      refine ⟨initial, ih initial hinLength hinValues, ?_⟩
      exact List.mem_map.mpr ⟨last, hlast, hsplit⟩

end Undec.Core.Holant.Complexity.Structured
