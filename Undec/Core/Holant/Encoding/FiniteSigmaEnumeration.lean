module

public import Mathlib

/-!
# Counting a finite dependent port enumeration

Enumerating each row index and then each port of that row visits every
element of the dependent sum once. Composing with an equivalence to
`Fin edgeCount` makes every edge name occur exactly once in the flattened
list. This is independent of the order chosen for rows or edge names.
-/

@[expose] public section

namespace Undec.Core.Holant.Encoding

/-- The list of all dependent row/port positions in row-major order. -/
def sigmaPortList (rowCount : ℕ) (arity : Fin rowCount → ℕ) :
    List (Σ row : Fin rowCount, Fin (arity row)) :=
  (List.ofFn fun row : Fin rowCount => row).sigma
    (fun row => List.ofFn fun port : Fin (arity row) => port)

/-- The row-major dependent enumeration has no duplicates. -/
theorem sigmaPortList_nodup
    (rowCount : ℕ) (arity : Fin rowCount → ℕ) :
    (sigmaPortList rowCount arity).Nodup := by
  unfold sigmaPortList
  apply List.Nodup.sigma
  · exact List.nodup_ofFn.mpr (fun _ _ h => h)
  · intro row
    exact List.nodup_ofFn.mpr (fun _ _ h => h)

/-- Every dependent row/port position appears in the row-major list. -/
theorem mem_sigmaPortList
    (rowCount : ℕ) (arity : Fin rowCount → ℕ)
    (position : Σ row : Fin rowCount, Fin (arity row)) :
    position ∈ sigmaPortList rowCount arity := by
  rcases position with ⟨row, port⟩
  exact List.mem_sigma.mpr
    ⟨List.mem_ofFn.mpr ⟨row, rfl⟩,
      List.mem_ofFn.mpr ⟨port, rfl⟩⟩

/-- The row-major enumeration has one entry for each dependent port. -/
theorem sigmaPortList_length
    (rowCount : ℕ) (arity : Fin rowCount → ℕ) :
    (sigmaPortList rowCount arity).length = ∑ row, arity row := by
  simp [sigmaPortList, List.length_sigma, List.sum_ofFn]

/-- Under an edge numbering, the dependent port count equals the edge
count. This is the representation-size fact behind incidence recovery. -/
theorem sum_arity_eq_edgeCount_of_sigma_equiv
    {rowCount edgeCount : ℕ} (arity : Fin rowCount → ℕ)
    (numbering :
      (Σ row : Fin rowCount, Fin (arity row)) ≃ Fin edgeCount) :
    (∑ row, arity row) = edgeCount := by
  have hcard := Fintype.card_congr numbering
  simpa [Fintype.card_sigma] using hcard

/-- Mapping the dependent row-major enumeration is the same list as
flattening the corresponding mapped port rows. -/
theorem map_sigmaPortList_eq_flatten
    {rowCount : ℕ} (arity : Fin rowCount → ℕ)
    {α : Type} (f : (Σ row : Fin rowCount, Fin (arity row)) → α) :
    (sigmaPortList rowCount arity).map f =
      (List.ofFn fun row : Fin rowCount =>
        List.ofFn fun port : Fin (arity row) => f ⟨row, port⟩).flatten := by
  simp [sigmaPortList, List.sigma,
    List.map_ofFn, List.flatMap, Function.comp_def]

/-- An equivalence used as a row/port numbering makes each edge name
occur exactly once in the flattened table. -/
theorem count_flatten_of_sigma_equiv
    {rowCount edgeCount : ℕ}
    (arity : Fin rowCount → ℕ)
    (numbering :
      (Σ row : Fin rowCount, Fin (arity row)) ≃ Fin edgeCount)
    (edge : Fin edgeCount) :
    ((List.ofFn fun row : Fin rowCount =>
      List.ofFn fun port : Fin (arity row) =>
        numbering ⟨row, port⟩).flatten).count edge = 1 := by
  rw [← map_sigmaPortList_eq_flatten arity numbering]
  have hnodup : ((sigmaPortList rowCount arity).map numbering).Nodup :=
    (sigmaPortList_nodup rowCount arity).map numbering.injective
  have hmem : edge ∈ (sigmaPortList rowCount arity).map numbering := by
    let position := numbering.symm edge
    have hposition := mem_sigmaPortList rowCount arity position
    exact List.mem_map.mpr
      ⟨position, hposition, numbering.apply_symm_apply edge⟩
  exact List.count_eq_one_of_mem hnodup hmem

/-- The flattened edge-name list has exactly `edgeCount` entries. -/
theorem length_flatten_of_sigma_equiv
    {rowCount edgeCount : ℕ}
    (arity : Fin rowCount → ℕ)
    (numbering :
      (Σ row : Fin rowCount, Fin (arity row)) ≃ Fin edgeCount) :
    (List.ofFn fun row : Fin rowCount =>
      List.ofFn fun port : Fin (arity row) =>
        numbering ⟨row, port⟩).flatten.length = edgeCount := by
  rw [← map_sigmaPortList_eq_flatten arity numbering,
    List.length_map, sigmaPortList_length]
  exact sum_arity_eq_edgeCount_of_sigma_equiv arity numbering

/-- If every finite edge name occurs once, the list has exactly that many
entries. This also covers the empty finite type. -/
theorem length_eq_of_fin_count_one
    {edgeCount : ℕ} (edges : List (Fin edgeCount))
    (hcount : ∀ edge : Fin edgeCount, edges.count edge = 1) :
    edges.length = edgeCount := by
  let numbering : Fin edges.length ≃ Fin edgeCount :=
    Equiv.ofBijective edges.get
      (List.get_bijective_iff.mpr hcount)
  have hcard := Fintype.card_congr numbering
  simpa using hcard

end Undec.Core.Holant.Encoding
