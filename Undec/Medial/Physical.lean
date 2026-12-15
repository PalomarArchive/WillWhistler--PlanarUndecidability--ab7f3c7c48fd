module

public import Undec.Medial.WeightedValue
public import Undec.Core.Holant.Problem.PottsMedialSourceQueryMachine
public import Undec.Core.Holant.Problem.PottsMedialFixedPalette

/-! The weighted medial query uses the same labelled port schedule as the direct medial compiler. -/

@[expose] public section

namespace Undec.Medial

open Undec.Core.Holant.Problem
open Undec.Core.Holant.Problem.PottsMedial
open Undec.Core.Holant.Source
open Undec.Core.Holant.Source.FinitePairing
open Undec.Core.Holant.Statement
open Undec.Core.Holant.TwoUnitPlane
open scoped Classical BigOperators

/-- The weighted site table in its physical cyclic port order. -/
noncomputable def weightedReversedSiteTensor {K : Type} [Field K] {d u : ℕ}
    (x y : K) (assignment : Fin (4 * u) → Fin d) : K :=
  let decoded := pottsDecodeReversedSite assignment
  matrixValue (x, y) decoded.1 decoded.2

/-- On individual strands the physical port order gives the two noncrossing cyclic pairings. -/
theorem weightedReversedSiteTensor_widthOne {K : Type} [Field K] {d : ℕ}
    (x y : K) (a : Fin 4 → Fin d) :
    weightedReversedSiteTensor (u := 1) x y a =
      x * (if a 0 = a 3 ∧ a 1 = a 2 then 1 else 0) +
      y * ((if a 0 = a 1 then 1 else 0) * (if a 2 = a 3 then 1 else 0)) := by
  let cable (b : Fin d) : Fin 1 → Fin d := fun _ => b
  have decode : pottsDecodeReversedSite (u := 1) a =
      ((cable (a 0), cable (a 1)), (cable (a 3), cable (a 2))) := by
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    all_goals
      funext i
      fin_cases i
      rfl
  have cable_eq (b c : Fin d) : cable b = cable c ↔ b = c :=
    ⟨fun h => congrFun h 0, congrArg cable⟩
  simp only [weightedReversedSiteTensor, decode, matrixValue, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, Prod.mk.injEq, cable_eq, cupCapMatrix, equalityCupVector, smul_eq_mul]
  have hreverse : a 2 = a 3 ↔ a 3 = a 2 := eq_comm
  simp only [hreverse]

/-- The shape and labels of medial rows are independent of the smoothing weights. -/
structure RowLabels {d : ℕ} (P : Presentation d) (u : ℕ) where
  positiveWidth : 0 < u
  siteLabel : Fin P.palette.left.length
  turnLabel : Fin P.palette.right.length
  siteArity : (P.palette.left.get siteLabel).arity = 4 * u
  turnArity : (P.palette.right.get turnLabel).arity = 2

/-- The actual weighted site table and binary equality turn at the declared labels. -/
structure RowTables {d u : ℕ} {P : Presentation d} (L : RowLabels P u) (x y : P.K) : Prop where
  siteTable : ∀ assignment : Fin (4 * u) → Fin d,
    (P.palette.left.get L.siteLabel).table (assignment ∘ Fin.cast L.siteArity) =
      weightedReversedSiteTensor x y assignment
  turnTable : ∀ assignment : Fin 2 → Fin d,
    (P.palette.right.get L.turnLabel).table (assignment ∘ Fin.cast L.turnArity) =
      if assignment 0 = assignment 1 then 1 else 0

variable {d u : ℕ} {P : Presentation d} {L : RowLabels P u} {x y : P.K}

/-- Replacing only the site table lets the original compiler supply the same printed rows. -/
private noncomputable def referencePresentation (L : RowLabels P u) : Presentation d :=
  let site : Signature P.K d := ⟨4 * u, pottsReversedSiteTensor (K := P.K) d u⟩
  P.withPalette ⟨P.palette.left.set L.siteLabel.val site, P.palette.right⟩

private theorem table_cast_of_eq {n : ℕ} {sig : Signature P.K d} {table : (Fin n → Fin d) → P.K}
    (h : sig = ⟨n, table⟩) (assignment : Fin n → Fin d) (arity : sig.arity = n) :
    sig.table (assignment ∘ Fin.cast arity) = table assignment := by
  cases h
  rfl

private noncomputable def referenceResources (T : RowTables L x y) :
    DirectPaletteResources (referencePresentation L) u where
  positiveWidth := L.positiveWidth
  siteLabel := ⟨L.siteLabel.val, by simp [referencePresentation, Presentation.withPalette]⟩
  turnLabel := L.turnLabel
  siteArity := by simp [referencePresentation, Presentation.withPalette]
  turnArity := L.turnArity
  siteTable := by
    intro assignment
    apply table_cast_of_eq
    simp [referencePresentation, Presentation.withPalette]
    rfl
  turnTable := T.turnTable

private noncomputable abbrev referenceRawCode (T : RowTables L x y)
    (input : PlanarPottsInput) : RawCode :=
  rawCode (referencePresentation L) u (referenceResources T) input

/-- The site and turn rows are well formed over the weighted palette. -/
private theorem weighted_wellFormed (T : RowTables L x y) (input : PlanarPottsInput) :
    (referenceRawCode T input).WellFormed P.palette := by
  have hw := rawCode_wellFormed (referencePresentation L) u (referenceResources T) input
  refine ⟨?_, hw.2.1, hw.2.2.1, hw.2.2.2⟩
  intro row hrow
  change row ∈ rowsFromEquiv L.siteLabel.val (siteRowEdgeEquiv input.val input.property.1 u) at hrow
  have label := rowsFromEquiv_label L.siteLabel.val _ row hrow
  have len := rowsFromEquiv_ports_length L.siteLabel.val _ row hrow
  unfold Row.Valid
  rw [label]
  exact ⟨L.siteLabel.isLt, len.trans L.siteArity.symm⟩

/-- The actual plane query for the smoothing weights supplied in `T`. -/
noncomputable def weightedQuery (T : RowTables L x y) (input : PlanarPottsInput) : PlaneInput P :=
  ⟨{ edgeCount := (input.val.dartCount * 2) * u
     left := rowsFromEquiv L.siteLabel.val (siteRowEdgeEquiv input.val input.property.1 u)
     right := rowsFromEquiv L.turnLabel.val (turnRowEdgeEquiv input.val input.property.1 u) },
    by exact weighted_wellFormed T input,
    by exact rawCode_isPlane (referencePresentation L) u (referenceResources T) input⟩

theorem weightedQuery_leftLength (T : RowTables L x y) (input : PlanarPottsInput) :
    (weightedQuery T input).val.left.length = input.val.edgeCount := by
  change (rowsFromEquiv L.siteLabel.val (siteRowEdgeEquiv input.val input.property.1 u)).length = _
  simp [rowsFromEquiv]

theorem weightedQuery_leftLabel (T : RowTables L x y) (input : PlanarPottsInput)
    (row : Row (weightedQuery T input).val.edgeCount)
    (hrow : row ∈ (weightedQuery T input).val.left) : row.label = L.siteLabel.val :=
  rowsFromEquiv_label L.siteLabel.val _ row hrow

/-- The existing numeric writer prints the weighted query with the same labels and edge order. -/
theorem weightedQuery_singleton_polytime (T : RowTables L x y) :
    Nonempty (Turing.TM2ComputableInPolyTime encodePlanarPottsInput
      (encodeList (encodePlaneInput P)) (fun input => [weightedQuery T input])) := by
  obtain ⟨machine⟩ :=
    officialQuery_singleton_polytime (referencePresentation L) u (referenceResources T)
  exact ⟨⟨machine.toTM2ComputableAux, machine.time, machine.outputsFun⟩⟩

theorem weightedQuery_singleton_lengthBound (T : RowTables L x y) :
    ∃ bound : Polynomial ℕ, ∀ input,
      (encodeList (encodePlaneInput P) [weightedQuery T input]).length ≤
        bound.eval (encodePlanarPottsInput input).length :=
  ⟨_, officialQuery_singletonWordLength_le_polynomial
    (referencePresentation L) u (referenceResources T)⟩

private theorem siteRowValue_eq (T : RowTables L x y) (input : PlanarPottsInput)
    (assignment : Fin ((input.val.dartCount * 2) * u) → Fin d)
    (row : Fin input.val.edgeCount) :
    rowValue P.palette.left assignment
      ((referenceRawCode T input).left.get
        (rowsFromEquivIndex L.siteLabel.val (siteRowEdgeEquiv input.val input.property.1 u) row)) =
      weightedReversedSiteTensor x y
        (fun port => assignment (siteRowEdgeEquiv input.val input.property.1 u (row, port))) := by
  let slots := siteRowEdgeEquiv input.val input.property.1 u
  change rowValue P.palette.left assignment
      ((rowsFromEquiv L.siteLabel.val slots).get (rowsFromEquivIndex L.siteLabel.val slots row)) = _
  rw [rowsFromEquiv_get]
  let physicalRow : Row ((input.val.dartCount * 2) * u) :=
    ⟨L.siteLabel.val, (List.finRange (4 * u)).map (fun port => slots (row, port))⟩
  change rowValue P.palette.left assignment physicalRow = _
  have label : physicalRow.label < P.palette.left.length := L.siteLabel.isLt
  have arity : physicalRow.ports.length = (P.palette.left.get ⟨physicalRow.label, label⟩).arity := by
    change ((List.finRange (4 * u)).map (fun port => slots (row, port))).length =
      (P.palette.left.get L.siteLabel).arity
    rw [L.siteArity]
    simp
  simp only [rowValue, dite_eq_left label, dite_eq_left arity]
  rw [← T.siteTable (fun port => assignment (slots (row, port)))]
  congr 1
  funext i
  simp [physicalRow]
  rfl

private theorem siteRowValue_eq_matrix (T : RowTables L x y) (input : PlanarPottsInput)
    (colours : Fin (input.val.dartCount * u) → Fin d)
    (r : LowerEndpoint input.val.pairing) :
    rowValue P.palette.left (edgeColourOfTurns input u colours)
      ((referenceRawCode T input).left.get
        (rowsFromEquivIndex L.siteLabel.val (siteRowEdgeEquiv input.val input.property.1 u)
          (siteRowNumbering input.val input.property.1 r))) =
      matrixValue (x, y)
        (pottsMedialEdgeRow input (turnColoursToCableLabel input u colours) r.val)
        (pottsMedialEdgeColumn input (turnColoursToCableLabel input u colours) r.val) := by
  have numeric :
      (fun port : Fin (4 * u) => edgeColourOfTurns input u colours
        (siteRowEdgeEquiv input.val input.property.1 u
          (siteRowNumbering input.val input.property.1 r, port))) =
      pottsNumericSiteAssignment input.val input.property.1 r
        (turnColoursToCableLabel input u colours) := by
    funext port
    have port_eq : siteRowEdgeEquiv input.val input.property.1 u
        (siteRowNumbering input.val input.property.1 r, port) =
        cableEdgeEquiv input.val u (siteCablePortEquiv input.val input.property.1 u (r, port)) := by
      simp [siteRowEdgeEquiv, siteNumericEdgeEquiv]
    rw [port_eq, edgeColourOfTurns_cablePort]
    rfl
  rw [siteRowValue_eq T, numeric, pottsNumericSiteAssignment_eq_pack]
  simp [weightedReversedSiteTensor, pottsMedialEdgeRow, pottsMedialEdgeColumn]

private noncomputable def matrixProduct (input : PlanarPottsInput)
    (x y : P.K) (label : Fin input.val.dartCount → (Fin u → Fin d)) : P.K :=
  ∏ r ∈ planarPottsEdgeRepresentatives input.val,
    matrixValue (x, y) (pottsMedialEdgeRow input label r) (pottsMedialEdgeColumn input label r)

private theorem leftProduct_eq_matrixProduct (T : RowTables L x y) (input : PlanarPottsInput)
    (colours : Fin (input.val.dartCount * u) → Fin d) :
    ((referenceRawCode T input).left.map (rowValue P.palette.left
      (edgeColourOfTurns input u colours))).prod =
      matrixProduct input x y (turnColoursToCableLabel input u colours) := by
  let rows := siteRowEquiv (referencePresentation L) u (referenceResources T) input
  let label := turnColoursToCableLabel input u colours
  let value (r : Fin (referenceRawCode T input).left.length) :=
    rowValue P.palette.left (edgeColourOfTurns input u colours) ((referenceRawCode T input).left.get r)
  let factor (r : Fin input.val.dartCount) :=
    matrixValue (x, y) (pottsMedialEdgeRow input label r) (pottsMedialEdgeColumn input label r)
  classical
  let : Fintype (LowerEndpoint input.val.pairing) :=
    inferInstanceAs (Fintype {r : Fin input.val.dartCount // r < input.val.pairing r})
  calc
    _ = ∏ r : Fin (referenceRawCode T input).left.length, value r := by
      change ((rowsFromEquiv L.siteLabel.val (siteRowEdgeEquiv input.val input.property.1 u)).map
        (rowValue P.palette.left (edgeColourOfTurns input u colours))).prod = _
      rw [← Fin.prod_univ_fun_getElem]
      rfl
    _ = ∏ r : LowerEndpoint input.val.pairing, value (rows r) :=
      (Equiv.prod_comp rows value).symm
    _ = ∏ r : LowerEndpoint input.val.pairing, factor r.val := by
      apply Finset.prod_congr rfl
      intro r _
      dsimp [rows, value, factor]
      rw [siteRowEquiv_eq_index]
      exact siteRowValue_eq_matrix T input colours r
    _ = _ := by
      symm
      unfold matrixProduct
      apply Finset.prod_subtype
      intro r
      simp [planarPottsEdgeRepresentatives]

/-- Evaluation of the printed weighted query agrees with the local matrix contraction. -/
theorem weightedQuery_holant_eq_siteContraction (T : RowTables L x y) (input : PlanarPottsInput) :
    holant P.palette (weightedQuery T input).val = weightedSiteContraction P.K d u x y input := by
  classical
  let code := referenceRawCode T input
  let leftValue (assignment : Fin ((input.val.dartCount * 2) * u) → Fin d) :=
    (code.left.map (rowValue P.palette.left assignment)).prod
  calc
    _ = ∑ assignment : Fin ((input.val.dartCount * 2) * u) → Fin d,
        if TurnUniform input u assignment then leftValue assignment else 0 := by
      change (∑ assignment : Fin ((input.val.dartCount * 2) * u) → Fin d,
        leftValue assignment * (code.right.map (rowValue P.palette.right assignment)).prod) = _
      apply Finset.sum_congr rfl
      intro assignment _
      have turns : (code.right.map (rowValue P.palette.right assignment)).prod =
          if TurnUniform input u assignment then (1 : P.K) else 0 :=
        rawCode_rightProduct_eq_turnIndicator
          (referencePresentation L) u (referenceResources T) input assignment
      rw [turns]
      split_ifs <;> simp [leftValue]
    _ = ∑ colours : Fin (input.val.dartCount * u) → Fin d,
        leftValue (edgeColourOfTurns input u colours) :=
      sum_turnUniform_eq_sum_turnColours input u leftValue
    _ = ∑ colours : Fin (input.val.dartCount * u) → Fin d,
        matrixProduct input x y (turnColoursToCableLabel input u colours) := by
      exact Finset.sum_congr rfl fun colours _ => leftProduct_eq_matrixProduct T input colours
    _ = _ := Equiv.sum_comp (turnColoursCableEquiv input u) (matrixProduct input x y)

/-- The cross-multiplied polynomial identity for the value of the actual written query. -/
theorem weightedQuery_value (T : RowTables L x y) (input : PlanarPottsInput) :
    ((d : P.K) ^ u) ^ input.val.vertexCount * holant P.palette (weightedQuery T input).val =
      weightedSubsetValue P.K d u x y input := by
  rw [weightedQuery_holant_eq_siteContraction, weightedSiteContraction_eq_subsetValue]

/-- The original fixed Potts point is the specialization at the return weight `d^u`. -/
theorem weightedQuery_pottsWeights (T : RowTables L 1 ((d : P.K) ^ u))
    (hd : 0 < d) (input : PlanarPottsInput) :
    ((d : P.K) ^ u) ^ input.val.vertexCount * holant P.palette (weightedQuery T input).val =
      ((d : P.K) ^ u) ^ input.val.edgeCount * planarPottsQPointValue P.K (d ^ (2 * u)) 1 input := by
  let _ : CharZero P.K := Algebra.charZero_of_charZero ℚ P.K
  have hδ : (d : P.K) ^ u ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hd.ne')
  exact (weightedQuery_value T input).trans (by
    simpa only [one_mul, div_self hδ] using
      weightedSubsetValue_eq_pottsPoint P.K d u 1 ((d : P.K) ^ u) hδ input)

/-- The presentation of the weighted loop-site palette with one site and one equality turn. -/
noncomputable def weightedMedialPalette (K : Type) [Field K] (d u : ℕ) (x y : K) : Palette K d :=
  { left := [⟨4 * u, weightedReversedSiteTensor x y⟩]
    right := [{arity := 2, table := fun a => if a 0 = a 1 then 1 else 0}] }

/-- Equip an exact field and its coordinates with the actual weighted medial palette. -/
noncomputable def weightedMedialPresentation (P : Presentation d) (u : ℕ) (x y : P.K) :
    Presentation d :=
  P.withPalette (weightedMedialPalette P.K d u x y)

noncomputable def weightedMedialLabels (P : Presentation d) (u : ℕ) (x y : P.K) (hu : 0 < u) :
    RowLabels (weightedMedialPresentation P u x y) u where
  positiveWidth := hu
  siteLabel := ⟨0, Nat.zero_lt_one⟩
  turnLabel := ⟨0, Nat.zero_lt_one⟩
  siteArity := rfl
  turnArity := rfl

theorem weightedMedialTables (P : Presentation d) (u : ℕ) (x y : P.K) (hu : 0 < u) :
    RowTables (weightedMedialLabels P u x y hu) x y :=
  ⟨fun _ => rfl, fun _ => rfl⟩

end Undec.Medial
