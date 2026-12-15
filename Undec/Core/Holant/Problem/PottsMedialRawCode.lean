module

public import Undec.Core.Holant.Problem.PottsMedialNumericPortSchedule
public import Undec.Core.Holant.Problem.PottsMedialReversedSiteTensor
public import Undec.Core.Holant.Statement.Defs
public import Mathlib.Data.Finset.Sort
public import Mathlib.Tactic

/-!
# Numeric bipartite code for medial sites and equality turns

The left shore has one four-bundle site row per source edge. The right
shore has one binary equality-turn row per source dart and cable
strand. Both row families enumerate exactly the same numeric edge set.
The site row's successor blocks use `Fin.rev`, as fixed by the port
equivalence. Palette labels and their table equations are supplied
separately.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.PottsMedial

open Undec.Core.Holant.Source
open Undec.Core.Holant.Source.FinitePairing
open Undec.Core.Holant.Statement

/-- Print rows of one fixed arity by an exact port-to-edge bijection. -/
def rowsFromEquiv {m k n : ℕ}
    (label : ℕ) (ports : Fin m × Fin k ≃ Fin n) :
    List (Row n) :=
  (List.finRange m).map fun row =>
    { label := label
      ports := (List.finRange k).map fun port =>
        ports (row, port) }

theorem rowsFromEquiv_ports_length
    {m k n : ℕ} (label : ℕ)
    (ports : Fin m × Fin k ≃ Fin n)
    (row : Row n)
    (hrow : row ∈ rowsFromEquiv label ports) :
    row.ports.length = k := by
  obtain ⟨index, _, rfl⟩ := List.mem_map.mp hrow
  simp [rowsFromEquiv] at hrow
  simp

theorem rowsFromEquiv_label
    {m k n : ℕ} (label : ℕ)
    (ports : Fin m × Fin k ≃ Fin n)
    (row : Row n)
    (hrow : row ∈ rowsFromEquiv label ports) :
    row.label = label := by
  obtain ⟨index, _, rfl⟩ := List.mem_map.mp hrow
  rfl

theorem rowsFromEquiv_sidePorts
    {m k n : ℕ} (label : ℕ)
    (ports : Fin m × Fin k ≃ Fin n) :
    sidePorts (rowsFromEquiv label ports) =
      ((List.finRange m).sigma fun _ => List.finRange k).map
        (fun slot => ports (slot.1, slot.2)) := by
  simp [sidePorts, rowsFromEquiv, List.sigma,
    List.flatMap_map, List.map_flatMap, List.map_map,
    Function.comp_def]

/-- Every numeric edge occurs once in a row family printed from a
port-to-edge bijection. -/
theorem rowsFromEquiv_count_one
    {m k n : ℕ} (label : ℕ)
    (ports : Fin m × Fin k ≃ Fin n)
    (edge : Fin n) :
    (sidePorts (rowsFromEquiv label ports)).count edge = 1 := by
  classical
  rw [rowsFromEquiv_sidePorts]
  have hbase :
      ((List.finRange m).sigma fun _ => List.finRange k).Nodup :=
    (List.nodup_finRange m).sigma
      (fun _ => List.nodup_finRange k)
  have hnodup :
      (((List.finRange m).sigma fun _ =>
        List.finRange k).map
          (fun slot => ports (slot.1, slot.2))).Nodup :=
    hbase.map (fun first second heq => by
      have hpair := ports.injective heq
      cases first with
      | mk firstRow firstPort =>
        cases second with
        | mk secondRow secondPort =>
          cases hpair
          rfl)
  have hmem : edge ∈
      ((List.finRange m).sigma fun _ => List.finRange k).map
        (fun slot => ports (slot.1, slot.2)) := by
    obtain ⟨⟨row, column⟩, hvalue⟩ := ports.surjective edge
    apply List.mem_map.mpr
    refine ⟨⟨row, column⟩, ?_, hvalue⟩
    exact List.mem_sigma.mpr
      ⟨List.mem_finRange row, List.mem_finRange column⟩
  exact List.count_eq_one_of_mem hnodup hmem

/-- The fixed palette supplies an exact medial site signature on the
left shore and an exact binary equality turn on the right shore.
These are actual palette entries, rather than span or projective
membership hypotheses. -/
structure DirectPaletteResources
    {d : ℕ} (P : Presentation d) (u : ℕ) where
  positiveWidth : 0 < u
  siteLabel : Fin P.palette.left.length
  turnLabel : Fin P.palette.right.length
  siteArity :
    (P.palette.left.get siteLabel).arity = 4 * u
  turnArity :
    (P.palette.right.get turnLabel).arity = 2
  siteTable :
    ∀ assignment : Fin (4 * u) → Fin d,
      (P.palette.left.get siteLabel).table
          (assignment ∘ Fin.cast siteArity) =
        pottsReversedSiteTensor (K := P.K) d u assignment
  turnTable :
    ∀ assignment : Fin 2 → Fin d,
      (P.palette.right.get turnLabel).table
          (assignment ∘ Fin.cast turnArity) =
        if assignment 0 = assignment 1 then 1 else 0

/-- Increasing source edge representatives give stable site row
numbers. -/
noncomputable def siteRowNumbering
    (code : MapCode) (hwell : code.WellFormed) :
    LowerEndpoint code.pairing ≃ Fin code.edgeCount := by
  classical
  letI : LinearOrder (LowerEndpoint code.pairing) :=
    (inferInstance :
      LinearOrder {dart : Fin code.dartCount //
        dart < code.pairing dart})
  letI : Fintype (LowerEndpoint code.pairing) :=
    (inferInstance :
      Fintype {dart : Fin code.dartCount //
        dart < code.pairing dart})
  have hcard :
      Fintype.card (LowerEndpoint code.pairing) =
        code.edgeCount := by
    rw [← planarPottsEdgeRepresentatives_card_eq_edgeCount
      code hwell]
    change Fintype.card
      {dart : Fin code.dartCount // dart < code.pairing dart} = _
    simp [planarPottsEdgeRepresentatives,
      Fintype.card_subtype]
  exact (Fintype.orderIsoFinOfCardEq _ hcard).symm.toEquiv

/-- Numeric row/port slots of the left shore enumerate every cable
edge once, in the planar reversed-successor site order. -/
noncomputable def siteRowEdgeEquiv
    (code : MapCode) (hwell : code.WellFormed) (u : ℕ) :
    Fin code.edgeCount × Fin (4 * u) ≃
      Fin ((code.dartCount * 2) * u) :=
  (Equiv.prodCongr
    (siteRowNumbering code hwell).symm
    (Equiv.refl (Fin (4 * u)))).trans
      (siteNumericEdgeEquiv code hwell u)

/-- Numeric row/port slots of the right shore enumerate the same
cable edges once, grouped into binary equality turns. -/
noncomputable def turnRowEdgeEquiv
    (code : MapCode) (hwell : code.WellFormed) (u : ℕ) :
    Fin (code.dartCount * u) × Fin 2 ≃
      Fin ((code.dartCount * 2) * u) :=
  (Equiv.prodCongr
    (finProdFinEquiv (m := code.dartCount) (n := u)).symm
    finTwoEquiv).trans
      (turnNumericEdgeEquiv code hwell u)

/-- The explicit finite bipartite Holant code for a width-`u` medial
cable. The left rows are edge sites and the right rows are equality
turns. -/
noncomputable def rawCode
    {d : ℕ} (P : Presentation d) (u : ℕ)
    (R : DirectPaletteResources P u)
    (input : PlanarPottsInput) : RawCode where
  edgeCount := (input.val.dartCount * 2) * u
  left := rowsFromEquiv R.siteLabel.val
    (siteRowEdgeEquiv input.val input.property.1 u)
  right := rowsFromEquiv R.turnLabel.val
    (turnRowEdgeEquiv input.val input.property.1 u)

/-- Each target edge occurs once on each shore, and every row uses
the declared actual palette signature arity. -/
theorem rawCode_wellFormed
    {d : ℕ} (P : Presentation d) (u : ℕ)
    (R : DirectPaletteResources P u)
    (input : PlanarPottsInput) :
    (rawCode P u R input).WellFormed P.palette := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro row hrow
    have hlabel := rowsFromEquiv_label R.siteLabel.val
      (siteRowEdgeEquiv input.val input.property.1 u) row hrow
    unfold Row.Valid
    rw [hlabel]
    refine ⟨R.siteLabel.isLt, ?_⟩
    change row.ports.length =
      (P.palette.left.get R.siteLabel).arity
    have hlength : row.ports.length = 4 * u :=
      rowsFromEquiv_ports_length R.siteLabel.val
        (siteRowEdgeEquiv input.val input.property.1 u)
        row hrow
    exact hlength.trans R.siteArity.symm
  · intro row hrow
    have hlabel := rowsFromEquiv_label R.turnLabel.val
      (turnRowEdgeEquiv input.val input.property.1 u) row hrow
    unfold Row.Valid
    rw [hlabel]
    refine ⟨R.turnLabel.isLt, ?_⟩
    change row.ports.length =
      (P.palette.right.get R.turnLabel).arity
    have hlength : row.ports.length = 2 :=
      rowsFromEquiv_ports_length R.turnLabel.val
        (turnRowEdgeEquiv input.val input.property.1 u)
        row hrow
    exact hlength.trans R.turnArity.symm
  · intro edge
    exact rowsFromEquiv_count_one R.siteLabel.val
      (siteRowEdgeEquiv input.val input.property.1 u) edge
  · intro edge
    exact rowsFromEquiv_count_one R.turnLabel.val
      (turnRowEdgeEquiv input.val input.property.1 u) edge

end Undec.Core.Holant.Problem.PottsMedial
