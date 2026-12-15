module

public import Undec.Core.Holant.Problem.PlanarThreeColouringOneInThreeGlobalFibre
public import Undec.Core.Holant.Problem.PlanarThreeColouringFrameSixFactor

/-!
# A finite, unembedded three-colouring graph for a one-in-three formula

The three vertices of one anchor triangle are shared by every copy of
the eleven-vertex clause core. Each source variable is represented by
one vertex, including variables absent from all clauses. An edge to
the reference vertex restricts each variable to the two Boolean
colours. The five remaining vertices of each clause core are private.

This graph is an intermediate finite edge list. Its edge list makes no
planarity claim; a separate crossover construction must planarize it.
Repeated variables in a clause use the same variable vertex.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

/-- The three anchor vertices, numbered source variables, and five
private vertices per numbered clause row. -/
abbrev FusedAnchorVertex (formula : PositiveOneInThreeCNF) :=
  Fin 3 ⊕ (Fin formula.varCount ⊕
    (Fin formula.clauses.length × Fin 5))

namespace FusedAnchorVertex

def anchor (formula : PositiveOneInThreeCNF) (index : Fin 3) :
    FusedAnchorVertex formula := Sum.inl index

def varVertex (formula : PositiveOneInThreeCNF)
    (index : Fin formula.varCount) :
    FusedAnchorVertex formula := Sum.inr (Sum.inl index)

def privateVertex (formula : PositiveOneInThreeCNF)
    (row : Fin formula.clauses.length) (index : Fin 5) :
    FusedAnchorVertex formula := Sum.inr (Sum.inr (row, index))

end FusedAnchorVertex

/-- The eleven local clause vertices mapped to the shared finite
graph. The three signal positions read the same vertex whenever a
source variable occurs repeatedly. -/
def fusedAnchorClauseVertex (formula : PositiveOneInThreeCNF)
    (row : Fin formula.clauses.length) :
    Fin 11 → FusedAnchorVertex formula := ![
  .anchor formula 0, .anchor formula 1, .anchor formula 2,
  .varVertex formula (formula.rowVariable row 0),
  .varVertex formula (formula.rowVariable row 1),
  .varVertex formula (formula.rowVariable row 2),
  .privateVertex formula row 0, .privateVertex formula row 1,
  .privateVertex formula row 2, .privateVertex formula row 3,
  .privateVertex formula row 4]

/-- The explicit finite edge list. Repeated triangle edges and any
other duplicate edges are harmless for proper-colouring semantics. -/
def fusedAnchorEdges (formula : PositiveOneInThreeCNF) :
    List (FusedAnchorVertex formula × FusedAnchorVertex formula) :=
  [(.anchor formula 0, .anchor formula 1),
   (.anchor formula 0, .anchor formula 2),
   (.anchor formula 1, .anchor formula 2)] ++
  ((List.finRange formula.varCount).map
    (fun index => (.varVertex formula index, .anchor formula 1)) ++
   (List.finRange formula.clauses.length).flatMap
    (fun row => (List.finRange 17).map fun edge =>
      (fusedAnchorClauseVertex formula row (oneInThreeClauseEdge edge).1,
       fusedAnchorClauseVertex formula row (oneInThreeClauseEdge edge).2)))

/-- A proper colouring of the finite edge-list graph. -/
def FusedAnchorProper (formula : PositiveOneInThreeCNF)
    (colour : FusedAnchorVertex formula → Fin 3) : Prop :=
  ∀ edge ∈ fusedAnchorEdges formula,
    colour edge.1 ≠ colour edge.2

instance (formula : PositiveOneInThreeCNF)
    (colour : FusedAnchorVertex formula → Fin 3) :
    Decidable (FusedAnchorProper formula colour) := by
  unfold FusedAnchorProper
  infer_instance

/-- The finite graph's colouring count, before any planarization. -/
def fusedAnchorColouringCount (formula : PositiveOneInThreeCNF) : ℕ :=
  Fintype.card {colour : FusedAnchorVertex formula → Fin 3 //
    FusedAnchorProper formula colour}

/-- The edge-list predicate is exactly a proper triangle, all
Boolean guard edges, and every numbered local clause edge. -/
theorem fusedAnchorProper_iff (formula : PositiveOneInThreeCNF)
    (colour : FusedAnchorVertex formula → Fin 3) :
    FusedAnchorProper formula colour ↔
      Function.Injective (fun index : Fin 3 =>
        colour (.anchor formula index)) ∧
      (∀ index : Fin formula.varCount,
        colour (.varVertex formula index) ≠
          colour (.anchor formula 1)) ∧
      (∀ row : Fin formula.clauses.length,
        oneInThreeClauseEdgesProper
          (fun vertex => colour (fusedAnchorClauseVertex formula row vertex))) := by
  constructor
  · intro h
    have h01 : colour (.anchor formula 0) ≠
        colour (.anchor formula 1) :=
      h (.anchor formula 0, .anchor formula 1)
        (by simp [fusedAnchorEdges])
    have h02 : colour (.anchor formula 0) ≠
        colour (.anchor formula 2) :=
      h (.anchor formula 0, .anchor formula 2)
        (by simp [fusedAnchorEdges])
    have h12 : colour (.anchor formula 1) ≠
        colour (.anchor formula 2) :=
      h (.anchor formula 1, .anchor formula 2)
        (by simp [fusedAnchorEdges])
    refine ⟨?_, ?_, ?_⟩
    · intro first second hsame
      fin_cases first <;> fin_cases second <;>
        simp_all
    · intro index
      apply h (.varVertex formula index, .anchor formula 1)
      simp [fusedAnchorEdges]
    · intro row edge
      apply h
        (fusedAnchorClauseVertex formula row (oneInThreeClauseEdge edge).1,
         fusedAnchorClauseVertex formula row (oneInThreeClauseEdge edge).2)
      simp only [fusedAnchorEdges, List.mem_append]
      right
      right
      apply List.mem_flatMap.mpr
      refine ⟨row, (by simp), ?_⟩
      apply List.mem_map.mpr
      exact ⟨edge, (by simp), rfl⟩
  · rintro ⟨hframe, hguards, hclauses⟩ edge hmem
    simp only [fusedAnchorEdges, List.mem_append] at hmem
    rcases hmem with htri | hguard | hclause
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at htri
      rcases htri with rfl | rfl | rfl
      · exact hframe.ne (by decide : (0 : Fin 3) ≠ 1)
      · exact hframe.ne (by decide : (0 : Fin 3) ≠ 2)
      · exact hframe.ne (by decide : (1 : Fin 3) ≠ 2)
    · obtain ⟨index, _, rfl⟩ := List.mem_map.mp hguard
      exact hguards index
    · obtain ⟨row, _, hrow⟩ := List.mem_flatMap.mp hclause
      obtain ⟨localEdge, _, rfl⟩ := List.mem_map.mp hrow
      exact hclauses row localEdge

/-- The explicit colouring associated to a frame and a complete
Boolean assignment. The unique five private colours are filled in
from the local clause theorem. -/
def fusedAnchorColour (formula : PositiveOneInThreeCNF)
    (frame : Equiv.Perm (Fin 3))
    (bits : Fin formula.varCount → Bool) :
    FusedAnchorVertex formula → Fin 3
  | Sum.inl index => frame index
  | Sum.inr (Sum.inl index) => frame (boolSignalColour (bits index))
  | Sum.inr (Sum.inr (row, index)) =>
      frame ((oneInThreeClausePrivate (formula.rowBits bits row)) index)

@[simp] theorem fusedAnchorColour_anchor
    (formula : PositiveOneInThreeCNF) (frame : Equiv.Perm (Fin 3))
    (bits : Fin formula.varCount → Bool) (index : Fin 3) :
    fusedAnchorColour formula frame bits (.anchor formula index) =
      frame index := rfl

@[simp] theorem fusedAnchorColour_variable
    (formula : PositiveOneInThreeCNF) (frame : Equiv.Perm (Fin 3))
    (bits : Fin formula.varCount → Bool)
    (index : Fin formula.varCount) :
    fusedAnchorColour formula frame bits (.varVertex formula index) =
      frame (boolSignalColour (bits index)) := rfl

@[simp] theorem fusedAnchorColour_private
    (formula : PositiveOneInThreeCNF) (frame : Equiv.Perm (Fin 3))
    (bits : Fin formula.varCount → Bool)
    (row : Fin formula.clauses.length) (index : Fin 5) :
    fusedAnchorColour formula frame bits (.privateVertex formula row index) =
      frame ((oneInThreeClausePrivate (formula.rowBits bits row)) index) := rfl

private theorem fusedAnchorColour_clause
    (formula : PositiveOneInThreeCNF) (frame : Equiv.Perm (Fin 3))
    (bits : Fin formula.varCount → Bool)
    (row : Fin formula.clauses.length) :
    (fun vertex => fusedAnchorColour formula frame bits
      (fusedAnchorClauseVertex formula row vertex)) =
      (fun vertex => frame (oneInThreeClauseColour
        (formula.rowBits bits row)
        (oneInThreeClausePrivate (formula.rowBits bits row)) vertex)) := by
  funext vertex
  fin_cases vertex <;> rfl

/-- Every satisfying assignment constructs a proper colouring of the
complete unembedded finite graph, with no colour multiplicity from
private vertices. -/
theorem fusedAnchorColour_proper
    (formula : PositiveOneInThreeCNF) (frame : Equiv.Perm (Fin 3))
    (bits : Fin formula.varCount → Bool)
    (hsat : formula.Satisfies bits) :
    FusedAnchorProper formula (fusedAnchorColour formula frame bits) := by
  rw [fusedAnchorProper_iff]
  refine ⟨frame.injective, ?_, ?_⟩
  · intro index
    exact frame.injective.ne (boolSignalColour_ne_reference (bits index))
  · intro row
    rw [fusedAnchorColour_clause]
    have hlocal := (formula.satisfies_iff_all_rows bits).mp hsat row
    have hbase :=
      (oneInThreeClause_edges_iff_oneInThree
        (formula.rowBits bits row)
        (oneInThreeClausePrivate (formula.rowBits bits row))).mpr
        ⟨hlocal, rfl⟩
    intro edge
    exact frame.injective.ne (hbase edge)

/-- The edge-list graph has exactly three anchors, one vertex per
source variable, and five private vertices per clause. -/
theorem fusedAnchorVertex_card (formula : PositiveOneInThreeCNF) :
    Fintype.card (FusedAnchorVertex formula) =
      3 + formula.varCount + 5 * formula.clauses.length := by
  simp [FusedAnchorVertex, Fintype.card_sum, Fintype.card_prod]
  omega

/-- The edge-list length is linear in the source variable and clause
counts; repeated triangle edges are retained in this count. -/
theorem fusedAnchorEdges_length (formula : PositiveOneInThreeCNF) :
    (fusedAnchorEdges formula).length =
      3 + formula.varCount + 17 * formula.clauses.length := by
  simp [fusedAnchorEdges, List.length_flatMap]
  omega

/-- Numeric vertex count for a source-paid graph writer. -/
def fusedAnchorNumericVertexCount (formula : PositiveOneInThreeCNF) : ℕ :=
  3 + (formula.varCount + formula.clauses.length * 5)

/-- Canonical contiguous numbering: anchors first, then variables,
then the five private vertices of each clause row. -/
def fusedAnchorNumericEquiv (formula : PositiveOneInThreeCNF) :
    FusedAnchorVertex formula ≃
      Fin (fusedAnchorNumericVertexCount formula) :=
  (Equiv.sumCongr (Equiv.refl (Fin 3))
    (Equiv.sumCongr (Equiv.refl (Fin formula.varCount))
      finProdFinEquiv)).trans
    ((Equiv.sumCongr (Equiv.refl (Fin 3))
      finSumFinEquiv).trans finSumFinEquiv)

/-- A plain list of numeric edge endpoints for the later general
graph planarizer. This is a concrete finite word without embedded-map
certificates. -/
def fusedAnchorNumericEdges (formula : PositiveOneInThreeCNF) :
    List (Fin (fusedAnchorNumericVertexCount formula) ×
      Fin (fusedAnchorNumericVertexCount formula)) :=
  (fusedAnchorEdges formula).map fun edge =>
    (fusedAnchorNumericEquiv formula edge.1,
     fusedAnchorNumericEquiv formula edge.2)

theorem fusedAnchorNumericEdges_length (formula : PositiveOneInThreeCNF) :
    (fusedAnchorNumericEdges formula).length =
      3 + formula.varCount + 17 * formula.clauses.length := by
  simp [fusedAnchorNumericEdges, fusedAnchorEdges_length]

/-- Properness of the public numeric graph. -/
def FusedAnchorNumericProper (formula : PositiveOneInThreeCNF)
    (colour : Fin (fusedAnchorNumericVertexCount formula) → Fin 3) : Prop :=
  ∀ edge ∈ fusedAnchorNumericEdges formula,
    colour edge.1 ≠ colour edge.2

instance (formula : PositiveOneInThreeCNF)
    (colour : Fin (fusedAnchorNumericVertexCount formula) → Fin 3) :
    Decidable (FusedAnchorNumericProper formula colour) := by
  unfold FusedAnchorNumericProper
  infer_instance

/-- Transporting a numeric colour table through the explicit vertex
numbering preserves and reflects every edge inequality. -/
theorem fusedAnchorNumericProper_iff (formula : PositiveOneInThreeCNF)
    (colour : Fin (fusedAnchorNumericVertexCount formula) → Fin 3) :
    FusedAnchorNumericProper formula colour ↔
      FusedAnchorProper formula
        (colour ∘ fusedAnchorNumericEquiv formula) := by
  constructor
  · intro h edge hmem
    apply h (fusedAnchorNumericEquiv formula edge.1,
      fusedAnchorNumericEquiv formula edge.2)
    exact List.mem_map.mpr ⟨edge, hmem, rfl⟩
  · intro h edge hmem
    obtain ⟨source, hsource, hsourceEq⟩ := List.mem_map.mp hmem
    rcases source with ⟨first, second⟩
    subst edge
    exact h (first, second) hsource

def fusedAnchorNumericColouringCount (formula : PositiveOneInThreeCNF) : ℕ :=
  Fintype.card
    {colour : Fin (fusedAnchorNumericVertexCount formula) → Fin 3 //
      FusedAnchorNumericProper formula colour}

/-- The numeric edge-list and structural edge-list graph have exactly
the same proper colourings. -/
theorem fusedAnchorNumericColouringCount_eq
    (formula : PositiveOneInThreeCNF) :
    fusedAnchorNumericColouringCount formula =
      fusedAnchorColouringCount formula := by
  classical
  unfold fusedAnchorNumericColouringCount fusedAnchorColouringCount
  let e := fusedAnchorNumericEquiv formula
  let tableEquiv :
      (Fin (fusedAnchorNumericVertexCount formula) → Fin 3) ≃
        (FusedAnchorVertex formula → Fin 3) :=
    Equiv.arrowCongr e.symm (Equiv.refl (Fin 3))
  apply Fintype.card_congr
  exact Equiv.subtypeEquiv tableEquiv (by
    intro colour
    change FusedAnchorNumericProper formula colour ↔
      FusedAnchorProper formula
        (colour ∘ fusedAnchorNumericEquiv formula)
    exact fusedAnchorNumericProper_iff formula colour)

/-- The ordered colours of the anchor triangle form a permutation. -/
noncomputable def fusedAnchorFrame (formula : PositiveOneInThreeCNF)
    (colour : FusedAnchorVertex formula → Fin 3)
    (hproper : FusedAnchorProper formula colour) :
    Equiv.Perm (Fin 3) :=
  Equiv.ofBijective
    (fun index => colour (.anchor formula index))
    (Finite.injective_iff_bijective.mp
      ((fusedAnchorProper_iff formula colour).mp hproper).1)

@[simp] theorem fusedAnchorFrame_apply
    (formula : PositiveOneInThreeCNF)
    (colour : FusedAnchorVertex formula → Fin 3)
    (hproper : FusedAnchorProper formula colour)
    (index : Fin 3) :
    fusedAnchorFrame formula colour hproper index =
      colour (.anchor formula index) := rfl

private theorem fusedAnchorNormalizedVariable_ne_reference
    (formula : PositiveOneInThreeCNF)
    (colour : FusedAnchorVertex formula → Fin 3)
    (hproper : FusedAnchorProper formula colour)
    (index : Fin formula.varCount) :
    (fusedAnchorFrame formula colour hproper).symm
      (colour (.varVertex formula index)) ≠ 1 := by
  intro heq
  have hguard := ((fusedAnchorProper_iff formula colour).mp hproper).2.1 index
  apply hguard
  calc
    colour (.varVertex formula index) =
        fusedAnchorFrame formula colour hproper
          ((fusedAnchorFrame formula colour hproper).symm
            (colour (.varVertex formula index))) :=
      ((fusedAnchorFrame formula colour hproper).apply_symm_apply _).symm
    _ = fusedAnchorFrame formula colour hproper 1 := congrArg _ heq
    _ = colour (.anchor formula 1) := rfl

/-- Decode each of the source's numbered Boolean variables from its
single guarded graph vertex. -/
noncomputable def fusedAnchorBits (formula : PositiveOneInThreeCNF)
    (colour : FusedAnchorVertex formula → Fin 3)
    (hproper : FusedAnchorProper formula colour) :
    Fin formula.varCount → Bool := fun index =>
  boolSignalColourEquiv.symm
    ⟨(fusedAnchorFrame formula colour hproper).symm
        (colour (.varVertex formula index)),
      by exact fusedAnchorNormalizedVariable_ne_reference formula colour hproper index⟩

private theorem fusedAnchorBits_colour
    (formula : PositiveOneInThreeCNF)
    (colour : FusedAnchorVertex formula → Fin 3)
    (hproper : FusedAnchorProper formula colour)
    (index : Fin formula.varCount) :
    boolSignalColour (fusedAnchorBits formula colour hproper index) =
      (fusedAnchorFrame formula colour hproper).symm
        (colour (.varVertex formula index)) := by
  exact congrArg Subtype.val
    (boolSignalColourEquiv.apply_symm_apply
      ⟨(fusedAnchorFrame formula colour hproper).symm
          (colour (.varVertex formula index)),
        fusedAnchorNormalizedVariable_ne_reference
          formula colour hproper index⟩)

/-- The private colour vector read from one clause after normalizing
the common frame. -/
noncomputable def fusedAnchorPrivateColours (formula : PositiveOneInThreeCNF)
    (colour : FusedAnchorVertex formula → Fin 3)
    (hproper : FusedAnchorProper formula colour)
    (row : Fin formula.clauses.length) : Fin 5 → Fin 3 :=
  fun index => (fusedAnchorFrame formula colour hproper).symm
    (colour (.privateVertex formula row index))

private theorem fusedAnchorNormalizedClauseColour
    (formula : PositiveOneInThreeCNF)
    (colour : FusedAnchorVertex formula → Fin 3)
    (hproper : FusedAnchorProper formula colour)
    (row : Fin formula.clauses.length) :
    (fun vertex => (fusedAnchorFrame formula colour hproper).symm
      (colour (fusedAnchorClauseVertex formula row vertex))) =
      oneInThreeClauseColour
        (formula.rowBits (fusedAnchorBits formula colour hproper) row)
        (fusedAnchorPrivateColours formula colour hproper row) := by
  have hanchor (index : Fin 3) :
      (fusedAnchorFrame formula colour hproper).symm
        (colour (.anchor formula index)) = index := by
    change (fusedAnchorFrame formula colour hproper).symm
      ((fusedAnchorFrame formula colour hproper) index) = index
    exact (fusedAnchorFrame formula colour hproper).symm_apply_apply index
  funext vertex
  fin_cases vertex <;>
    simp [fusedAnchorClauseVertex, fusedAnchorPrivateColours,
      oneInThreeClauseColour, PositiveOneInThreeCNF.rowBits,
      PositiveOneInThreeCNF.rowVariable,
      fusedAnchorBits_colour, hanchor]

/-- A proper finite-graph colouring determines a satisfying complete
Boolean assignment. This also proves the unique clause-private colours
needed to reconstruct the entire graph colouring. -/
theorem fusedAnchorDecode_satisfies_and_private
    (formula : PositiveOneInThreeCNF)
    (colour : FusedAnchorVertex formula → Fin 3)
    (hproper : FusedAnchorProper formula colour) :
    formula.Satisfies (fusedAnchorBits formula colour hproper) ∧
      ∀ row : Fin formula.clauses.length,
        fusedAnchorPrivateColours formula colour hproper row =
          oneInThreeClausePrivate
            (formula.rowBits (fusedAnchorBits formula colour hproper) row) := by
  have hclauses := ((fusedAnchorProper_iff formula colour).mp hproper).2.2
  have hrow (row : Fin formula.clauses.length) :
      OneInThree
        (formula.rowBits (fusedAnchorBits formula colour hproper) row 0)
        (formula.rowBits (fusedAnchorBits formula colour hproper) row 1)
        (formula.rowBits (fusedAnchorBits formula colour hproper) row 2) ∧
      fusedAnchorPrivateColours formula colour hproper row =
        oneInThreeClausePrivate
          (formula.rowBits (fusedAnchorBits formula colour hproper) row) := by
    apply (oneInThreeClause_edges_iff_oneInThree
      (formula.rowBits (fusedAnchorBits formula colour hproper) row)
      (fusedAnchorPrivateColours formula colour hproper row)).mp
    rw [← fusedAnchorNormalizedClauseColour]
    intro edge
    exact (fusedAnchorFrame formula colour hproper).symm.injective.ne
      (hclauses row edge)
  exact ⟨(formula.satisfies_iff_all_rows _).mpr
    (fun row => (hrow row).1), fun row => (hrow row).2⟩

/-- Every proper graph colouring is uniquely a global colour frame
and one satisfying assignment to the complete numbered variable set. -/
noncomputable def fusedAnchorColouringEquiv
    (formula : PositiveOneInThreeCNF) :
    (Equiv.Perm (Fin 3) ×
      {bits : Fin formula.varCount → Bool // formula.Satisfies bits}) ≃
      {colour : FusedAnchorVertex formula → Fin 3 //
        FusedAnchorProper formula colour} where
  toFun pair :=
    ⟨fusedAnchorColour formula pair.1 pair.2.val,
      fusedAnchorColour_proper formula pair.1 pair.2.val pair.2.property⟩
  invFun coloured :=
    (fusedAnchorFrame formula coloured.val coloured.property,
      ⟨fusedAnchorBits formula coloured.val coloured.property,
        (fusedAnchorDecode_satisfies_and_private
          formula coloured.val coloured.property).1⟩)
  left_inv := by
    rintro ⟨frame, ⟨bits, hsat⟩⟩
    let hproper := fusedAnchorColour_proper formula frame bits hsat
    have hframe :
        fusedAnchorFrame formula (fusedAnchorColour formula frame bits)
          hproper = frame := by
      apply Equiv.ext
      intro index
      rfl
    apply Prod.ext
    · exact hframe
    · apply Subtype.ext
      funext index
      have hcolour := fusedAnchorBits_colour formula
        (fusedAnchorColour formula frame bits) hproper index
      rw [hframe, fusedAnchorColour_variable] at hcolour
      rw [frame.symm_apply_apply] at hcolour
      apply boolSignalColourEquiv.injective
      apply Subtype.ext
      exact hcolour
  right_inv := by
    rintro ⟨colour, hproper⟩
    apply Subtype.ext
    funext vertex
    rcases vertex with index | index
    · exact fusedAnchorFrame_apply formula colour hproper index
    · rcases index with index | pair
      · have hcolour := fusedAnchorBits_colour formula colour hproper index
        calc
          fusedAnchorColour formula
              (fusedAnchorFrame formula colour hproper)
              (fusedAnchorBits formula colour hproper)
              (.varVertex formula index) =
            (fusedAnchorFrame formula colour hproper)
              (boolSignalColour
                (fusedAnchorBits formula colour hproper index)) := rfl
          _ = (fusedAnchorFrame formula colour hproper)
                ((fusedAnchorFrame formula colour hproper).symm
                  (colour (.varVertex formula index))) :=
            congrArg _ hcolour
          _ = colour (.varVertex formula index) :=
            (fusedAnchorFrame formula colour hproper).apply_symm_apply _
      · rcases pair with ⟨row, index⟩
        have hprivate :=
          (fusedAnchorDecode_satisfies_and_private
            formula colour hproper).2 row
        calc
          fusedAnchorColour formula
              (fusedAnchorFrame formula colour hproper)
              (fusedAnchorBits formula colour hproper)
              (.privateVertex formula row index) =
            (fusedAnchorFrame formula colour hproper)
              ((oneInThreeClausePrivate
                (formula.rowBits
                  (fusedAnchorBits formula colour hproper) row)) index) := rfl
          _ = (fusedAnchorFrame formula colour hproper)
                (fusedAnchorPrivateColours formula colour hproper row index) :=
            congrArg _ ((congrFun hprivate index).symm)
          _ = colour (.privateVertex formula row index) :=
            (fusedAnchorFrame formula colour hproper).apply_symm_apply _

/-- Exact colouring count of the unembedded source graph, including
unused variables and repeated occurrences within a clause. -/
theorem fusedAnchorColouringCount_eq_six_mul
    (formula : PositiveOneInThreeCNF) :
    fusedAnchorColouringCount formula = 6 * formula.count := by
  classical
  calc
    fusedAnchorColouringCount formula =
        Fintype.card
          (Equiv.Perm (Fin 3) ×
            {bits : Fin formula.varCount → Bool // formula.Satisfies bits}) :=
      Fintype.card_congr (fusedAnchorColouringEquiv formula).symm
    _ = 6 * formula.count := by
      rw [Fintype.card_prod, Fintype.card_perm]
      norm_num
      exact (formula.count_eq_card).symm

theorem fusedAnchorNumericColouringCount_eq_six_mul
    (formula : PositiveOneInThreeCNF) :
    fusedAnchorNumericColouringCount formula =
      6 * formula.count := by
  rw [fusedAnchorNumericColouringCount_eq,
    fusedAnchorColouringCount_eq_six_mul]

/-- No local clause edge joins two signal positions. Thus repeated
source variables cannot collapse a local edge into a loop. -/
theorem fusedAnchorClauseEdge_ne
    (formula : PositiveOneInThreeCNF)
    (row : Fin formula.clauses.length) (edge : Fin 17) :
    fusedAnchorClauseVertex formula row (oneInThreeClauseEdge edge).1 ≠
      fusedAnchorClauseVertex formula row (oneInThreeClauseEdge edge).2 := by
  fin_cases edge <;>
    simp [oneInThreeClauseEdge, fusedAnchorClauseVertex,
      FusedAnchorVertex.anchor, FusedAnchorVertex.varVertex,
      FusedAnchorVertex.privateVertex]

/-- Every edge of the structural finite graph has distinct endpoints. -/
theorem fusedAnchorEdges_loopless
    (formula : PositiveOneInThreeCNF)
    (edge : FusedAnchorVertex formula × FusedAnchorVertex formula)
    (hmem : edge ∈ fusedAnchorEdges formula) :
    edge.1 ≠ edge.2 := by
  simp only [fusedAnchorEdges, List.mem_append] at hmem
  rcases hmem with htri | hguard | hclause
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at htri
    rcases htri with rfl | rfl | rfl <;>
      simp [FusedAnchorVertex.anchor]
  · obtain ⟨index, _, rfl⟩ := List.mem_map.mp hguard
    simp [FusedAnchorVertex.anchor, FusedAnchorVertex.varVertex]
  · obtain ⟨row, _, hrow⟩ := List.mem_flatMap.mp hclause
    obtain ⟨localEdge, _, rfl⟩ := List.mem_map.mp hrow
    exact fusedAnchorClauseEdge_ne formula row localEdge

/-- The numeric edge list is loopless, as required by a conventional
finite simple-graph presentation. Duplicates can be discarded later
without changing the colouring predicate. -/
theorem fusedAnchorNumericEdges_loopless
    (formula : PositiveOneInThreeCNF)
    (edge : Fin (fusedAnchorNumericVertexCount formula) ×
      Fin (fusedAnchorNumericVertexCount formula))
    (hmem : edge ∈ fusedAnchorNumericEdges formula) :
    edge.1 ≠ edge.2 := by
  obtain ⟨source, hsource, rfl⟩ := List.mem_map.mp hmem
  exact (fusedAnchorNumericEquiv formula).injective.ne
    (fusedAnchorEdges_loopless formula source hsource)

end Undec.Core.Holant.Problem
