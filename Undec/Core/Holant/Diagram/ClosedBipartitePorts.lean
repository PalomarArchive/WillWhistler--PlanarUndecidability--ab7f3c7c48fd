module

public import Undec.Core.Holant.Diagram.CodeGlueBipartite
public import Undec.Core.Holant.Diagram.CodeWellFormedCounts
public import Mathlib.Data.Fintype.Sort
public import Mathlib.Order.Sigma

/-!
# Opposite-colour port pairing in a closed numeric shape

In a well-formed closed shape every flag belongs to exactly one vertex
port. When internal edges are bipartite, the fixed-point-free pairing
therefore restricts to a bijection between the false-side and true-side
ordered ports. The numbering and partner search are executable finite
operations; a bit-time proof is separate.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.ShapeCode

/-- Split a finite vertex family by its Boolean side tag, retaining
nullary vertices as well as vertices incident to flags. -/
def splitVerticesByColour
    (code : ShapeCode) (colour : Fin code.vertexCount → Bool) :
    Fin code.vertexCount ≃
      {vertex : Fin code.vertexCount // colour vertex = false} ⊕
      {vertex : Fin code.vertexCount // colour vertex = true} where
  toFun vertex :=
    if hside : colour vertex = false then
      Sum.inl ⟨vertex, hside⟩
    else
      Sum.inr ⟨vertex, by
        cases hvalue : colour vertex <;> simp_all⟩
  invFun
    | Sum.inl vertex => vertex.val
    | Sum.inr vertex => vertex.val
  left_inv := by
    intro vertex
    by_cases hside : colour vertex = false <;> simp [hside]
  right_inv := by
    intro vertex
    cases vertex with
    | inl vertex =>
        rcases vertex with ⟨vertex, hside⟩
        simp [hside]
    | inr vertex =>
        rcases vertex with ⟨vertex, hside⟩
        have hnot : ¬ colour vertex = false := by
          rw [hside]
          decide
        simp [hnot]

/-- The two colour classes partition all vertices, including isolated
ones. -/
theorem sideVertexCards_add
    (code : ShapeCode) (colour : Fin code.vertexCount → Bool) :
    Fintype.card {vertex : Fin code.vertexCount //
        colour vertex = false} +
      Fintype.card {vertex : Fin code.vertexCount //
        colour vertex = true} = code.vertexCount := by
  have hcard := Fintype.card_congr
    (code.splitVerticesByColour colour)
  simpa only [Fintype.card_fin, Fintype.card_sum] using hcard.symm

/-- The two Boolean darts of each edge as a disjoint sum of edge names. -/
def edgeBoolSumEquiv (edgeCount : ℕ) :
    Fin edgeCount × Bool ≃ Fin edgeCount ⊕ Fin edgeCount where
  toFun
    | ⟨edge, false⟩ => Sum.inl edge
    | ⟨edge, true⟩ => Sum.inr edge
  invFun
    | Sum.inl edge => (edge, false)
    | Sum.inr edge => (edge, true)
  left_inv := by
    rintro ⟨edge, side⟩
    cases side <;> rfl
  right_inv := by
    intro side
    cases side <;> rfl

/-- One port of a vertex on a specified Boolean side. -/
abbrev SidePort (code : ShapeCode)
    (colour : Fin code.vertexCount → Bool) (side : Bool) :=
  Σ vertex : {vertex : Fin code.vertexCount // colour vertex = side},
    Fin (code.arity vertex.val)

/-- The numeric flag occupied by a side-tagged port. -/
def sidePortFlag (code : ShapeCode)
    (colour : Fin code.vertexCount → Bool) (side : Bool)
    (position : code.SidePort colour side) :
    Fin code.flagCount :=
  code.portFlag position.1.val position.2

/-- Distinct side-tagged ports occupy distinct flags. -/
theorem sidePortFlag_injective
    (code : ShapeCode) (hwell : code.WellFormed)
    (colour : Fin code.vertexCount → Bool) (side : Bool) :
    Function.Injective (code.sidePortFlag colour side) := by
  rintro ⟨⟨first, hfirst⟩, firstPort⟩
    ⟨⟨second, hsecond⟩, secondPort⟩ heq
  have hpositions :
      (⟨first, firstPort⟩ :
        Σ vertex : Fin code.vertexCount, Fin (code.arity vertex)) =
      ⟨second, secondPort⟩ :=
    code.portFlag_sigma_injective hwell heq
  cases hpositions
  rfl

/-- Each false-side port is paired with some true-side port. -/
theorem exists_paired_truePort
    (code : ShapeCode) (hwell : code.WellFormed)
    (colour : Fin code.vertexCount → Bool)
    (hclosed : code.boundaryCount = 0)
    (hbipartite : code.IsBipartite colour)
    (left : code.SidePort colour false) :
    ∃ right : code.SidePort colour true,
      code.pairing (code.sidePortFlag colour false left) =
        code.sidePortFlag colour true right := by
  let partner := code.pairing (code.sidePortFlag colour false left)
  cases hattach : code.attach partner with
  | inr boundary =>
      have impossible : Fin 0 := Fin.cast hclosed boundary
      exact impossible.elim0
  | inl vertex =>
      obtain ⟨port, hport⟩ :=
        hwell.portFlag_complete vertex partner hattach
      have hpair : code.pairing
          (code.portFlag left.1.val left.2) =
          code.portFlag vertex port := hport.symm
      have hdiff :=
        hbipartite left.1.val left.2 vertex port hpair
      have hside : colour vertex = true := by
        cases hvalue : colour vertex <;>
          simp_all [left.1.prop]
      exact ⟨⟨⟨vertex, hside⟩, port⟩, hpair⟩

/-- Each true-side port is paired with some false-side port. -/
theorem exists_paired_falsePort
    (code : ShapeCode) (hwell : code.WellFormed)
    (colour : Fin code.vertexCount → Bool)
    (hclosed : code.boundaryCount = 0)
    (hbipartite : code.IsBipartite colour)
    (right : code.SidePort colour true) :
    ∃ left : code.SidePort colour false,
      code.pairing (code.sidePortFlag colour true right) =
        code.sidePortFlag colour false left := by
  let partner := code.pairing (code.sidePortFlag colour true right)
  cases hattach : code.attach partner with
  | inr boundary =>
      have impossible : Fin 0 := Fin.cast hclosed boundary
      exact impossible.elim0
  | inl vertex =>
      obtain ⟨port, hport⟩ :=
        hwell.portFlag_complete vertex partner hattach
      have hpair : code.pairing
          (code.portFlag right.1.val right.2) =
          code.portFlag vertex port := hport.symm
      have hdiff :=
        hbipartite right.1.val right.2 vertex port hpair
      have hside : colour vertex = false := by
        cases hvalue : colour vertex <;>
          simp_all [right.1.prop]
      exact ⟨⟨⟨vertex, hside⟩, port⟩, hpair⟩

/-- Find the opposite true-side port by a finite ordered search. The
minimum is unique because well-formed port flags are injective. -/
def pairedTruePort
    (code : ShapeCode) (hwell : code.WellFormed)
    (colour : Fin code.vertexCount → Bool)
    (hclosed : code.boundaryCount = 0)
    (hbipartite : code.IsBipartite colour)
    (left : code.SidePort colour false) :
    code.SidePort colour true := by
  letI : DecidablePred (fun right : Lex (code.SidePort colour true) =>
      code.pairing (code.sidePortFlag colour false left) =
        code.sidePortFlag colour true right) :=
    fun _ => inferInstance
  let candidates : Finset (Lex (code.SidePort colour true)) :=
    Finset.univ.filter fun right =>
      code.pairing (code.sidePortFlag colour false left) =
        code.sidePortFlag colour true right
  have hnonempty : candidates.Nonempty := by
    obtain ⟨right, hright⟩ :=
      code.exists_paired_truePort hwell colour hclosed hbipartite left
    refine ⟨right, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hright⟩
  exact candidates.min' hnonempty

/-- The searched true-side port is the actual paired endpoint. -/
theorem pairing_pairedTruePort
    (code : ShapeCode) (hwell : code.WellFormed)
    (colour : Fin code.vertexCount → Bool)
    (hclosed : code.boundaryCount = 0)
    (hbipartite : code.IsBipartite colour)
    (left : code.SidePort colour false) :
    code.pairing (code.sidePortFlag colour false left) =
      code.sidePortFlag colour true
        (code.pairedTruePort hwell colour hclosed hbipartite left) := by
  letI : DecidablePred (fun right : Lex (code.SidePort colour true) =>
      code.pairing (code.sidePortFlag colour false left) =
        code.sidePortFlag colour true right) :=
    fun _ => inferInstance
  let candidates : Finset (Lex (code.SidePort colour true)) :=
    Finset.univ.filter fun right =>
      code.pairing (code.sidePortFlag colour false left) =
        code.sidePortFlag colour true right
  have hnonempty : candidates.Nonempty := by
    obtain ⟨right, hright⟩ :=
      code.exists_paired_truePort hwell colour hclosed hbipartite left
    refine ⟨right, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hright⟩
  have hmem := Finset.min'_mem candidates hnonempty
  have hspec :
      code.pairing (code.sidePortFlag colour false left) =
        code.sidePortFlag colour true (candidates.min' hnonempty) := by
    simpa [candidates] using hmem
  convert hspec using 1
  rfl

/-- Find the opposite false-side port by the same finite ordered search. -/
def pairedFalsePort
    (code : ShapeCode) (hwell : code.WellFormed)
    (colour : Fin code.vertexCount → Bool)
    (hclosed : code.boundaryCount = 0)
    (hbipartite : code.IsBipartite colour)
    (right : code.SidePort colour true) :
    code.SidePort colour false := by
  letI : DecidablePred (fun left : Lex (code.SidePort colour false) =>
      code.pairing (code.sidePortFlag colour true right) =
        code.sidePortFlag colour false left) :=
    fun _ => inferInstance
  let candidates : Finset (Lex (code.SidePort colour false)) :=
    Finset.univ.filter fun left =>
      code.pairing (code.sidePortFlag colour true right) =
        code.sidePortFlag colour false left
  have hnonempty : candidates.Nonempty := by
    obtain ⟨left, hleft⟩ :=
      code.exists_paired_falsePort hwell colour hclosed hbipartite right
    refine ⟨left, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hleft⟩
  exact candidates.min' hnonempty

/-- The searched false-side port is the actual paired endpoint. -/
theorem pairing_pairedFalsePort
    (code : ShapeCode) (hwell : code.WellFormed)
    (colour : Fin code.vertexCount → Bool)
    (hclosed : code.boundaryCount = 0)
    (hbipartite : code.IsBipartite colour)
    (right : code.SidePort colour true) :
    code.pairing (code.sidePortFlag colour true right) =
      code.sidePortFlag colour false
        (code.pairedFalsePort hwell colour hclosed hbipartite right) := by
  letI : DecidablePred (fun left : Lex (code.SidePort colour false) =>
      code.pairing (code.sidePortFlag colour true right) =
        code.sidePortFlag colour false left) :=
    fun _ => inferInstance
  let candidates : Finset (Lex (code.SidePort colour false)) :=
    Finset.univ.filter fun left =>
      code.pairing (code.sidePortFlag colour true right) =
        code.sidePortFlag colour false left
  have hnonempty : candidates.Nonempty := by
    obtain ⟨left, hleft⟩ :=
      code.exists_paired_falsePort hwell colour hclosed hbipartite right
    refine ⟨left, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hleft⟩
  have hmem := Finset.min'_mem candidates hnonempty
  have hspec :
      code.pairing (code.sidePortFlag colour true right) =
        code.sidePortFlag colour false (candidates.min' hnonempty) := by
    simpa [candidates] using hmem
  convert hspec using 1
  rfl

/-- The searched matching induces the canonical finite bijection between
false-side and true-side ports, including nullary and empty cases. -/
def bipartitePortEquiv
    (code : ShapeCode) (hwell : code.WellFormed)
    (colour : Fin code.vertexCount → Bool)
    (hclosed : code.boundaryCount = 0)
    (hbipartite : code.IsBipartite colour) :
    code.SidePort colour false ≃ code.SidePort colour true := by
  let toRight (left : code.SidePort colour false) :
      code.SidePort colour true :=
    code.pairedTruePort hwell colour hclosed hbipartite left
  let toLeft (right : code.SidePort colour true) :
      code.SidePort colour false :=
    code.pairedFalsePort hwell colour hclosed hbipartite right
  refine
    { toFun := toRight
      invFun := toLeft
      left_inv := ?_
      right_inv := ?_ }
  · intro left
    have hright := code.pairing_pairedTruePort
      hwell colour hclosed hbipartite left
    have hleft := code.pairing_pairedFalsePort
      hwell colour hclosed hbipartite (toRight left)
    apply code.sidePortFlag_injective hwell colour false
    calc
      code.sidePortFlag colour false (toLeft (toRight left)) =
          code.pairing
            (code.sidePortFlag colour true (toRight left)) := hleft.symm
      _ = code.pairing
            (code.pairing (code.sidePortFlag colour false left)) := by
          rw [hright]
      _ = code.sidePortFlag colour false left :=
        hwell.pairing_involutive _
  · intro right
    have hleft := code.pairing_pairedFalsePort
      hwell colour hclosed hbipartite right
    have hright := code.pairing_pairedTruePort
      hwell colour hclosed hbipartite (toLeft right)
    apply code.sidePortFlag_injective hwell colour true
    calc
      code.sidePortFlag colour true (toRight (toLeft right)) =
          code.pairing
            (code.sidePortFlag colour false (toLeft right)) := hright.symm
      _ = code.pairing
            (code.pairing (code.sidePortFlag colour true right)) := by
          rw [hleft]
      _ = code.sidePortFlag colour true right :=
        hwell.pairing_involutive _

/-- The forward endpoint map is exactly the original numeric pairing. -/
theorem pairing_sidePortFlag_false
    (code : ShapeCode) (hwell : code.WellFormed)
    (colour : Fin code.vertexCount → Bool)
    (hclosed : code.boundaryCount = 0)
    (hbipartite : code.IsBipartite colour)
    (left : code.SidePort colour false) :
    code.pairing (code.sidePortFlag colour false left) =
      code.sidePortFlag colour true
        ((code.bipartitePortEquiv hwell colour hclosed hbipartite) left) := by
  exact code.pairing_pairedTruePort
    hwell colour hclosed hbipartite left

/-- The inverse endpoint map is exactly the original numeric pairing. -/
theorem pairing_sidePortFlag_true
    (code : ShapeCode) (hwell : code.WellFormed)
    (colour : Fin code.vertexCount → Bool)
    (hclosed : code.boundaryCount = 0)
    (hbipartite : code.IsBipartite colour)
    (right : code.SidePort colour true) :
    code.pairing (code.sidePortFlag colour true right) =
      code.sidePortFlag colour false
        ((code.bipartitePortEquiv hwell colour hclosed hbipartite).symm
          right) := by
  exact code.pairing_pairedFalsePort
    hwell colour hclosed hbipartite right

/-- Name each edge by its unique false-side port. The choice of the
`Fin` enumeration changes only numeric edge names. -/
def bipartiteEdgeCount
    (code : ShapeCode) (colour : Fin code.vertexCount → Bool) : ℕ :=
  Fintype.card (code.SidePort colour false)

/-- The increasing lexicographic edge numbering from false-side ordered
ports. Its value is fixed by vertex and port order. -/
def leftEdgeNumbering
    (code : ShapeCode) (colour : Fin code.vertexCount → Bool) :
    code.SidePort colour false ≃ Fin (code.bipartiteEdgeCount colour) := by
  let numbering := Fintype.orderIsoFinOfCardEq
    (Lex (code.SidePort colour false))
    (show Fintype.card (Lex (code.SidePort colour false)) =
      code.bipartiteEdgeCount colour by
        simp [bipartiteEdgeCount])
  exact numbering.symm.toEquiv

/-- The matching transports the same edge names to true-side ports. -/
def rightEdgeNumbering
    (code : ShapeCode) (hwell : code.WellFormed)
    (colour : Fin code.vertexCount → Bool)
    (hclosed : code.boundaryCount = 0)
    (hbipartite : code.IsBipartite colour) :
    code.SidePort colour true ≃ Fin (code.bipartiteEdgeCount colour) :=
  (code.bipartitePortEquiv hwell colour hclosed hbipartite).symm.trans
    (code.leftEdgeNumbering colour)

/-- The two ends of an edge receive the same numeric name. -/
@[simp]
theorem rightEdgeNumbering_bipartitePortEquiv
    (code : ShapeCode) (hwell : code.WellFormed)
    (colour : Fin code.vertexCount → Bool)
    (hclosed : code.boundaryCount = 0)
    (hbipartite : code.IsBipartite colour)
    (left : code.SidePort colour false) :
    (code.rightEdgeNumbering hwell colour hclosed hbipartite)
        ((code.bipartitePortEquiv hwell colour hclosed hbipartite) left) =
      (code.leftEdgeNumbering colour) left := by
  simp [rightEdgeNumbering]

/-- The number of edges in the recovered bipartite presentation is at
most the number of numeric flags. -/
theorem bipartiteEdgeCount_le_flagCount
    (code : ShapeCode) (hwell : code.WellFormed)
    (colour : Fin code.vertexCount → Bool) :
    code.bipartiteEdgeCount colour ≤ code.flagCount := by
  classical
  have hcard := Fintype.card_le_of_injective
    (code.sidePortFlag colour false)
    (code.sidePortFlag_injective hwell colour false)
  simpa only [bipartiteEdgeCount, Fintype.card_fin]
    using hcard

/-- Split the complete ordered port family by vertex colour. -/
noncomputable def splitPortsByColour
    (code : ShapeCode) (colour : Fin code.vertexCount → Bool) :
    (Σ vertex : Fin code.vertexCount, Fin (code.arity vertex)) ≃
      code.SidePort colour false ⊕ code.SidePort colour true where
  toFun position :=
    if hside : colour position.1 = false then
      Sum.inl ⟨⟨position.1, hside⟩, position.2⟩
    else
      Sum.inr ⟨⟨position.1, by
        cases hvalue : colour position.1 <;> simp_all⟩, position.2⟩
  invFun
    | Sum.inl position => ⟨position.1.val, position.2⟩
    | Sum.inr position => ⟨position.1.val, position.2⟩
  left_inv := by
    rintro ⟨vertex, port⟩
    by_cases hside : colour vertex = false <;>
      simp [hside]
  right_inv := by
    intro position
    cases position with
    | inl position =>
        rcases position with ⟨⟨vertex, hside⟩, port⟩
        simp [hside]
    | inr position =>
        rcases position with ⟨⟨vertex, hside⟩, port⟩
        have hnot : ¬ colour vertex = false := by
          rw [hside]
          decide
        simp [hnot]

/-- A closed bipartite shape has exactly two flags per recovered edge,
including the empty graph. -/
theorem flagCount_eq_two_mul_bipartiteEdgeCount
    (code : ShapeCode) (hwell : code.WellFormed)
    (colour : Fin code.vertexCount → Bool)
    (hclosed : code.boundaryCount = 0)
    (hbipartite : code.IsBipartite colour) :
    code.flagCount = 2 * code.bipartiteEdgeCount colour := by
  classical
  have hports :
      Fintype.card
          (Σ vertex : Fin code.vertexCount, Fin (code.arity vertex)) =
        code.bipartiteEdgeCount colour +
          Fintype.card (code.SidePort colour true) := by
    have hcard := Fintype.card_congr
      (code.splitPortsByColour colour)
    simpa only [Fintype.card_sum, bipartiteEdgeCount]
      using hcard
  have hright :
      Fintype.card (code.SidePort colour true) =
        code.bipartiteEdgeCount colour := by
    have hcard := Fintype.card_congr
      (code.bipartitePortEquiv hwell colour hclosed hbipartite)
    simpa only [bipartiteEdgeCount] using hcard.symm
  have hflags := code.portCount_add_boundaryCount_eq_flagCount hwell
  simp only [hclosed, Nat.add_zero] at hflags
  have hportCount :
      code.portCount =
        Fintype.card
          (Σ vertex : Fin code.vertexCount,
            Fin (code.arity vertex)) := by
    simp [ShapeCode.portCount, Fintype.card_sigma]
  rw [← hflags, hportCount, hports, hright]
  omega

/-- In a closed well-formed shape, every flag is exactly one vertex port.
The equivalence is used to compare closed map codes under renumbering. -/
noncomputable def closedPortFlagEquiv
    (code : ShapeCode) (hwell : code.WellFormed)
    (hclosed : code.boundaryCount = 0) :
    (Σ vertex : Fin code.vertexCount, Fin (code.arity vertex)) ≃
      Fin code.flagCount := by
  apply Equiv.ofBijective
    (fun position => code.portFlag position.1 position.2)
  constructor
  · exact code.portFlag_sigma_injective hwell
  · intro flag
    cases hattach : code.attach flag with
    | inl vertex =>
        obtain ⟨port, hport⟩ :=
          hwell.portFlag_complete vertex flag hattach
        exact ⟨⟨vertex, port⟩, hport⟩
    | inr boundary =>
        have impossible : Fin 0 := Fin.cast hclosed boundary
        exact impossible.elim0

@[simp] theorem closedPortFlagEquiv_apply
    (code : ShapeCode) (hwell : code.WellFormed)
    (hclosed : code.boundaryCount = 0)
    (vertex : Fin code.vertexCount)
    (port : Fin (code.arity vertex)) :
    (code.closedPortFlagEquiv hwell hclosed) ⟨vertex, port⟩ =
      code.portFlag vertex port :=
  rfl

/-- Recover the original flag from an edge name and its Boolean side.
This identifies the dart carrier of a recovered `RawCode` with the closed
numeric shape's flag carrier. -/
noncomputable def bipartiteDartFlagEquiv
    (code : ShapeCode) (hwell : code.WellFormed)
    (colour : Fin code.vertexCount → Bool)
    (hclosed : code.boundaryCount = 0)
    (hbipartite : code.IsBipartite colour) :
    Fin (code.bipartiteEdgeCount colour) × Bool ≃
      Fin code.flagCount :=
  (((edgeBoolSumEquiv (code.bipartiteEdgeCount colour)).trans
      (Equiv.sumCongr
        (code.leftEdgeNumbering colour).symm
        (code.rightEdgeNumbering hwell colour hclosed hbipartite).symm)).trans
      (code.splitPortsByColour colour).symm).trans
        (code.closedPortFlagEquiv hwell hclosed)

@[simp] theorem bipartiteDartFlagEquiv_false
    (code : ShapeCode) (hwell : code.WellFormed)
    (colour : Fin code.vertexCount → Bool)
    (hclosed : code.boundaryCount = 0)
    (hbipartite : code.IsBipartite colour)
    (edge : Fin (code.bipartiteEdgeCount colour)) :
    (code.bipartiteDartFlagEquiv hwell colour hclosed hbipartite)
        (edge, false) =
      code.sidePortFlag colour false
        ((code.leftEdgeNumbering colour).symm edge) := by
  rfl

@[simp] theorem bipartiteDartFlagEquiv_true
    (code : ShapeCode) (hwell : code.WellFormed)
    (colour : Fin code.vertexCount → Bool)
    (hclosed : code.boundaryCount = 0)
    (hbipartite : code.IsBipartite colour)
    (edge : Fin (code.bipartiteEdgeCount colour)) :
    (code.bipartiteDartFlagEquiv hwell colour hclosed hbipartite)
        (edge, true) =
      code.sidePortFlag colour true
        ((code.rightEdgeNumbering hwell colour hclosed hbipartite).symm
          edge) := by
  rfl

/-- The right-side port of a numbered edge is the paired endpoint of its
left-side port. -/
theorem rightEdgeNumbering_symm_eq_bipartitePortEquiv
    (code : ShapeCode) (hwell : code.WellFormed)
    (colour : Fin code.vertexCount → Bool)
    (hclosed : code.boundaryCount = 0)
    (hbipartite : code.IsBipartite colour)
    (edge : Fin (code.bipartiteEdgeCount colour)) :
    (code.rightEdgeNumbering hwell colour hclosed hbipartite).symm
        edge =
      (code.bipartitePortEquiv hwell colour hclosed hbipartite)
        ((code.leftEdgeNumbering colour).symm edge) := by
  apply (code.rightEdgeNumbering hwell colour hclosed hbipartite).injective
  simp

/-- Crossing an edge in the original shape corresponds exactly to
flipping the Boolean side of its numbered recovered dart. -/
theorem bipartiteDartFlagEquiv_pairing
    (code : ShapeCode) (hwell : code.WellFormed)
    (colour : Fin code.vertexCount → Bool)
    (hclosed : code.boundaryCount = 0)
    (hbipartite : code.IsBipartite colour)
    (dart : Fin (code.bipartiteEdgeCount colour) × Bool) :
    (code.bipartiteDartFlagEquiv hwell colour hclosed hbipartite)
        (dart.1, !dart.2) =
      code.pairing
        ((code.bipartiteDartFlagEquiv hwell colour hclosed hbipartite)
          dart) := by
  rcases dart with ⟨edge, side⟩
  cases side
  · simp only [Bool.not_false, bipartiteDartFlagEquiv_false,
      bipartiteDartFlagEquiv_true]
    rw [code.rightEdgeNumbering_symm_eq_bipartitePortEquiv
      hwell colour hclosed hbipartite edge]
    exact (code.pairing_sidePortFlag_false hwell colour hclosed
      hbipartite ((code.leftEdgeNumbering colour).symm edge)).symm
  · simp only [Bool.not_true, bipartiteDartFlagEquiv_false,
      bipartiteDartFlagEquiv_true]
    have hright := code.rightEdgeNumbering_symm_eq_bipartitePortEquiv
      hwell colour hclosed hbipartite edge
    have hleft :
        (code.leftEdgeNumbering colour).symm edge =
          (code.bipartitePortEquiv hwell colour hclosed hbipartite).symm
            ((code.rightEdgeNumbering hwell colour hclosed hbipartite).symm
              edge) := by
      rw [hright]
      simp
    rw [hleft]
    exact (code.pairing_sidePortFlag_true hwell colour hclosed
      hbipartite
      ((code.rightEdgeNumbering hwell colour hclosed hbipartite).symm
        edge)).symm

end Undec.Core.Holant.Diagram.ShapeCode
