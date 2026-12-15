module

public import Mathlib

/-!
# Canonical planar bipartite Holant dichotomy statement definitions

These declarations are the library source of truth for the final theorem.
`Challenge.lean` copies this section under the same names and imports only
Mathlib, so a comparator can check the two environments independently.
This module contains no admitted dichotomy theorem.
-/

@[expose] public section

namespace Undec.Core.Holant.Statement

/-! ## 1. Finite signature palettes over algebraic numbers -/

/-- An algebraic closure of the rational numbers. -/
abbrev Qbar := AlgebraicClosure ℚ

/-- A signature of arity `arity` on a domain of size `d`. The arguments to
`table` are the values on its ordered ports. -/
structure Signature (K : Type) (d : ℕ) where
  arity : ℕ
  table : (Fin arity → Fin d) → K

/-- A finite palette for each of the two vertex classes. -/
structure Palette (K : Type) (d : ℕ) where
  left : List (Signature K d)
  right : List (Signature K d)

def Signature.map {K L : Type} [NonAssocSemiring K] [NonAssocSemiring L] {d : ℕ}
    (f : K →+* L) (s : Signature K d) : Signature L d where
  arity := s.arity
  table := fun x => f (s.table x)

def Palette.map {K L : Type} [NonAssocSemiring K] [NonAssocSemiring L] {d : ℕ}
    (f : K →+* L) (p : Palette K d) : Palette L d where
  left := p.left.map (Signature.map f)
  right := p.right.map (Signature.map f)

/-!
For a fixed algebraic palette, a number field `K` containing its entries is
part of the representation of the exact counting problem. `coordinates`
chooses a fixed rational basis; output is encoded by its finite tuple of
rational coordinates. The ring map identifies these exact values with the
intended elements of `Qbar`.
-/
structure Presentation (d : ℕ) where
  K : Type
  [field : Field K]
  [algebra : Algebra ℚ K]
  dimension : ℕ
  coordinates : K ≃ₗ[ℚ] (Fin dimension → ℚ)
  intoQbar : K →+* Qbar
  palette : Palette K d

attribute [instance] Presentation.field Presentation.algebra

noncomputable def Presentation.denotation {d : ℕ}
    (P : Presentation d) : Palette Qbar d :=
  P.palette.map P.intoQbar

/-! ## 2. Concrete bipartite input codes and exact Holant values -/

/-- An ordered vertex row, referring to an edge at each port. -/
structure Row (edgeCount : ℕ) where
  label : ℕ
  ports : List (Fin edgeCount)

/-- A bipartite multigraph code. Parallel edges and isolated vertices are
allowed; the latter have empty port lists. -/
structure RawCode where
  edgeCount : ℕ
  left : List (Row edgeCount)
  right : List (Row edgeCount)

def sidePorts {e : ℕ} (rows : List (Row e)) : List (Fin e) :=
  rows.flatMap Row.ports

/-- The signature label exists and has exactly the row's number of ports. -/
def Row.Valid {K : Type} {d e : ℕ}
    (side : List (Signature K d)) (row : Row e) : Prop :=
  ∃ h : row.label < side.length,
    row.ports.length = (side.get ⟨row.label, h⟩).arity

/-- Each row has a valid label and arity; every edge occurs exactly once on
each side of the bipartition. The `Fin` port type supplies edge bounds. -/
def RawCode.WellFormed {K : Type} {d : ℕ}
    (palette : Palette K d) (code : RawCode) : Prop :=
  (∀ row ∈ code.left, row.Valid palette.left) ∧
  (∀ row ∈ code.right, row.Valid palette.right) ∧
  (∀ edge : Fin code.edgeCount, (sidePorts code.left).count edge = 1) ∧
  (∀ edge : Fin code.edgeCount, (sidePorts code.right).count edge = 1)

/-- Evaluate a row. On a malformed row this returns zero; only well-formed
codes enter the counting problem. -/
def rowValue {K : Type} [Zero K] {d e : ℕ}
    (side : List (Signature K d)) (assignment : Fin e → Fin d)
    (row : Row e) : K :=
  if hlabel : row.label < side.length then
    let sig := side.get ⟨row.label, hlabel⟩
    if harity : row.ports.length = sig.arity then
      sig.table (fun i => assignment
        (row.ports.get ⟨i.val, by simp [harity, i.isLt]⟩))
    else 0
  else 0

/-- Sum over all edge assignments of the product of all vertex weights.
Empty products are one, including at isolated zero-arity vertices. -/
def holant {K : Type} [CommSemiring K] {d : ℕ}
    (palette : Palette K d) (code : RawCode) : K :=
  ∑ assignment : Fin code.edgeCount → Fin d,
    (code.left.map (rowValue palette.left assignment)).prod *
    (code.right.map (rowValue palette.right assignment)).prod

/-! ## 3. Planarity of the ordered-port multigraph -/

/-- A dart is one end of an edge, tagged by its side of the bipartition.
`false` is left and `true` is right. -/
abbrev Dart (code : RawCode) := Fin code.edgeCount × Bool

def flipDart {code : RawCode} (dart : Dart code) : Dart code :=
  (dart.1, !dart.2)

def flipPerm (code : RawCode) : Equiv.Perm (Dart code) where
  toFun := flipDart
  invFun := flipDart
  left_inv := by
    intro dart
    cases dart with
    | mk edge side => cases side <;> rfl
  right_inv := by
    intro dart
    cases dart with
    | mk edge side => cases side <;> rfl

/-- Next incident edge in the row's cyclic port order. A port index proves
that the row is nonempty, so the modulo operation is well-defined. -/
def Row.nextPort {e : ℕ} (row : Row e)
    (i : Fin row.ports.length) : Fin e :=
  row.ports.get ⟨(i.val + 1) % row.ports.length,
    Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- The permutation rotates the left darts and right darts around their
vertices in exactly the supplied port order. -/
def RotationMatches (code : RawCode)
    (rotation : Equiv.Perm (Dart code)) : Prop :=
  (∀ row ∈ code.left, ∀ i : Fin row.ports.length,
    rotation (row.ports.get i, false) = (row.nextPort i, false)) ∧
  (∀ row ∈ code.right, ∀ i : Fin row.ports.length,
    rotation (row.ports.get i, true) = (row.nextPort i, true))

/-- A dart's unique numeric rank, used to count each orbit once. -/
def dartRank {code : RawCode} (dart : Dart code) : ℕ :=
  2 * dart.1.val + if dart.2 then 1 else 0

theorem dartRank_injective {code : RawCode} :
    Function.Injective (dartRank (code := code)) := by
  intro a b h
  rcases a with ⟨ea, sa⟩
  rcases b with ⟨eb, sb⟩
  cases sa <;> cases sb <;> simp [dartRank] at h ⊢ <;> omega

/-- The orbit relation of a permutation. -/
def SameOrbit {α : Type} (perm : Equiv.Perm α) (x y : α) : Prop :=
  ∃ n : ℕ, ((fun z => perm z)^[n]) x = y

/-- Count permutation orbits by their least-ranked elements. In this file
the rank is `dartRank`, which assigns a different rank to every dart. -/
noncomputable def orbitCount (code : RawCode)
    (perm : Equiv.Perm (Dart code)) : ℕ := by
  classical
  exact (Finset.univ.filter (fun x : Dart code =>
    ∀ y : Dart code, SameOrbit perm x y → dartRank x ≤ dartRank y)).card

/-- The two allowed moves inside a graph component. Both rotation
directions are present; edge crossing is the involution `flipDart`. -/
def Adjacent (code : RawCode) (rotation : Equiv.Perm (Dart code))
    (x y : Dart code) : Prop :=
  y = rotation x ∨ y = rotation.symm x ∨ y = flipDart x

def SameComponent (code : RawCode)
    (rotation : Equiv.Perm (Dart code)) (x y : Dart code) : Prop :=
  Relation.ReflTransGen (Adjacent code rotation) x y

/-- Count connected components containing an edge, again by the least dart.
Isolated zero-port vertices are harmless for planarity and omitted from the
Euler equation. -/
noncomputable def componentCount (code : RawCode)
    (rotation : Equiv.Perm (Dart code)) : ℕ := by
  classical
  exact (Finset.univ.filter (fun x : Dart code =>
    ∀ y : Dart code,
      SameComponent code rotation x y → dartRank x ≤ dartRank y)).card

/-- A face step crosses the edge and then advances at the next vertex. -/
def facePerm (code : RawCode)
    (rotation : Equiv.Perm (Dart code)) : Equiv.Perm (Dart code) :=
  (flipPerm code).trans rotation

/-- Number of vertices with at least one port. -/
def activeVertexCount (code : RawCode) : ℕ :=
  (code.left.filter (fun row => !row.ports.isEmpty)).length +
  (code.right.filter (fun row => !row.ports.isEmpty)).length

/-- A genus-zero rotation system, component by component. The number of
faces counts cycles of rotation after crossing an edge. For a disconnected
graph, the Euler value is `2 *` the number of edge-containing components. -/
def RawCode.IsPlane (code : RawCode) : Prop :=
  ∃ rotation : Equiv.Perm (Dart code),
    RotationMatches code rotation ∧
    (activeVertexCount code : ℤ) - (code.edgeCount : ℤ) +
        (orbitCount code (facePerm code rotation) : ℤ) =
      2 * (componentCount code rotation : ℤ)

/-- The actual input domain for a fixed palette. Proofs are erased from its
serialization; the code is checked against the fixed palette. -/
abbrev PlaneInput {d : ℕ} (P : Presentation d) :=
  { code : RawCode // code.WellFormed P.palette ∧ code.IsPlane }

/-! ## 4. Finite-alphabet encodings for exact bit complexity -/

abbrev Alphabet := Computability.Γ'

/-- A natural number in binary, as Mathlib's canonical bit list. Delimiters
in enclosing encodings make the end of each number unambiguous. -/
def encodeNat (n : ℕ) : List Alphabet :=
  (Computability.encodeNat n).map Computability.Γ'.bit

/-- A bracketed list. A comma starts each element, including the first.
Nested brackets make lists of lists unambiguous. -/
def encodeList {α : Type} (encode : α → List Alphabet)
    (xs : List α) : List Alphabet :=
  [Computability.Γ'.bra] ++
    xs.flatMap (fun x => Computability.Γ'.comma :: encode x) ++
    [Computability.Γ'.ket]

def encodePair {α β : Type} (encodeA : α → List Alphabet)
    (encodeB : β → List Alphabet) (pair : α × β) : List Alphabet :=
  [Computability.Γ'.bra] ++ encodeA pair.1 ++ [Computability.Γ'.comma] ++
    encodeB pair.2 ++ [Computability.Γ'.ket]

def encodeBool (b : Bool) : List Alphabet := [Computability.Γ'.bit b]

def encodeBits (bits : List Bool) : List Alphabet :=
  bits.map Computability.Γ'.bit

def encodeBitPair : List Bool × List Bool → List Alphabet :=
  encodePair encodeBits encodeBits

def encodeInt (z : ℤ) : List Alphabet :=
  Computability.Γ'.bit (decide (z < 0)) :: encodeNat z.natAbs

/-- Reduced numerator and positive denominator are supplied by `Rat`. -/
def encodeRat (q : ℚ) : List Alphabet :=
  encodePair encodeInt encodeNat (q.num, q.den)

def encodeValue {d : ℕ} (P : Presentation d) (x : P.K) : List Alphabet :=
  encodeList encodeRat (List.ofFn (P.coordinates x))

def encodeRow {e : ℕ} (row : Row e) : List Alphabet :=
  encodePair encodeNat
    (encodeList (fun edge : Fin e => encodeNat edge.val))
    (row.label, row.ports)

def encodeRawCode (code : RawCode) : List Alphabet :=
  [Computability.Γ'.bra] ++ encodeNat code.edgeCount ++
    [Computability.Γ'.comma] ++ encodeList encodeRow code.left ++
    [Computability.Γ'.comma] ++ encodeList encodeRow code.right ++
    [Computability.Γ'.ket]

def encodePlaneInput {d : ℕ} (P : Presentation d)
    (input : PlaneInput P) : List Alphabet :=
  encodeRawCode input.val

def encodeRecoveryInput {d : ℕ} (P : Presentation d)
    (input : List Bool × List P.K) : List Alphabet :=
  encodePair encodeBits (encodeList (encodeValue P)) input

/-! ## 5. A concrete #P model and polynomial-time oracle reduction -/

/-!
A `CountingProblem` is a standard #P presentation: on input `x`, count
accepting certificates of *exactly* `witnessLength.eval x.length` bits.
The verifier has a Mathlib TM2 polynomial-time certificate under the bit-pair
encoding above. Fixed-length certificates can represent ordinary polynomially
bounded nondeterministic computations by padding their choices.
-/
structure CountingProblem where
  witnessLength : Polynomial ℕ
  accepts : List Bool → List Bool → Bool
  verifier : Nonempty
    (Turing.TM2ComputableInPolyTime encodeBitPair encodeBool
      (fun xy : List Bool × List Bool => accepts xy.1 xy.2))

def CountingProblem.count (problem : CountingProblem)
    (input : List Bool) : ℕ :=
  ∑ witness : Fin (problem.witnessLength.eval input.length) → Bool,
    if problem.accepts input (List.ofFn witness) then 1 else 0

/-- A polynomial-time nonadaptive exact oracle reduction to the presented
planar Holant problem. The query machine writes the entire list of planar
queries. The recovery machine receives the original input and the ordered
list of exact oracle answers. The length bounds ensure that both the query
transcript and the actual response transcript have polynomial bit size. -/
structure TruthTableReduction {d : ℕ} (P : Presentation d)
    (source : List Bool → ℕ) where
  queries : List Bool → List (PlaneInput P)
  recover : List Bool × List P.K → ℕ
  queriesPolynomialTime : Nonempty
    (Turing.TM2ComputableInPolyTime encodeBits
      (encodeList (encodePlaneInput P)) queries)
  recoveryPolynomialTime : Nonempty
    (Turing.TM2ComputableInPolyTime (encodeRecoveryInput P) encodeNat recover)
  queryLengthBound : ∃ bound : Polynomial ℕ, ∀ input : List Bool,
    (encodeList (encodePlaneInput P) (queries input)).length ≤
      bound.eval (encodeBits input).length
  responseLengthBound : ∃ bound : Polynomial ℕ, ∀ input : List Bool,
    (encodeList (encodeValue P)
      ((queries input).map (fun query => holant P.palette query.val))).length ≤
      bound.eval (encodeBits input).length
  correct : ∀ input : List Bool,
    recover (input,
      (queries input).map (fun query => holant P.palette query.val)) =
      source input

/-- #P-hardness via exact polynomial-time truth-table reductions from every
counting problem in the model above. -/
def IsSharpPHard {d : ℕ} (P : Presentation d) : Prop :=
  ∀ problem : CountingProblem,
    Nonempty (TruthTableReduction P problem.count)

/-- Exact answer batches from an adaptive oracle strategy. A `none`
decision stops the trace; later unused rounds do not change it. -/
def adaptiveAnswerTrace {Query Answer : Type}
    (next : List Bool × List (List Answer) → Option (List Query))
    (oracle : Query → Answer) (input : List Bool) :
    ℕ → List (List Answer)
  | 0 => []
  | rounds + 1 =>
      let previous := adaptiveAnswerTrace next oracle input rounds
      match next (input, previous) with
      | none => previous
      | some queries => previous ++ [queries.map oracle]

/-- Encode the next-batch decision with a leading option bit. -/
def encodeOption {α : Type} (encode : α → List Alphabet) :
    Option α → List Alphabet
  | none => [Computability.Γ'.bit false]
  | some value => Computability.Γ'.bit true :: encode value

def encodeAdaptiveInput {d : ℕ} (P : Presentation d) :
    List Bool × List (List P.K) → List Alphabet :=
  encodePair encodeBits (encodeList (encodeList (encodeValue P)))

/-- A polynomial-time adaptive exact oracle reduction. The next
batch may depend on all earlier exact answers. The polynomial round
count, actual query sizes and actual response transcript are all
bounded in the original source length. -/
structure AdaptiveOracleReduction {d : ℕ} (P : Presentation d)
    (oracle : PlaneInput P → P.K) (source : List Bool → ℕ) where
  next : List Bool × List (List P.K) → Option (List (PlaneInput P))
  recover : List Bool × List (List P.K) → ℕ
  roundPolynomial : Polynomial ℕ
  nextPolynomialTime : Nonempty
    (Turing.TM2ComputableInPolyTime (encodeAdaptiveInput P)
      (encodeOption (encodeList (encodePlaneInput P))) next)
  recoveryPolynomialTime : Nonempty
    (Turing.TM2ComputableInPolyTime (encodeAdaptiveInput P)
      encodeNat recover)
  queryLengthBound : ∃ bound : Polynomial ℕ,
    ∀ (input : List Bool) (round : ℕ),
      round < roundPolynomial.eval input.length →
      (encodeOption (encodeList (encodePlaneInput P))
        (next (input, adaptiveAnswerTrace next oracle input round))).length ≤
        bound.eval input.length
  responseLengthBound : ∃ bound : Polynomial ℕ,
    ∀ (input : List Bool) (round : ℕ),
      round ≤ roundPolynomial.eval input.length →
      (encodeList (encodeList (encodeValue P))
        (adaptiveAnswerTrace next oracle input round)).length ≤
        bound.eval input.length
  correct : ∀ input : List Bool,
    recover (input,
      adaptiveAnswerTrace next oracle input
        (roundPolynomial.eval input.length)) = source input

/-- #P-hardness under polynomial-time adaptive exact oracle
reductions. A source-only truth-table reduction is also accepted as a
stronger certificate. -/
def IsTuringHard {d : ℕ} (P : Presentation d) : Prop :=
  ∀ problem : CountingProblem,
    Nonempty (TruthTableReduction P problem.count) ∨
      Nonempty (AdaptiveOracleReduction P
        (fun query => holant P.palette query.val) problem.count)

theorem IsSharpPHard.toTuringHard {d : ℕ} {P : Presentation d}
    (h : IsSharpPHard P) : IsTuringHard P := by
  intro problem
  exact Or.inl (h problem)

/-- An exact polynomial-time evaluator for every well-formed planar input.
Its output is the rational-coordinate representation in the fixed field. -/
def HasPolynomialTimeAlgorithm {d : ℕ} (P : Presentation d) : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime
    (encodePlaneInput P) (encodeValue P)
    (fun input : PlaneInput P => holant P.palette input.val))

/-! ## 6. The challenge -/

/-- Every finite algebraic palette admits a finite rational-coordinate
presentation inside `Qbar`. -/
def PresentationCoverage : Prop :=
  ∀ (d : ℕ) (palette : Palette Qbar d),
    ∃ P : Presentation d, P.denotation = palette

/-- Every finite `Qbar` palette can be presented, and under *every* such
fixed exact output representation planar bipartite Holant is #P-hard or has
an exact polynomial-time algorithm. There is no branch-selection assertion. -/
def DichotomyStatement : Prop :=
  PresentationCoverage ∧
    ∀ (d : ℕ) (P : Presentation d),
      IsTuringHard P ∨ HasPolynomialTimeAlgorithm P

/-! ## 7. Sorted, graded planar bipartite Holant -/

/-- A finite family of wire sorts, represented by a disjoint union of finite
bases. `sortOf` says which summand a basis state belongs to, and `odd` is its
parity. Empty sorts and an empty family of sorts are allowed. -/
structure Grading (d : ℕ) where
  sortCount : ℕ
  sortOf : Fin d → Fin sortCount
  odd : Fin d → Bool

/-- The one-sort grading in which all `d` states are even. -/
abbrev Grading.allEven (d : ℕ) : Grading d where
  sortCount := 1
  sortOf := fun _ => 0
  odd := fun _ => false

/-- A tensor on ordered slots, all on the same shore. The support conditions
make it a well-sorted even tensor: a coefficient vanishes if any state is of
the wrong sort or if the total parity is odd. The two shores represent the
`+` and `-` variances respectively; the ordered bases identify coefficients
of a dual slot with coefficients indexed by its primal basis. -/
structure SuperSignature (K : Type) [Zero K] {d : ℕ} (Γ : Grading d) where
  arity : ℕ
  slotSort : Fin arity → Fin Γ.sortCount
  table : (Fin arity → Fin d) → K
  sortSupported : ∀ x,
    (∃ i, Γ.sortOf (x i) ≠ slotSort i) → table x = 0
  parityEven : ∀ x,
    (Finset.univ.sum (fun i : Fin arity => if Γ.odd (x i) then 1 else 0) : ℕ) % 2 = 1 →
      table x = 0

structure SuperPalette (K : Type) [Zero K] {d : ℕ} (Γ : Grading d) where
  left : List (SuperSignature K Γ)
  right : List (SuperSignature K Γ)

def SuperSignature.erase {K : Type} [Zero K] {d : ℕ} {Γ : Grading d}
    (s : SuperSignature K Γ) : Signature K d where
  arity := s.arity
  table := s.table

def SuperPalette.erase {K : Type} [Zero K] {d : ℕ} {Γ : Grading d}
    (p : SuperPalette K Γ) : Palette K d where
  left := p.left.map SuperSignature.erase
  right := p.right.map SuperSignature.erase

def SuperSignature.map {K L : Type} [NonAssocSemiring K] [NonAssocSemiring L]
    {d : ℕ} {Γ : Grading d} (f : K →+* L)
    (s : SuperSignature K Γ) : SuperSignature L Γ where
  arity := s.arity
  slotSort := s.slotSort
  table := fun x => f (s.table x)
  sortSupported := by
    intro x hx
    rw [s.sortSupported x hx, map_zero]
  parityEven := by
    intro x hx
    rw [s.parityEven x hx, map_zero]

def SuperPalette.map {K L : Type} [NonAssocSemiring K] [NonAssocSemiring L]
    {d : ℕ} {Γ : Grading d} (f : K →+* L)
    (p : SuperPalette K Γ) : SuperPalette L Γ where
  left := p.left.map (SuperSignature.map f)
  right := p.right.map (SuperSignature.map f)

@[simp] theorem SuperPalette.erase_map {K L : Type}
    [NonAssocSemiring K] [NonAssocSemiring L] {d : ℕ} {Γ : Grading d}
    (f : K →+* L) (p : SuperPalette K Γ) :
    (p.map f).erase = p.erase.map f := by
  cases p with
  | mk left right =>
    simp [SuperPalette.map, SuperPalette.erase, Palette.map,
      SuperSignature.map, SuperSignature.erase, Signature.map, Function.comp_def]

/-- A fixed exact number-field presentation of a sorted graded palette.
`base` fixes the rational-coordinate output encoding; `erases` says its
ordinary coefficient arrays are exactly the super tensor tables. -/
structure SuperPresentation {d : ℕ} (Γ : Grading d) where
  base : Presentation d
  palette : SuperPalette base.K Γ
  erases : palette.erase = base.palette

noncomputable def SuperPresentation.denotation {d : ℕ} {Γ : Grading d}
    (P : SuperPresentation Γ) : SuperPalette Qbar Γ :=
  P.palette.map P.base.intoQbar

/-- The ordered half-edges: left (`+`) tensors first, then right (`-`)
tensors; within a shore, vertex and port list order are used. Every tensor
is even, so changing the order of whole vertices does not change the sign. -/
def orderedDarts (code : RawCode) : List (Dart code) :=
  (sidePorts code.left).map (fun edge => (edge, false)) ++
    (sidePorts code.right).map (fun edge => (edge, true))

/-- Destination order for the Koszul permutation: for each edge in numeric
order, its right (`-`) letter precedes its left (`+`) letter. -/
def pairedRank {code : RawCode} (dart : Dart code) : ℕ :=
  2 * dart.1.val + if dart.2 then 0 else 1

/-- Number of inversions involving two odd half-edge letters when moving
from `orderedDarts` to adjacent `(-,+)` pairs. On a well-formed code each
edge occurs once on each shore, so the destination ranks are distinct. -/
def oddInversionCount {d : ℕ} (Γ : Grading d) (code : RawCode)
    (assignment : Fin code.edgeCount → Fin d) : ℕ :=
  (Finset.univ.filter (fun ij : Fin (orderedDarts code).length ×
      Fin (orderedDarts code).length =>
    ij.1 < ij.2 ∧
    Γ.odd (assignment ((orderedDarts code).get ij.1).1) ∧
    Γ.odd (assignment ((orderedDarts code).get ij.2).1) ∧
    pairedRank ((orderedDarts code).get ij.1) >
      pairedRank ((orderedDarts code).get ij.2))).card

def koszulSign {K : Type} [Ring K] {d : ℕ} (Γ : Grading d)
    (code : RawCode) (assignment : Fin code.edgeCount → Fin d) : K :=
  if oddInversionCount Γ code assignment % 2 = 0 then 1 else -1

/-- A port's sort is recovered from the fixed signature label. Well-formed
rows ensure that `zip` has one entry per port. -/
def superSidePorts {K : Type} [Zero K] {d : ℕ} {Γ : Grading d} {e : ℕ}
    (side : List (SuperSignature K Γ)) (rows : List (Row e)) :
    List (Fin e × Fin Γ.sortCount) :=
  rows.flatMap fun row =>
    match side[row.label]? with
    | some s => row.ports.zip (List.ofFn s.slotSort)
    | none => []

/-- The two ends of every edge have the same sort. Incompatible planar
codes are given value zero below, yielding a total finite-alphabet input
problem. A strictly typed code is precisely one satisfying this predicate. -/
def SuperPresentation.sortCompatible {d : ℕ} {Γ : Grading d}
    (P : SuperPresentation Γ) (code : RawCode) : Prop :=
  ∀ a ∈ superSidePorts P.palette.left code.left,
    ∀ b ∈ superSidePorts P.palette.right code.right,
      a.1 = b.1 → a.2 = b.2

/-- The exact super contraction. The scalar sign is the Koszul sign of the
permutation specified above; tensor coefficients are the fixed-field tables.
Wrong-sort connections are an explicit zero case of the total input model. -/
noncomputable def superHolant {d : ℕ} {Γ : Grading d}
    (P : SuperPresentation Γ) (code : RawCode) : P.base.K := by
  classical
  exact if P.sortCompatible code then
    ∑ assignment : Fin code.edgeCount → Fin d,
      koszulSign (K := P.base.K) Γ code assignment *
      (code.left.map (rowValue P.base.palette.left assignment)).prod *
      (code.right.map (rowValue P.base.palette.right assignment)).prod
  else 0

/-- The super input uses the same concrete planar graph encoding as the
ordinary problem. Sorts live in the fixed palette, not the input; invalid
sort joins have the explicit zero value above. -/
abbrev SuperPlaneInput {d : ℕ} {Γ : Grading d}
    (P : SuperPresentation Γ) := PlaneInput P.base

structure SuperTruthTableReduction {d : ℕ} {Γ : Grading d}
    (P : SuperPresentation Γ) (source : List Bool → ℕ) where
  queries : List Bool → List (SuperPlaneInput P)
  recover : List Bool × List P.base.K → ℕ
  queriesPolynomialTime : Nonempty
    (Turing.TM2ComputableInPolyTime encodeBits
      (encodeList (encodePlaneInput P.base)) queries)
  recoveryPolynomialTime : Nonempty
    (Turing.TM2ComputableInPolyTime (encodeRecoveryInput P.base) encodeNat recover)
  queryLengthBound : ∃ bound : Polynomial ℕ, ∀ input : List Bool,
    (encodeList (encodePlaneInput P.base) (queries input)).length ≤
      bound.eval (encodeBits input).length
  responseLengthBound : ∃ bound : Polynomial ℕ, ∀ input : List Bool,
    (encodeList (encodeValue P.base)
      ((queries input).map (fun query => superHolant P query.val))).length ≤
      bound.eval (encodeBits input).length
  correct : ∀ input : List Bool,
    recover (input,
      (queries input).map (fun query => superHolant P query.val)) =
      source input

def SuperIsSharpPHard {d : ℕ} {Γ : Grading d}
    (P : SuperPresentation Γ) : Prop :=
  ∀ problem : CountingProblem,
    Nonempty (SuperTruthTableReduction P problem.count)

/-- Adaptive hardness for the sorted graded value oracle. -/
def SuperIsTuringHard {d : ℕ} {Γ : Grading d}
    (P : SuperPresentation Γ) : Prop :=
  ∀ problem : CountingProblem,
    Nonempty (SuperTruthTableReduction P problem.count) ∨
      Nonempty (AdaptiveOracleReduction P.base
        (fun query => superHolant P query.val) problem.count)

theorem SuperIsSharpPHard.toTuringHard {d : ℕ} {Γ : Grading d}
    {P : SuperPresentation Γ}
    (h : SuperIsSharpPHard P) : SuperIsTuringHard P := by
  intro problem
  exact Or.inl (h problem)

def SuperHasPolynomialTimeAlgorithm {d : ℕ} {Γ : Grading d}
    (P : SuperPresentation Γ) : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime
    (encodePlaneInput P.base) (encodeValue P.base)
    (fun input : SuperPlaneInput P => superHolant P input.val))

/-- Every sorted even palette over `Qbar` has a fixed exact presentation. -/
def SuperPresentationCoverage : Prop :=
  ∀ (d : ℕ) (Γ : Grading d) (palette : SuperPalette Qbar Γ),
    ∃ P : SuperPresentation Γ, P.denotation = palette

/-- The graded dichotomy. This is the complexity alternative only; explicit
certificate recognition is a strictly stronger, separately stated target.
Every representation uses fixed rational coordinates for exact outputs. -/
def SuperDichotomyStatement : Prop :=
  SuperPresentationCoverage ∧
    ∀ (d : ℕ) (Γ : Grading d) (P : SuperPresentation Γ),
      SuperIsTuringHard P ∨ SuperHasPolynomialTimeAlgorithm P

/-! ## 8. The all-even specialization -/

def SuperSignature.allEven {K : Type} [Zero K] {d : ℕ}
    (s : Signature K d) : SuperSignature K (Grading.allEven d) where
  arity := s.arity
  slotSort := fun _ => 0
  table := s.table
  sortSupported := by
    intro x hx
    obtain ⟨i, hi⟩ := hx
    exact False.elim (hi (Subsingleton.elim _ _))
  parityEven := by
    intro x hx
    simp at hx

def SuperPalette.allEven {K : Type} [Zero K] {d : ℕ}
    (p : Palette K d) : SuperPalette K (Grading.allEven d) where
  left := p.left.map SuperSignature.allEven
  right := p.right.map SuperSignature.allEven

@[simp] theorem SuperSignature.erase_allEven {K : Type} [Zero K] {d : ℕ}
    (s : Signature K d) : (SuperSignature.allEven s).erase = s := rfl

@[simp] theorem SuperPalette.erase_allEven {K : Type} [Zero K] {d : ℕ}
    (p : Palette K d) : (SuperPalette.allEven p).erase = p := by
  cases p with
  | mk left right =>
    simp [SuperPalette.allEven, SuperPalette.erase, Function.comp_def]

theorem superCoverage_implies_ordinary
    (h : SuperPresentationCoverage) : PresentationCoverage := by
  intro d palette
  obtain ⟨P, hP⟩ := h d (Grading.allEven d) (SuperPalette.allEven palette)
  refine ⟨P.base, ?_⟩
  calc
    P.base.denotation = P.base.palette.map P.base.intoQbar := rfl
    _ = P.palette.erase.map P.base.intoQbar := by rw [P.erases]
    _ = (P.palette.map P.base.intoQbar).erase := by
      rw [SuperPalette.erase_map]
    _ = (SuperPalette.allEven palette).erase := congrArg SuperPalette.erase hP
    _ = palette := SuperPalette.erase_allEven palette

abbrev SuperPresentation.allEven {d : ℕ} (P : Presentation d) :
    SuperPresentation (Grading.allEven d) where
  base := P
  palette := SuperPalette.allEven P.palette
  erases := SuperPalette.erase_allEven P.palette

@[simp] theorem SuperPresentation.allEven_sortCompatible {d : ℕ}
    (P : Presentation d) (code : RawCode) :
    (SuperPresentation.allEven P).sortCompatible code := by
  intro a ha b hb hab
  exact Subsingleton.elim _ _

@[simp] theorem oddInversionCount_allEven {d : ℕ} (code : RawCode)
    (assignment : Fin code.edgeCount → Fin d) :
    oddInversionCount (Grading.allEven d) code assignment = 0 := by
  simp [oddInversionCount]

@[simp] theorem koszulSign_allEven {K : Type} [Ring K] {d : ℕ}
    (code : RawCode) (assignment : Fin code.edgeCount → Fin d) :
    koszulSign (K := K) (Grading.allEven d) code assignment = 1 := by
  simp [koszulSign]

@[simp] theorem superHolant_allEven {d : ℕ}
    (P : Presentation d) (code : RawCode) :
    superHolant (SuperPresentation.allEven P) code = holant P.palette code := by
  unfold superHolant
  rw [ite_eq_left (SuperPresentation.allEven_sortCompatible P code)]
  simp only [koszulSign_allEven, one_mul]
  rfl

theorem superFP_allEven_implies_ordinary {d : ℕ} (P : Presentation d)
    (h : SuperHasPolynomialTimeAlgorithm (SuperPresentation.allEven P)) :
    HasPolynomialTimeAlgorithm P := by
  have heval :
      (fun input : PlaneInput P =>
        superHolant (SuperPresentation.allEven P) input.val) =
      (fun input : PlaneInput P => holant P.palette input.val) := by
    funext input
    exact superHolant_allEven P input.val
  simpa only [SuperHasPolynomialTimeAlgorithm, HasPolynomialTimeAlgorithm,
    heval] using h

theorem ordinaryFP_implies_superFP_allEven {d : ℕ} (P : Presentation d)
    (h : HasPolynomialTimeAlgorithm P) :
    SuperHasPolynomialTimeAlgorithm (SuperPresentation.allEven P) := by
  have heval :
      (fun input : PlaneInput P =>
        superHolant (SuperPresentation.allEven P) input.val) =
      (fun input : PlaneInput P => holant P.palette input.val) := by
    funext input
    exact superHolant_allEven P input.val
  simpa only [SuperHasPolynomialTimeAlgorithm, HasPolynomialTimeAlgorithm,
    heval] using h

theorem allEvenFP_iff {d : ℕ} (P : Presentation d) :
    SuperHasPolynomialTimeAlgorithm (SuperPresentation.allEven P) ↔
      HasPolynomialTimeAlgorithm P :=
  ⟨superFP_allEven_implies_ordinary P, ordinaryFP_implies_superFP_allEven P⟩

theorem superHard_allEven_implies_ordinary {d : ℕ} (P : Presentation d)
    (h : SuperIsSharpPHard (SuperPresentation.allEven P)) :
    IsSharpPHard P := by
  intro problem
  obtain ⟨reduction⟩ := h problem
  refine ⟨{ queries := reduction.queries
            recover := reduction.recover
            queriesPolynomialTime := reduction.queriesPolynomialTime
            recoveryPolynomialTime := reduction.recoveryPolynomialTime
            queryLengthBound := reduction.queryLengthBound
            responseLengthBound := ?_
            correct := ?_ }⟩
  · rcases reduction.responseLengthBound with ⟨bound, hbound⟩
    refine ⟨bound, ?_⟩
    intro input
    simpa only [superHolant_allEven] using hbound input
  · intro input
    simpa only [superHolant_allEven] using reduction.correct input

theorem ordinaryHard_implies_superHard_allEven {d : ℕ} (P : Presentation d)
    (h : IsSharpPHard P) :
    SuperIsSharpPHard (SuperPresentation.allEven P) := by
  intro problem
  obtain ⟨reduction⟩ := h problem
  refine ⟨{ queries := reduction.queries
            recover := reduction.recover
            queriesPolynomialTime := reduction.queriesPolynomialTime
            recoveryPolynomialTime := reduction.recoveryPolynomialTime
            queryLengthBound := reduction.queryLengthBound
            responseLengthBound := ?_
            correct := ?_ }⟩
  · rcases reduction.responseLengthBound with ⟨bound, hbound⟩
    refine ⟨bound, ?_⟩
    intro input
    simpa only [superHolant_allEven] using hbound input
  · intro input
    simpa only [superHolant_allEven] using reduction.correct input

theorem allEvenHard_iff {d : ℕ} (P : Presentation d) :
    SuperIsSharpPHard (SuperPresentation.allEven P) ↔ IsSharpPHard P :=
  ⟨superHard_allEven_implies_ordinary P,
    ordinaryHard_implies_superHard_allEven P⟩

theorem superTuringHard_allEven_implies_ordinary {d : ℕ}
    (P : Presentation d)
    (h : SuperIsTuringHard (SuperPresentation.allEven P)) :
    IsTuringHard P := by
  intro problem
  rcases h problem with hstatic | hadaptive
  · obtain ⟨reduction⟩ := hstatic
    left
    refine ⟨{ queries := reduction.queries
              recover := reduction.recover
              queriesPolynomialTime := reduction.queriesPolynomialTime
              recoveryPolynomialTime := reduction.recoveryPolynomialTime
              queryLengthBound := reduction.queryLengthBound
              responseLengthBound := ?_
              correct := ?_ }⟩
    · rcases reduction.responseLengthBound with ⟨bound, hbound⟩
      refine ⟨bound, ?_⟩
      intro input
      simpa only [superHolant_allEven] using hbound input
    · intro input
      simpa only [superHolant_allEven] using reduction.correct input
  · have heval :
        (fun query : PlaneInput P =>
          superHolant (SuperPresentation.allEven P) query.val) =
        (fun query : PlaneInput P => holant P.palette query.val) := by
      funext query
      exact superHolant_allEven P query.val
    right
    simpa only [heval] using hadaptive

theorem ordinaryTuringHard_implies_superTuringHard_allEven {d : ℕ}
    (P : Presentation d) (h : IsTuringHard P) :
    SuperIsTuringHard (SuperPresentation.allEven P) := by
  intro problem
  rcases h problem with hstatic | hadaptive
  · obtain ⟨reduction⟩ := hstatic
    left
    refine ⟨{ queries := reduction.queries
              recover := reduction.recover
              queriesPolynomialTime := reduction.queriesPolynomialTime
              recoveryPolynomialTime := reduction.recoveryPolynomialTime
              queryLengthBound := reduction.queryLengthBound
              responseLengthBound := ?_
              correct := ?_ }⟩
    · rcases reduction.responseLengthBound with ⟨bound, hbound⟩
      refine ⟨bound, ?_⟩
      intro input
      simpa only [superHolant_allEven] using hbound input
    · intro input
      simpa only [superHolant_allEven] using reduction.correct input
  · have heval :
        (fun query : PlaneInput P =>
          superHolant (SuperPresentation.allEven P) query.val) =
        (fun query : PlaneInput P => holant P.palette query.val) := by
      funext query
      exact superHolant_allEven P query.val
    right
    simpa only [heval] using hadaptive

theorem allEvenTuringHard_iff {d : ℕ} (P : Presentation d) :
    SuperIsTuringHard (SuperPresentation.allEven P) ↔ IsTuringHard P :=
  ⟨superTuringHard_allEven_implies_ordinary P,
    ordinaryTuringHard_implies_superTuringHard_allEven P⟩

/-- The graded dichotomy proves the earlier all-even dichotomy by taking
one sort and no odd basis states. No branch selector is used. -/
theorem superDichotomy_implies_dichotomy
    (h : SuperDichotomyStatement) : DichotomyStatement := by
  refine ⟨superCoverage_implies_ordinary h.1, ?_⟩
  intro d P
  rcases h.2 d (Grading.allEven d) (SuperPresentation.allEven P) with hh | hf
  · exact Or.inl (superTuringHard_allEven_implies_ordinary P hh)
  · exact Or.inr (superFP_allEven_implies_ordinary P hf)

end Undec.Core.Holant.Statement
