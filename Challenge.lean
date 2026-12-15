module

public import Mathlib

@[expose] public section

/-!
# The certification challenge

Theorem A constructs switch families for bipartite planar Holant on two
values, planar Holant on three, and planar #CSP on five. An undecidable word
problem distinguishes polynomial-time cases from `#P`-hard ones. Theorem B
gives four recognition results. Theorem C determines the group alphabet
thresholds. Theorem D closes every nonzero planar #CSP tensor on at most four
values with nonzero value. Theorem 8.10 gives reflection-closed families
with linearly bounded switch arity.

Sections 1–11 define the terms using Mathlib. Section 12 states the eighteen
benchmarks. Run `lake comparator` to check the proofs in `Solution.lean`
against the statements and the permitted axioms.
-/

namespace Undec

/-! ## 1. Tensors and signature sets

A signature set has a constraint side and a structural side. The structural
side is a finite list of tensors, to which the equalities of all arities may
be added. Exact values live in a number field with fixed rational
coordinates. -/

/-- The field of algebraic numbers. -/
abbrev Qbar := AlgebraicClosure ℚ

/-- A tensor of arity `arity` on a domain of `d` values. The arguments of
`table` are the values on its legs, in their cyclic order. -/
structure Signature (K : Type) (d : ℕ) where
  /-- The number of legs. -/
  arity : ℕ
  /-- The entries. -/
  table : (Fin arity → Fin d) → K

/-- The equality of arity `k`: `1` where all arguments coincide. -/
def equality (K : Type) [Zero K] [One K] (d k : ℕ) : Signature K d where
  arity := k
  table := fun x => if ∀ i j, x i = x j then 1 else 0

/-- A signature set `(left | right)`: the constraint side, and the
structural side, which consists of the listed tensors and, when `equalities`
holds, of the equalities of all positive arities. -/
structure Palette (K : Type) (d : ℕ) where
  /-- The constraint tensors. -/
  left : List (Signature K d)
  /-- The listed structural tensors. -/
  right : List (Signature K d)
  /-- Whether every equality is a structural tensor. -/
  equalities : Bool

/-- Transport of a tensor along a ring homomorphism. -/
def Signature.map {K L : Type} [NonAssocSemiring K] [NonAssocSemiring L]
    {d : ℕ} (f : K →+* L) (s : Signature K d) : Signature L d where
  arity := s.arity
  table := fun x => f (s.table x)

/-- Transport of a signature set along a ring homomorphism. -/
def Palette.map {K L : Type} [NonAssocSemiring K] [NonAssocSemiring L]
    {d : ℕ} (f : K →+* L) (p : Palette K d) : Palette L d where
  left := p.left.map (Signature.map f)
  right := p.right.map (Signature.map f)
  equalities := p.equalities

/-- An exact presentation of a signature set: a number field `K` containing
its entries, a rational basis that fixes the encoding of values, and an
embedding that identifies them with algebraic numbers. -/
structure Presentation (d : ℕ) where
  /-- The field of the entries. -/
  K : Type
  /-- It is a field. -/
  [field : Field K]
  /-- It is an algebra over the rationals. -/
  [algebra : Algebra ℚ K]
  /-- Its dimension over the rationals. -/
  dimension : ℕ
  /-- Rational coordinates. -/
  coordinates : K ≃ₗ[ℚ] (Fin dimension → ℚ)
  /-- The embedding in the algebraic numbers. -/
  intoQbar : K →+* Qbar
  /-- The signature set, with entries in `K`. -/
  palette : Palette K d

attribute [instance] Presentation.field Presentation.algebra

/-- The signature set over the algebraic numbers that is presented. -/
noncomputable def Presentation.denotation {d : ℕ} (P : Presentation d) :
    Palette Qbar d :=
  P.palette.map P.intoQbar

/-! ## 2. Networks and their values

A code lists the vertices of the two sides with the edges at their legs. Its
dangling edges are the legs of a gadget; a code without them is a closed
network. -/

/-- A vertex: the label of its tensor and the edge at each leg. -/
structure Row (edgeCount : ℕ) where
  /-- The position of the tensor in its side of the signature set; on the
  structural side, the position after the last listed tensor is an equality. -/
  label : ℕ
  /-- The edges at the legs, in anticlockwise order. -/
  ports : List (Fin edgeCount)

/-- A bipartite multigraph code with dangling edges. The entry `(e, true)`
of `legs` says that the edge `e` hangs from a constraint vertex, its
structural end being on the boundary; `(e, false)` that it hangs from a
structural vertex. The legs are listed anticlockwise around the boundary. -/
structure Code where
  /-- The number of edges. -/
  edgeCount : ℕ
  /-- The constraint vertices. -/
  left : List (Row edgeCount)
  /-- The structural vertices. -/
  right : List (Row edgeCount)
  /-- The ends of edges that lie on the boundary. -/
  legs : List (Fin edgeCount × Bool)

/-- All edge occurrences on one side. -/
def sidePorts {e : ℕ} (rows : List (Row e)) : List (Fin e) :=
  rows.flatMap Row.ports

/-- The label names a listed tensor whose arity is the number of legs. -/
def Row.Valid {K : Type} {d e : ℕ} (side : List (Signature K d))
    (row : Row e) : Prop :=
  ∃ h : row.label < side.length,
    row.ports.length = (side.get ⟨row.label, h⟩).arity

/-- A structural vertex carries a listed tensor or, where equalities are
present, an equality of positive arity. -/
def Row.ValidStructural {K : Type} {d e : ℕ} (p : Palette K d)
    (row : Row e) : Prop :=
  row.Valid p.right ∨
    (p.equalities = true ∧ row.label = p.right.length ∧ row.ports ≠ [])

/-- Every vertex is valid, and every edge has exactly one end on each side,
at a vertex or on the boundary, and at most one end on the boundary. -/
def Code.WellFormed {K : Type} {d : ℕ} (p : Palette K d) (c : Code) : Prop :=
  (∀ row ∈ c.left, row.Valid p.left) ∧
  (∀ row ∈ c.right, row.ValidStructural p) ∧
  ∀ e : Fin c.edgeCount,
    (sidePorts c.left).count e + c.legs.count (e, false) = 1 ∧
    (sidePorts c.right).count e + c.legs.count (e, true) = 1 ∧
    c.legs.count (e, false) + c.legs.count (e, true) ≤ 1

/-- The entry of a listed tensor at a vertex, for a state of the edges. A
malformed vertex has the value zero. -/
def rowValue {K : Type} [Zero K] {d e : ℕ} (side : List (Signature K d))
    (state : Fin e → Fin d) (row : Row e) : K :=
  if hlabel : row.label < side.length then
    let sig := side.get ⟨row.label, hlabel⟩
    if harity : row.ports.length = sig.arity then
      sig.table (fun i => state
        (row.ports.get ⟨i.val, by simp [harity, i.isLt]⟩))
    else 0
  else 0

/-- The entry at a structural vertex: an equality where the label says so,
a listed tensor otherwise. -/
def structuralValue {K : Type} [Zero K] [One K] {d e : ℕ} (p : Palette K d)
    (state : Fin e → Fin d) (row : Row e) : K :=
  if p.equalities = true ∧ row.label = p.right.length then
    if ∀ a ∈ row.ports, ∀ b ∈ row.ports, state a = state b then 1 else 0
  else rowValue p.right state row

/-- The product of the entries of all vertices at a state of the edges. -/
def Code.weight {K : Type} [CommSemiring K] {d : ℕ} (p : Palette K d)
    (c : Code) (state : Fin c.edgeCount → Fin d) : K :=
  (c.left.map (rowValue p.left state)).prod *
    (c.right.map (structuralValue p state)).prod

/-- The value of a closed network: the sum of the weights of all states. -/
def holant {K : Type} [CommSemiring K] {d : ℕ} (p : Palette K d)
    (c : Code) : K :=
  ∑ state : Fin c.edgeCount → Fin d, c.weight p state

/-- The value of a gadget, a tensor on its legs: the sum of the weights of
the states that take the given values on the dangling edges. -/
def gadgetValue {K : Type} [CommSemiring K] {d : ℕ} (p : Palette K d)
    (c : Code) (x : Fin c.legs.length → Fin d) : K :=
  ∑ state : Fin c.edgeCount → Fin d,
    if ∀ i, state (c.legs.get i).1 = x i then c.weight p state else 0

/-! ## 3. Planarity

A code is plane when the cyclic orders at its vertices, and the reverse of
the order of its legs at one further vertex outside the boundary, form a
rotation system of genus zero. A reflected placement is represented by a
label for the reversed tensor in the palette. -/

/-- A dart is an end of an edge: `false` at the constraint side, `true` at
the structural side. -/
abbrev Dart (c : Code) := Fin c.edgeCount × Bool

/-- The other end of the same edge. -/
def flipPerm (c : Code) : Equiv.Perm (Dart c) :=
  Equiv.prodCongr (Equiv.refl _) Equiv.boolNot

/-- The cyclic successor of a position in a list. -/
def cyclicNext {α : Type} (l : List α) (i : Fin l.length) : α :=
  l.get ⟨(i.val + 1) % l.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- The permutation turns the darts at every vertex in the order of its
legs, and the darts on the boundary against the order of `legs`. -/
def RotationMatches (c : Code) (rotation : Equiv.Perm (Dart c)) : Prop :=
  (∀ row ∈ c.left, ∀ i : Fin row.ports.length,
    rotation (row.ports.get i, false) = (cyclicNext row.ports i, false)) ∧
  (∀ row ∈ c.right, ∀ i : Fin row.ports.length,
    rotation (row.ports.get i, true) = (cyclicNext row.ports i, true)) ∧
  ∀ i : Fin c.legs.length, rotation (cyclicNext c.legs i) = c.legs.get i

/-- The number of orbits of the group generated by a set of permutations. -/
noncomputable def orbitCount {α : Type} (S : Set (Equiv.Perm α)) : ℕ :=
  Nat.card (MulAction.orbitRel.Quotient (Subgroup.closure S) α)

/-- The vertices that meet an edge, the outer vertex of a gadget included. -/
def Code.vertexCount (c : Code) : ℕ :=
  (c.left.filter fun row => !row.ports.isEmpty).length +
    (c.right.filter fun row => !row.ports.isEmpty).length +
    if c.legs.isEmpty then 0 else 1

/-- A rotation system of genus zero, component by component: vertices minus
edges plus faces is twice the number of components that contain an edge. A
face step crosses an edge and then turns at the vertex reached. -/
def Code.IsPlane (c : Code) : Prop :=
  ∃ rotation : Equiv.Perm (Dart c), RotationMatches c rotation ∧
    (c.vertexCount : ℤ) - c.edgeCount +
        orbitCount {(flipPerm c).trans rotation} =
      2 * orbitCount {rotation, flipPerm c}

/-- A network: a closed, well-formed, plane code. -/
def Code.IsNetwork {K : Type} {d : ℕ} (p : Palette K d) (c : Code) : Prop :=
  c.legs = [] ∧ c.WellFormed p ∧ c.IsPlane

/-- The inputs of the problem of a presented signature set. -/
abbrev PlaneInput {d : ℕ} (P : Presentation d) :=
  { c : Code // c.IsNetwork P.palette }

/-! ## 4. Encodings

Inputs and outputs are words over a finite alphabet: numbers in binary,
lists in brackets, values by their rational coordinates. -/

/-- The alphabet of all encodings. -/
abbrev Alphabet := Computability.Γ'

/-- A natural number in binary. -/
def encodeNat (n : ℕ) : List Alphabet :=
  (Computability.encodeNat n).map Computability.Γ'.bit

/-- A bracketed list; a comma precedes each element. -/
def encodeList {α : Type} (encode : α → List Alphabet) (xs : List α) :
    List Alphabet :=
  [Computability.Γ'.bra] ++
    xs.flatMap (fun x => Computability.Γ'.comma :: encode x) ++
    [Computability.Γ'.ket]

/-- A bracketed pair. -/
def encodePair {α β : Type} (encodeA : α → List Alphabet)
    (encodeB : β → List Alphabet) (pair : α × β) : List Alphabet :=
  [Computability.Γ'.bra] ++ encodeA pair.1 ++ [Computability.Γ'.comma] ++
    encodeB pair.2 ++ [Computability.Γ'.ket]

/-- A truth value. -/
def encodeBool (b : Bool) : List Alphabet := [Computability.Γ'.bit b]

/-- A string of bits. -/
def encodeBits (bits : List Bool) : List Alphabet :=
  bits.map Computability.Γ'.bit

/-- A pair of strings of bits. -/
def encodeBitPair : List Bool × List Bool → List Alphabet :=
  encodePair encodeBits encodeBits

/-- An integer: its sign, then its absolute value. -/
def encodeInt (z : ℤ) : List Alphabet :=
  Computability.Γ'.bit (decide (z < 0)) :: encodeNat z.natAbs

/-- A rational number in lowest terms. -/
def encodeRat (q : ℚ) : List Alphabet :=
  encodePair encodeInt encodeNat (q.num, q.den)

/-- An element of the field of a presentation, by its coordinates. -/
def encodeValue {d : ℕ} (P : Presentation d) (x : P.K) : List Alphabet :=
  encodeList encodeRat (List.ofFn (P.coordinates x))

/-- A vertex. -/
def encodeRow {e : ℕ} (row : Row e) : List Alphabet :=
  encodePair encodeNat (encodeList (fun edge : Fin e => encodeNat edge.val))
    (row.label, row.ports)

/-- A closed code: the number of edges and the two lists of vertices. -/
def encodeCode (c : Code) : List Alphabet :=
  [Computability.Γ'.bra] ++ encodeNat c.edgeCount ++
    [Computability.Γ'.comma] ++ encodeList encodeRow c.left ++
    [Computability.Γ'.comma] ++ encodeList encodeRow c.right ++
    [Computability.Γ'.ket]

/-- A network, as input. -/
def encodePlaneInput {d : ℕ} (P : Presentation d) (input : PlaneInput P) :
    List Alphabet :=
  encodeCode input.val

/-- An input of a recovery machine: the source word and the answers. -/
def encodeRecoveryInput {d : ℕ} (P : Presentation d)
    (input : List Bool × List P.K) : List Alphabet :=
  encodePair encodeBits (encodeList (encodeValue P)) input

/-- An optional value, with a leading bit. -/
def encodeOption {α : Type} (encode : α → List Alphabet) :
    Option α → List Alphabet
  | none => [Computability.Γ'.bit false]
  | some value => Computability.Γ'.bit true :: encode value

/-- An input of an adaptive machine: the source word and the answers of all
earlier rounds. -/
def encodeAdaptiveInput {d : ℕ} (P : Presentation d) :
    List Bool × List (List P.K) → List Alphabet :=
  encodePair encodeBits (encodeList (encodeList (encodeValue P)))

/-! ## 5. Counting problems, reductions and algorithms

`#P` is presented by polynomial-time verifiers. A problem is `#P`-hard when
every `#P` function reduces to it in polynomial time with an oracle for
exact values; the queries may all be written in advance or may depend on
earlier answers. -/

/-- A `#P` function: on input `x`, the number of certificates of exactly
`witnessLength.eval x.length` bits that a polynomial-time verifier accepts. -/
structure CountingProblem where
  /-- The length of a certificate. -/
  witnessLength : Polynomial ℕ
  /-- The verifier. -/
  accepts : List Bool → List Bool → Bool
  /-- The verifier runs in polynomial time. -/
  verifier : Nonempty (Turing.TM2ComputableInPolyTime encodeBitPair encodeBool
    (fun xy : List Bool × List Bool => accepts xy.1 xy.2))

/-- The number of accepted certificates. -/
def CountingProblem.count (problem : CountingProblem) (input : List Bool) : ℕ :=
  ∑ witness : Fin (problem.witnessLength.eval input.length) → Bool,
    if problem.accepts input (List.ofFn witness) then 1 else 0

/-- `FP = #P`: every `#P` function is computable in polynomial time. -/
def FPEqualsSharpP : Prop :=
  ∀ problem : CountingProblem,
    Nonempty (Turing.TM2ComputableInPolyTime encodeBits encodeNat problem.count)

/-- A polynomial-time reduction whose queries are all written before any
answer is read. Queries and answers have polynomial length. -/
structure TruthTableReduction {d : ℕ} (P : Presentation d)
    (source : List Bool → ℕ) where
  /-- The queries. -/
  queries : List Bool → List (PlaneInput P)
  /-- The source value, from the input and the answers. -/
  recover : List Bool × List P.K → ℕ
  /-- The queries are written in polynomial time. -/
  queriesPolynomialTime : Nonempty (Turing.TM2ComputableInPolyTime encodeBits
    (encodeList (encodePlaneInput P)) queries)
  /-- The recovery runs in polynomial time. -/
  recoveryPolynomialTime : Nonempty (Turing.TM2ComputableInPolyTime
    (encodeRecoveryInput P) encodeNat recover)
  /-- The queries have polynomial length. -/
  queryLengthBound : ∃ bound : Polynomial ℕ, ∀ input : List Bool,
    (encodeList (encodePlaneInput P) (queries input)).length ≤
      bound.eval (encodeBits input).length
  /-- The answers have polynomial length. -/
  responseLengthBound : ∃ bound : Polynomial ℕ, ∀ input : List Bool,
    (encodeList (encodeValue P)
      ((queries input).map fun query => holant P.palette query.val)).length ≤
      bound.eval (encodeBits input).length
  /-- The recovered value is the source value. -/
  correct : ∀ input : List Bool,
    recover (input, (queries input).map fun query => holant P.palette query.val) =
      source input

/-- The answers of the first rounds of an adaptive strategy. A `none`
decision stops the trace. -/
def adaptiveAnswerTrace {Query Answer : Type}
    (next : List Bool × List (List Answer) → Option (List Query))
    (oracle : Query → Answer) (input : List Bool) : ℕ → List (List Answer)
  | 0 => []
  | rounds + 1 =>
      let previous := adaptiveAnswerTrace next oracle input rounds
      match next (input, previous) with
      | none => previous
      | some queries => previous ++ [queries.map oracle]

/-- A polynomial-time reduction whose queries may depend on earlier answers.
The number of rounds, the queries and the answers are polynomially bounded
in the length of the input. -/
structure AdaptiveOracleReduction {d : ℕ} (P : Presentation d)
    (oracle : PlaneInput P → P.K) (source : List Bool → ℕ) where
  /-- The next batch of queries, or the decision to stop. -/
  next : List Bool × List (List P.K) → Option (List (PlaneInput P))
  /-- The source value, from the input and all answers. -/
  recover : List Bool × List (List P.K) → ℕ
  /-- The number of rounds. -/
  roundPolynomial : Polynomial ℕ
  /-- The next batch is written in polynomial time. -/
  nextPolynomialTime : Nonempty (Turing.TM2ComputableInPolyTime
    (encodeAdaptiveInput P) (encodeOption (encodeList (encodePlaneInput P))) next)
  /-- The recovery runs in polynomial time. -/
  recoveryPolynomialTime : Nonempty (Turing.TM2ComputableInPolyTime
    (encodeAdaptiveInput P) encodeNat recover)
  /-- Every batch has polynomial length. -/
  queryLengthBound : ∃ bound : Polynomial ℕ, ∀ (input : List Bool) (round : ℕ),
    round < roundPolynomial.eval input.length →
      (encodeOption (encodeList (encodePlaneInput P))
        (next (input, adaptiveAnswerTrace next oracle input round))).length ≤
        bound.eval input.length
  /-- The answers have polynomial length. -/
  responseLengthBound : ∃ bound : Polynomial ℕ, ∀ (input : List Bool) (round : ℕ),
    round ≤ roundPolynomial.eval input.length →
      (encodeList (encodeList (encodeValue P))
        (adaptiveAnswerTrace next oracle input round)).length ≤
        bound.eval input.length
  /-- The recovered value is the source value. -/
  correct : ∀ input : List Bool,
    recover (input, adaptiveAnswerTrace next oracle input
      (roundPolynomial.eval input.length)) = source input

/-- `#P`-hardness of the problem of a presented signature set under
polynomial-time Turing reductions: every `#P` function has a reduction of
one of the two kinds. -/
def IsTuringHard {d : ℕ} (P : Presentation d) : Prop :=
  ∀ problem : CountingProblem,
    Nonempty (TruthTableReduction P problem.count) ∨
      Nonempty (AdaptiveOracleReduction P
        (fun query => holant P.palette query.val) problem.count)

/-- The problem of a presented signature set is computable in polynomial
time: a machine computes the exact value of every network. -/
def HasPolynomialTimeAlgorithm {d : ℕ} (P : Presentation d) : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime (encodePlaneInput P) (encodeValue P)
    (fun input : PlaneInput P => holant P.palette input.val))

/-! ## 6. Properties of a signature set

The properties below are those of a signature set over the algebraic
numbers. The two complexity properties are asserted for every exact
presentation, and one presentation is required to exist. -/

variable {d : ℕ}

/-- The signature set has an exact presentation. -/
def Palette.Presented (S : Palette Qbar d) : Prop :=
  ∃ P : Presentation d, P.denotation = S

/-- The problem of the signature set is computable in polynomial time. -/
def Palette.PolynomialTime (S : Palette Qbar d) : Prop :=
  S.Presented ∧
    ∀ P : Presentation d, P.denotation = S → HasPolynomialTimeAlgorithm P

/-- The problem of the signature set is `#P`-hard, under polynomial-time
Turing reductions. -/
def Palette.SharpPHard (S : Palette Qbar d) : Prop :=
  S.Presented ∧ ∀ P : Presentation d, P.denotation = S → IsTuringHard P

/-- The code contains a copy of the constraint tensor at position `i`. -/
def Code.Contains (c : Code) (i : ℕ) : Prop :=
  ∃ row ∈ c.left, row.label = i

/-- The constraint tensor at position `i` vanishes: every closed network
that contains a copy of it has value zero. -/
def Palette.Vanishes (S : Palette Qbar d) (i : ℕ) : Prop :=
  ∀ c : Code, c.IsNetwork S → c.Contains i → holant S c = 0

/-- Finite type: for every `n ≥ 1`, finitely many tensors of arity `n`
contain, up to scalar multiples, the values of all gadgets with `n` legs. -/
def Palette.FiniteType (S : Palette Qbar d) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ T : Set ((Fin n → Fin d) → Qbar), T.Finite ∧
    ∀ (c : Code) (h : c.legs.length = n), c.WellFormed S → c.IsPlane →
      ∃ t ∈ T, ∃ γ : Qbar, ∀ x : Fin n → Fin d,
        gadgetValue S c (fun i => x (i.cast h)) = γ * t x

/-- Two signature sets with matching labels and arities take the same value
on every closed network. -/
def Palette.Indistinguishable (S T : Palette Qbar d) : Prop :=
  S.left.map Signature.arity = T.left.map Signature.arity ∧
  S.right.map Signature.arity = T.right.map Signature.arity ∧
  S.equalities = T.equalities ∧
  ∀ c : Code, c.IsNetwork S → holant S c = holant T c

/-! ## 7. Groups, codes and settings

A word is a list of generators and inverses. A setting fixes a framework, a
domain and a finite list of permitted entries; a tensor is then coded by its
arity, which is positive, and the positions of its entries in that list. The
lists of the three settings begin with zero, so a table that stops early is
completed by zeros. -/

/-- A word in `n` generators: `(i, true)` is the generator `i`, and
`(i, false)` its inverse. -/
abbrev Word (n : ℕ) := List (Fin n × Bool)

/-- The word is trivial in the group presented by the given relators. -/
def IsTrivialWord {n : ℕ} (relators : List (Word n)) (w : Word n) : Prop :=
  PresentedGroup.mk {r | ∃ v ∈ relators, FreeGroup.mk v = r} (FreeGroup.mk w) = 1

/-- The three ways of wiring a network. -/
inductive Framework
  /-- Bipartite planar Holant: any finite structural side. -/
  | bipartite
  /-- Planar Holant: the structural side is the binary equality. -/
  | holant
  /-- Planar #CSP: the structural side is the equalities of all arities. -/
  | csp

/-- A coded tensor: its arity, which is positive, and its table, which gives
for each entry its position in the list of permitted entries. The entry at
`x` stands at position `∑ᵢ xᵢ · dⁱ` of the table; beyond the table the
position is `0`. -/
abbrev TensorCode := ℕ+ × List ℕ

/-- A coded signature set: the constraint side and the structural side.
The second is read in the bipartite framework only. -/
abbrev SetCode := List TensorCode × List TensorCode

/-- A framework, a domain size and the permitted entries. -/
structure Setting where
  /-- The framework. -/
  framework : Framework
  /-- The size of the domain. -/
  domain : ℕ
  /-- The permitted entries; a position beyond the list stands for zero. -/
  entries : List Qbar

/-- The tensor of a code. -/
noncomputable def Setting.tensor (s : Setting) (t : TensorCode) :
    Signature Qbar s.domain where
  arity := t.1
  table := fun x => s.entries.getD (t.2.getD (finFunctionFinEquiv x).val 0) 0

/-- Every coded tensor has positive arity. -/
theorem Setting.tensor_arity_pos (s : Setting) (t : TensorCode) :
    0 < (s.tensor t).arity :=
  t.1.pos

/-- Every entry of a coded tensor is zero or a permitted entry. -/
theorem Setting.tensor_table_mem (s : Setting) (t : TensorCode)
    (x : Fin t.1 → Fin s.domain) :
    (s.tensor t).table x = 0 ∨ (s.tensor t).table x ∈ s.entries := by
  simp only [Setting.tensor]
  rcases lt_or_ge (t.2.getD (finFunctionFinEquiv x).val 0) s.entries.length
    with h | h
  · exact Or.inr (by rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h)
  · exact Or.inl (List.getD_eq_default _ _ h)

/-- The signature set of a code. -/
noncomputable def Setting.palette (s : Setting) (c : SetCode) :
    Palette Qbar s.domain :=
  match s.framework with
  | .bipartite => ⟨c.1.map s.tensor, c.2.map s.tensor, false⟩
  | .holant => ⟨c.1.map s.tensor, [equality Qbar s.domain 2], false⟩
  | .csp => ⟨c.1.map s.tensor, [], true⟩

/-- Bipartite planar Holant on two values, with entries in `{0, 1}`. -/
noncomputable def bipartiteSetting : Setting := ⟨.bipartite, 2, [0, 1]⟩

/-- Planar Holant on three values, with entries in `{0, 1}`. -/
noncomputable def holantSetting : Setting := ⟨.holant, 3, [0, 1]⟩

/-- Planar #CSP on five values, with entries in `{0, ±1, ±ω, ±ω²}`. -/
noncomputable def cspSetting (ω : Qbar) : Setting :=
  ⟨.csp, 5, [0, 1, -1, ω, -ω, ω ^ 2, -ω ^ 2]⟩

/-- Reflection-closed planar Holant on three values, with entries in `{0, ±1, ±i}`. -/
noncomputable def reflectionHolantSetting (i : Qbar) : Setting :=
  ⟨.holant, 3, [0, 1, -1, i, -i]⟩

/-! ## 8. Switch families and the statements of Theorems A and B

Theorem 5.5 uses families that compute a signature set and a designated
constraint label. Theorem A uses the concrete families that place a switch
at the front of a fixed background. -/

/-- The signature set of a family at a switch: the coded set in which the
switch precedes the constraint tensors of the background. -/
noncomputable def Setting.family (s : Setting) (background : SetCode)
    (switch : TensorCode) : Palette Qbar s.domain :=
  s.palette (switch :: background.1, background.2)

/-- A switch family for Theorem 5.5 computes the entire signature set and
the label of its switch from a word. The two branches classify the
vanishing of that label, tractability, and finite type. -/
structure IsDesignatedSwitchFamily (s : Setting) {n : ℕ} (relators : List (Word n))
    (member : Word n → SetCode × ℕ) : Prop where
  /-- The word problem of the group is undecidable. -/
  undecidable : ¬ ComputablePred (IsTrivialWord relators)
  /-- The signature set and its switch label are computable from the word. -/
  computable : Computable member
  /-- The label designates a tensor on the constraint side. -/
  designated : ∀ w, (member w).2 < (member w).1.1.length
  /-- The easy side. -/
  easy : ∀ w, ¬ IsTrivialWord relators w →
    let S := s.palette (member w).1
    S.Vanishes (member w).2 ∧ S.PolynomialTime ∧ S.FiniteType
  /-- The hard side. -/
  hard : ∀ w, IsTrivialWord relators w →
    let S := s.palette (member w).1
    ¬ S.Vanishes (member w).2 ∧ S.SharpPHard ∧ ¬ S.FiniteType

/-- A switch family with a fixed background: a finitely presented group with
undecidable word problem and a computable map from its words to tensors. If
the word is not trivial, the switch vanishes, the problem is computable in
polynomial time and the type is finite. If the word is trivial, some closed
network containing the switch has nonzero value, the problem is `#P`-hard
and the type is infinite. -/
structure IsSwitchFamily (s : Setting) {n : ℕ} (relators : List (Word n))
    (background : SetCode) (switch : Word n → TensorCode) : Prop where
  /-- The word problem of the group is undecidable. -/
  undecidable : ¬ ComputablePred (IsTrivialWord relators)
  /-- The map from words to tensors is computable. -/
  computable : Computable switch
  /-- The easy side. -/
  easy : ∀ w, ¬ IsTrivialWord relators w →
    (s.family background (switch w)).Vanishes 0 ∧
    (s.family background (switch w)).PolynomialTime ∧
    (s.family background (switch w)).FiniteType
  /-- The hard side. -/
  hard : ∀ w, IsTrivialWord relators w →
    ¬ (s.family background (switch w)).Vanishes 0 ∧
    (s.family background (switch w)).SharpPHard ∧
    ¬ (s.family background (switch w)).FiniteType

/-- **Theorem A** in a setting: there is a switch family. Its tensors have
positive arity and their entries among those of the setting, by
`Setting.tensor_arity_pos` and `Setting.tensor_table_mem`. -/
def SwitchFamilyStatement (s : Setting) : Prop :=
  ∃ (n : ℕ) (relators : List (Word n)) (background : SetCode)
    (switch : Word n → TensorCode), IsSwitchFamily s relators background switch

/-- A predicate is `Π⁰₁`-complete: its complement is recursively enumerable,
and every predicate on the natural numbers with recursively enumerable
complement is many-one reducible to it. -/
def Pi01Complete {α : Type} [Primcodable α] (p : α → Prop) : Prop :=
  REPred (fun a => ¬ p a) ∧
    ∀ q : ℕ → Prop, REPred (fun k => ¬ q k) → ManyOneReducible q p

/-- **Theorem B (1)**: unless `FP = #P`, no algorithm decides whether the
problem of a signature set is computable in polynomial time. -/
def TractabilityUndecidableStatement (s : Setting) : Prop :=
  ¬ FPEqualsSharpP →
    ¬ ComputablePred fun c : SetCode => (s.palette c).PolynomialTime

/-- **Theorem B (2)**: no algorithm decides whether a signature set has
finite type. -/
def FiniteTypeUndecidableStatement (s : Setting) : Prop :=
  ¬ ComputablePred fun c : SetCode => (s.palette c).FiniteType

/-- **Theorem B (3)**: it is `Π⁰₁`-complete to decide whether a designated
constraint tensor of a signature set vanishes, and whether two signature
sets with matching labels and arities take the same value on every closed
network. A position beyond the constraint side designates no tensor, and the
first predicate is false there. -/
def VanishingCompleteStatement (s : Setting) : Prop :=
  Pi01Complete (fun x : SetCode × ℕ =>
    x.2 < x.1.1.length ∧ (s.palette x.1).Vanishes x.2) ∧
  Pi01Complete (fun cc : SetCode × SetCode =>
    (s.palette cc.1).Indistinguishable (s.palette cc.2))

/-- **Theorem B (4)**: for a switch family, no computable function of the
word bounds the number of vertices of the smallest closed network that
contains the switch and has nonzero value, as the word ranges over those for
which such a network exists. -/
def NoComputableBoundStatement (s : Setting) : Prop :=
  ∀ (n : ℕ) (relators : List (Word n)) (member : Word n → SetCode × ℕ),
    IsDesignatedSwitchFamily s relators member →
    ¬ ∃ bound : Word n → ℕ, Computable bound ∧
      ∀ w, let S := s.palette (member w).1
        ¬ S.Vanishes (member w).2 →
        ∃ c : Code, c.IsNetwork S ∧ c.Contains (member w).2 ∧ holant S c ≠ 0 ∧
          c.left.length + c.right.length ≤ bound w

/-- **Theorem B** in a setting. -/
def UndecidabilityStatement (s : Setting) : Prop :=
  TractabilityUndecidableStatement s ∧ FiniteTypeUndecidableStatement s ∧
    VanishingCompleteStatement s ∧ NoComputableBoundStatement s

/-! ## 9. Letterings and the statement of Theorem C

A lettering is a basis of the functions on the domain with a degree in a
group for each letter. A structural tensor is a multilinear form on
letters; it reads trivially when the inverse degrees of the letters
multiply to `1` wherever the form does not vanish. -/

/-- A lettering of the domain of `q` values in the group `Γ`. -/
structure Lettering (q : ℕ) (Γ : Type) where
  /-- The letters, functions on the domain. -/
  letter : Fin q → Fin q → Qbar
  /-- The letters are a basis. -/
  independent : LinearIndependent Qbar letter
  /-- The degree of each letter. -/
  deg : Fin q → Γ

/-- The value of a tensor, as a multilinear form, on functions. -/
noncomputable def Signature.onLetters {q : ℕ} (S : Signature Qbar q)
    (ℓ : Fin S.arity → Fin q → Qbar) : Qbar :=
  ∑ x : Fin S.arity → Fin q, S.table x * ∏ j, ℓ j (x j)

/-- The structural tensor reads trivially in the lettering. -/
def Lettering.ReadsTrivially {q : ℕ} {Γ : Type} [Group Γ] (L : Lettering q Γ)
    (S : Signature Qbar q) : Prop :=
  ∀ ι : Fin S.arity → Fin q, S.onLetters (fun j => L.letter (ι j)) ≠ 0 →
    (List.ofFn fun j => (L.deg (ι j))⁻¹).prod = 1

/-- The structural tensors of a framework read trivially in the lettering. -/
def Lettering.Grades {q : ℕ} {Γ : Type} [Group Γ] (L : Lettering q Γ) :
    Framework → Prop
  | .bipartite => True
  | .holant => L.ReadsTrivially (equality Qbar q 2)
  | .csp => ∀ k : ℕ, 1 ≤ k → L.ReadsTrivially (equality Qbar q k)

/-- The group `Γ` occurs on `q` values in a framework: it is generated by
the degrees of a lettering in which the structural tensors of the framework
read trivially. -/
def Occurs (f : Framework) (q : ℕ) (Γ : Type) [Group Γ] : Prop :=
  ∃ L : Lettering q Γ, Subgroup.closure (Set.range L.deg) = ⊤ ∧ L.Grades f

/-- The factors of a free product of `i` infinite cyclic groups and `j`
groups of order two. -/
def cyclicFactors (i j : ℕ) : Fin i ⊕ Fin j → Type :=
  Sum.elim (fun _ => Multiplicative ℤ) (fun _ => Multiplicative (ZMod 2))

/-- The factors are groups. -/
instance cyclicFactors.instGroup (i j : ℕ) :
    ∀ k, Group (cyclicFactors i j k)
  | .inl _ => inferInstanceAs (Group (Multiplicative ℤ))
  | .inr _ => inferInstanceAs (Group (Multiplicative (ZMod 2)))

/-- A group with an abelian subgroup of finite index. -/
def VirtuallyAbelian (Γ : Type) [Group Γ] : Prop :=
  ∃ H : Subgroup Γ, H.FiniteIndex ∧ ∀ a ∈ H, ∀ b ∈ H, a * b = b * a

/-- **Theorem C**, the three frameworks. Bipartite planar Holant: every
group generated by `q` elements occurs. Planar Holant: a group that occurs
is a quotient of a free product of `i` copies of `ℤ` and `j` copies of
`ℤ/2` with `2i + j ≤ q`. Planar #CSP: a group that occurs is a quotient of a
free product of finite abelian groups whose orders add up to `q`. -/
def AlphabetsStatement : Prop :=
  (∀ (q : ℕ) (Γ : Type) [Group Γ] (g : Fin q → Γ),
    Subgroup.closure (Set.range g) = ⊤ →
      ∃ L : Lettering q Γ, L.deg = g ∧ L.Grades .bipartite) ∧
  (∀ (q : ℕ) (Γ : Type) [Group Γ], Occurs .holant q Γ →
    ∃ i j : ℕ, 2 * i + j ≤ q ∧
      ∃ f : Monoid.CoprodI (cyclicFactors i j) →* Γ, Function.Surjective f) ∧
  (∀ (q : ℕ) (Γ : Type) [Group Γ], Occurs .csp q Γ →
    ∃ (m : ℕ) (A : Fin m → Type) (_ : ∀ k, CommGroup (A k))
      (_ : ∀ k, Finite (A k)), ∑ k, Nat.card (A k) = q ∧
      ∃ f : Monoid.CoprodI A →* Γ, Function.Surjective f)

/-- **Theorem C**, the thresholds. A group that occurs is virtually abelian
on at most one, two and four values respectively; the modular group
`ℤ/2 * ℤ/3` occurs for bipartite planar Holant on two values and for planar
#CSP on five, and `ℤ/2 * ℤ/2 * ℤ/2` for planar Holant on three. -/
def ThresholdsStatement : Prop :=
  (∀ (q : ℕ) (Γ : Type) [Group Γ], q ≤ 1 → Occurs .bipartite q Γ →
    VirtuallyAbelian Γ) ∧
  (∀ (q : ℕ) (Γ : Type) [Group Γ], q ≤ 2 → Occurs .holant q Γ →
    VirtuallyAbelian Γ) ∧
  (∀ (q : ℕ) (Γ : Type) [Group Γ], q ≤ 4 → Occurs .csp q Γ →
    VirtuallyAbelian Γ) ∧
  Occurs .bipartite 2
    (Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3))) ∧
  Occurs .csp 5
    (Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3))) ∧
  Occurs .holant 3 (Monoid.CoprodI fun _ : Fin 3 => Multiplicative (ZMod 2))

/-! ## 10. The statement of Theorem D

The networks of Theorem D are those of planar #CSP with a single
constraint. -/

/-- The signature set of planar #CSP with the single constraint `F`. -/
def cspPalette (F : Signature Qbar d) : Palette Qbar d := ⟨[F], [], true⟩

/-- A closed planar network of at least one and at most `b` copies of `F`
and of equalities has nonzero value. -/
def HasNetwork (F : Signature Qbar d) (b : ℕ) : Prop :=
  ∃ c : Code, c.IsNetwork (cspPalette F) ∧ 1 ≤ c.left.length ∧
    c.left.length ≤ b ∧ holant (cspPalette F) c ≠ 0

/-- The tensor `F₆ = (u ⊗ s)^{⊗6}` on five values, where `u = (1, −1, 0, 0, 0)`
and `s = (0, 0, 1, ω, ω²)`. -/
noncomputable def tileSix (ω : Qbar) : Signature Qbar 5 where
  arity := 12
  table := fun x => ∏ i : Fin 12,
    if i.val % 2 = 0 then (![1, -1, 0, 0, 0] : Fin 5 → Qbar) (x i)
    else (![0, 0, 1, ω, ω ^ 2] : Fin 5 → Qbar) (x i)

/-- **Theorem D.** On at most three values every nonzero tensor has such a
network of at most three copies; on four values, a nonzero tensor of arity
`n ≥ 1` has one of at most `32 n³` copies. On five values the tensor `F₆`,
which is not zero and has entries in `{0, ±1, ±ω, ±ω²}`, has none. -/
def BelowFiveValuesStatement : Prop :=
  (∀ (d : ℕ) (F : Signature Qbar d), d ≤ 3 → F.table ≠ 0 → HasNetwork F 3) ∧
  (∀ F : Signature Qbar 4, 1 ≤ F.arity → F.table ≠ 0 →
    HasNetwork F (32 * F.arity ^ 3)) ∧
  ∀ ω : Qbar, IsPrimitiveRoot ω 3 →
    (tileSix ω).table ≠ 0 ∧
    (∀ x, (tileSix ω).table x ∈
      ({0, 1, -1, ω, -ω, ω ^ 2, -ω ^ 2} : Set Qbar)) ∧
    ∀ b : ℕ, ¬ HasNetwork (tileSix ω) b

/-! ## 11. Families closed under reflection

A reflected switch family places the switch and its mirror at the first two
constraint labels. Each side of its palette contains the reversal of every
tensor on that side. The implicit equalities are symmetric. -/

/-- Reverse the order of a tensor's arguments. -/
def Signature.reflect {K : Type} {d : ℕ} (t : Signature K d) : Signature K d :=
  ⟨t.arity, fun x => t.table (x ∘ Fin.rev)⟩

/-- Both listed sides contain each of their tensors' reflections. -/
def Palette.ReflectionClosed {K : Type} {d : ℕ} (p : Palette K d) : Prop :=
  (∀ t ∈ p.left, t.reflect ∈ p.left) ∧ (∀ t ∈ p.right, t.reflect ∈ p.right)

/-- The switch and its mirror occupy constraint labels zero and one. -/
def reflectionFamilyCode (background : SetCode) (switch mirror : TensorCode) : SetCode :=
  (switch :: mirror :: background.1, background.2)

/-- The palette of a member of a family closed under reflection. -/
noncomputable def Setting.reflectionFamily (s : Setting) (background : SetCode)
    (switch mirror : TensorCode) : Palette Qbar s.domain :=
  s.palette (reflectionFamilyCode background switch mirror)

/-- The two switch labels vanish together in the polynomial-time branch.
The arity of the switch is bounded by an affine function of the word length. -/
structure IsReflectionSwitchFamily (s : Setting) {n : ℕ} (relators : List (Word n))
    (background : SetCode) (switch mirror : Word n → TensorCode) : Prop where
  /-- The base group has undecidable word problem. -/
  undecidable : ¬ ComputablePred (IsTrivialWord relators)
  /-- The two switch codes are computable from the word. -/
  computable : Computable fun w => (switch w, mirror w)
  /-- The second switch code is the reflection of the first. -/
  mirror_eq : ∀ w, s.tensor (mirror w) = (s.tensor (switch w)).reflect
  /-- Each member of the family is closed under reflection. -/
  closed : ∀ w, (s.reflectionFamily background (switch w) (mirror w)).ReflectionClosed
  /-- An affine upper bound on the number of legs. -/
  linear_arity : ∃ a b : ℕ, ∀ w, (switch w).1.val ≤ a * w.length + b
  /-- Nontrivial words give vanishing, polynomial time, and finite type. -/
  easy : ∀ w, ¬ IsTrivialWord relators w →
    let S := s.reflectionFamily background (switch w) (mirror w)
    S.Vanishes 0 ∧ S.Vanishes 1 ∧ S.PolynomialTime ∧ S.FiniteType
  /-- Trivial words give nonvanishing, hardness, and infinite type. -/
  hard : ∀ w, IsTrivialWord relators w →
    let S := s.reflectionFamily background (switch w) (mirror w)
    ¬ S.Vanishes 0 ∧ S.SharpPHard ∧ ¬ S.FiniteType

/-- Theorem 8.10 in one of its three settings. -/
def ReflectionSwitchFamilyStatement (s : Setting) : Prop :=
  ∃ (n : ℕ) (relators : List (Word n)) (background : SetCode)
    (switch mirror : Word n → TensorCode),
    IsReflectionSwitchFamily s relators background switch mirror

/-- A decision procedure is required to be correct on the promised inputs. -/
def ComputablePredOn {α : Type} [Primcodable α] (domain p : α → Prop) : Prop :=
  ∃ q : α → Prop, ComputablePred q ∧ ∀ x, domain x → (q x ↔ p x)

/-- The complement is recursively enumerable, and each hardness reduction
outputs inputs in the promised domain. -/
def Pi01CompleteOn {α : Type} [Primcodable α] (domain p : α → Prop) : Prop :=
  REPred (fun a => ¬ p a) ∧
  ∀ q : ℕ → Prop, REPred (fun k => ¬ q k) →
    ∃ f : ℕ → α, Computable f ∧ ∀ k, domain (f k) ∧ (q k ↔ p (f k))

/-- A bound on smallest witnesses would decide the word problem of any
reflection-closed switch family. -/
def ReflectionNoComputableBoundStatement (s : Setting) : Prop :=
  ∀ (n : ℕ) (relators : List (Word n)) (background : SetCode)
    (switch mirror : Word n → TensorCode),
    IsReflectionSwitchFamily s relators background switch mirror →
    ¬ ∃ bound : Word n → ℕ, Computable bound ∧
      ∀ w, let S := s.reflectionFamily background (switch w) (mirror w)
        ¬ S.Vanishes 0 →
        ∃ c : Code, c.IsNetwork S ∧ c.Contains 0 ∧ holant S c ≠ 0 ∧
          c.left.length + c.right.length ≤ bound w

/-- The four consequences of Theorem B on reflection-closed inputs. -/
def ReflectionUndecidabilityStatement (s : Setting) : Prop :=
  (¬ FPEqualsSharpP → ¬ ComputablePredOn
    (fun c => (s.palette c).ReflectionClosed) (fun c => (s.palette c).PolynomialTime)) ∧
  (¬ ComputablePredOn
    (fun c => (s.palette c).ReflectionClosed) (fun c => (s.palette c).FiniteType)) ∧
  (Pi01CompleteOn
    (fun x : SetCode × ℕ => (s.palette x.1).ReflectionClosed)
    (fun x => x.2 < x.1.1.length ∧ (s.palette x.1).Vanishes x.2) ∧
  Pi01CompleteOn
    (fun cc : SetCode × SetCode =>
      (s.palette cc.1).ReflectionClosed ∧ (s.palette cc.2).ReflectionClosed)
    (fun cc => (s.palette cc.1).Indistinguishable (s.palette cc.2))) ∧
  ReflectionNoComputableBoundStatement s

end Undec

/-! ## 12. The theorems of record: the statements of sections 8–11,
asserted, with the faithfulness of the encodings. -/

namespace Certified

open Undec

/-- The binary encoding distinguishes natural numbers. -/
theorem encodeNat_injective : Function.Injective encodeNat :=
  sorry

/-- Rational coordinates distinguish the exact values of a presentation. -/
theorem encodeValue_injective {d : ℕ} (P : Presentation d) :
    Function.Injective (encodeValue P) :=
  sorry

/-- The encoding of inputs distinguishes networks. -/
theorem encodePlaneInput_injective {d : ℕ} (P : Presentation d) :
    Function.Injective (encodePlaneInput P) :=
  sorry

/-- **Theorem A**, bipartite planar Holant on two values. -/
theorem switchFamily_bipartite : SwitchFamilyStatement bipartiteSetting :=
  sorry

/-- **Theorem A**, planar Holant on three values. -/
theorem switchFamily_holant : SwitchFamilyStatement holantSetting :=
  sorry

/-- **Theorem A**, planar #CSP on five values. -/
theorem switchFamily_csp (ω : Qbar) (hω : IsPrimitiveRoot ω 3) :
    SwitchFamilyStatement (cspSetting ω) :=
  sorry

/-- **Theorem B**, bipartite planar Holant on two values. -/
theorem undecidability_bipartite : UndecidabilityStatement bipartiteSetting :=
  sorry

/-- **Theorem B**, planar Holant on three values. -/
theorem undecidability_holant : UndecidabilityStatement holantSetting :=
  sorry

/-- **Theorem B**, planar #CSP on five values. -/
theorem undecidability_csp (ω : Qbar) (hω : IsPrimitiveRoot ω 3) :
    UndecidabilityStatement (cspSetting ω) :=
  sorry

/-- **Theorem C**, the three frameworks. -/
theorem alphabets : AlphabetsStatement :=
  sorry

/-- **Theorem C**, the thresholds. -/
theorem thresholds : ThresholdsStatement :=
  sorry

/-- **Theorem D.** -/
theorem belowFiveValues : BelowFiveValuesStatement :=
  sorry

/-- **Theorem 8.10(1)**, the reflected bipartite family on two values. -/
theorem reflectionFamily_bipartite : ReflectionSwitchFamilyStatement bipartiteSetting :=
  sorry

/-- **Theorem 8.10(2)**, the reflected Holant family on three values. -/
theorem reflectionFamily_holant (i : Qbar) (hi : IsPrimitiveRoot i 4) :
    ReflectionSwitchFamilyStatement (reflectionHolantSetting i) :=
  sorry

/-- **Theorem 8.10(3)**, the reflected planar #CSP family on five values. -/
theorem reflectionFamily_csp (ω : Qbar) (hω : IsPrimitiveRoot ω 3) :
    ReflectionSwitchFamilyStatement (cspSetting ω) :=
  sorry

/-- The recognition consequences for reflected bipartite planar Holant. -/
theorem reflectionUndecidability_bipartite : ReflectionUndecidabilityStatement bipartiteSetting :=
  sorry

/-- The recognition consequences for reflected planar Holant. -/
theorem reflectionUndecidability_holant (i : Qbar) (hi : IsPrimitiveRoot i 4) :
    ReflectionUndecidabilityStatement (reflectionHolantSetting i) :=
  sorry

/-- The recognition consequences for reflected planar #CSP. -/
theorem reflectionUndecidability_csp (ω : Qbar) (hω : IsPrimitiveRoot ω 3) :
    ReflectionUndecidabilityStatement (cspSetting ω) :=
  sorry

end Certified
