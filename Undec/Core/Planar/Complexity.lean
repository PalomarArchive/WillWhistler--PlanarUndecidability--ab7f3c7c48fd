/-
Licensed under the Apache License, Version 2.0.
The fixed-bit TM2 interface uses the current Mathlib encoding API and the
already proved local TM2 composition theorem.
See `LICENSE`.
-/

module

public import Undec.Core.Planar.MixedCode
public import Undec.Core.Holant.Complexity.TM2.OutputSize

@[expose] public section

namespace Undec.Core.Planar.Complexity

/-- Fixed-number-field outputs will be a fixed number of exact rational
coordinates. This codec deliberately makes no field-arithmetic complexity claim. -/
def rationalCoordinates (dimension : ℕ) : BitEncoding (Fin dimension → ℚ) :=
  BitEncoding.rat.vector dimension

/-- The fixed-basis representation of a number-field value. Coefficients are
serialized as reduced binary rationals and decode to the exact field element.
Choosing a basis is fixed problem data; this is not an arithmetic algorithm. -/
noncomputable def numberFieldEncoding {K : Type} [Field K] [Algebra ℚ K]
    {dimension : ℕ} (basis : Module.Basis (Fin dimension) ℚ K) : BitEncoding K :=
  (rationalCoordinates dimension).retract basis.equivFun basis.equivFun.symm
    basis.equivFun.symm_apply_apply

/-- Genuine mathlib TM2 polynomial-time computability for the supplied bit codes.
This is an existential over machines and proofs, not an uninterpreted predicate. -/
def FP {α β : Type} (ea : BitEncoding α) (eb : BitEncoding β) (f : α → β) : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime ea.toFinEncoding.encode eb.toFinEncoding.encode f)

theorem fp_id {α : Type} (e : BitEncoding α) : FP e e id :=
  ⟨Turing.idComputableInPolyTime e.toFinEncoding.encode⟩

/-- Ordinary polynomial-time computability is closed under composition by the
project's proved typed TM2 compiler, not the unfinished mathlib declaration. -/
theorem FP.comp {α β γ : Type} {ea : BitEncoding α} {eb : BitEncoding β}
    {ec : BitEncoding γ} {f : α → β} {g : β → γ}
    (hf : FP ea eb f) (hg : FP eb ec g) : FP ea ec (g ∘ f) := by
  exact Undec.Core.Holant.Complexity.TM2OutputSize.comp_polytime hf hg

/-- An oracle extension of a genuine TM2 program. Every stack alphabet is finite;
all ordinary operations are the fixed program's TM2 instructions. A query label
only specifies a continuation label, never an arbitrary data-processing function. -/
structure OracleTM2 where
  core : Turing.TM2ComputableAux Bool Bool
  finiteAlphabet : ∀ k, Fintype (core.tm.Γ k)
  queryStack : core.tm.K
  answerStack : core.tm.K
  queryAlphabet : core.tm.Γ queryStack ≃ Bool
  answerAlphabet : core.tm.Γ answerStack ≃ Bool
  request : core.tm.Λ → Option core.tm.Λ

namespace OracleTM2

abbrev Cfg (m : OracleTM2) := m.core.tm.Cfg

/-- Query words are materialized bit strings on a designated stack. -/
def queryWord (m : OracleTM2) (c : m.Cfg) : Bits :=
  (c.stk m.queryStack).map m.queryAlphabet

/-- Query instructions are finite-control labels. A halted configuration cannot query. -/
def continuation (m : OracleTM2) (c : m.Cfg) : Option m.core.tm.Λ :=
  c.l.bind m.request

/-- Install the exact oracle answer and resume at the declared label. The answer
length is explicitly charged by `Run`, even though installation is one oracle step. -/
def answerCfg (m : OracleTM2) (oracle : Bits → Bits) (c : m.Cfg)
    (next : m.core.tm.Λ) : m.Cfg where
  l := some next
  var := c.var
  stk := Function.update c.stk m.answerStack
    ((oracle (m.queryWord c)).map m.answerAlphabet.symm)

/-- The ordinary transition is literally the transition of the underlying TM2. -/
def step (m : OracleTM2) (oracle : Bits → Bits) (c : m.Cfg) : Option m.Cfg :=
  match m.continuation c with
  | none => m.core.tm.step c
  | some next => some (m.answerCfg oracle c next)

/-- The input convention is exactly mathlib's `initList`. -/
def initial (m : OracleTM2) (x : Bits) : m.Cfg :=
  Turing.initList m.core.tm (x.map m.core.inputAlphabet.symm)

/-- The output convention is exactly mathlib's `haltList`. Other stacks must
be cleared and the finite internal state reset, as required by that interface. -/
def final (m : OracleTM2) (y : Bits) : m.Cfg :=
  Turing.haltList m.core.tm (y.map m.core.outputAlphabet.symm)

/-- A transcript records every actual query and its complete exact answer. -/
abbrev Transcript := List (Bits × Bits)

/-- Total number of oracle-interface bits appearing in a transcript. -/
def transcriptBits (qs : Transcript) : ℕ :=
  (qs.map (fun qa => qa.1.length + qa.2.length)).sum

/-- A finite run records the number of machine transitions, charged bit cost,
and ordered transcript. An ordinary TM2 transition costs one; a query additionally
costs the complete query and answer lengths. There is no free arithmetic primitive. -/
inductive Run (m : OracleTM2) (oracle : Bits → Bits) :
    m.Cfg → m.Cfg → ℕ → ℕ → Transcript → Prop
  | refl (c) : Run m oracle c c 0 0 []
  | ordinary {c d e steps cost qs}
      (notQuery : m.continuation c = none)
      (transition : m.core.tm.step c = some d)
      (rest : Run m oracle d e steps cost qs) :
      Run m oracle c e (steps + 1) (cost + 1) qs
  | query {c e steps cost qs} (next)
      (isQuery : m.continuation c = some next)
      (rest : Run m oracle (m.answerCfg oracle c next) e steps cost qs) :
      Run m oracle c e (steps + 1)
        (cost + 1 + (m.queryWord c).length + (oracle (m.queryWord c)).length)
        ((m.queryWord c, oracle (m.queryWord c)) :: qs)

namespace Run

variable {m : OracleTM2} {oracle : Bits → Bits} {c d : m.Cfg}
variable {steps cost : ℕ} {qs : Transcript}

/-- Charged time is exactly transition time plus oracle communication size. -/
theorem cost_eq (h : m.Run oracle c d steps cost qs) :
    cost = steps + transcriptBits qs := by
  induction h with
  | refl => rfl
  | ordinary _ _ _ ih => simp_all [transcriptBits]; omega
  | query _ _ _ ih => simp_all [transcriptBits]; omega

/-- No execution can hide superpolynomially many transitions in the cost bound. -/
theorem steps_le (h : m.Run oracle c d steps cost qs) : steps ≤ cost := by
  rw [h.cost_eq]
  exact Nat.le_add_right _ _

/-- The number of oracle calls is bounded by the charged execution time. -/
theorem query_count_le_steps (h : m.Run oracle c d steps cost qs) : qs.length ≤ steps := by
  induction h with
  | refl => rfl
  | ordinary _ _ _ ih => exact Nat.le_trans ih (Nat.le_succ _)
  | query _ _ _ ih => simpa using Nat.succ_le_succ ih

theorem query_count_le (h : m.Run oracle c d steps cost qs) : qs.length ≤ cost :=
  h.query_count_le_steps.trans h.steps_le

/-- All query and answer bits together fit in the charged execution time. -/
theorem transcriptBits_le (h : m.Run oracle c d steps cost qs) : transcriptBits qs ≤ cost := by
  rw [h.cost_eq]
  exact Nat.le_add_left _ _

/-- In particular, every individual query and exact answer have bounded bit length. -/
theorem query_answer_length_le (h : m.Run oracle c d steps cost qs)
    {q a : Bits} (hqa : (q, a) ∈ qs) : q.length + a.length ≤ cost := by
  have hs : q.length + a.length ≤ transcriptBits qs :=
    List.single_le_sum (fun x _ => Nat.zero_le x) _
      (List.mem_map.mpr ⟨(q, a), hqa, rfl⟩)
  exact hs.trans h.transcriptBits_le

/-- Erasing communication charges preserves exactly the recorded transitions. -/
theorem evalsInSteps (h : m.Run oracle c d steps cost qs) :
    (flip Option.bind (m.step oracle))^[steps] (some c) = some d := by
  induction h with
  | refl => rfl
  | @ordinary c d e steps cost qs hn ht hr ih =>
      rw [Function.iterate_succ_apply]
      change (flip Option.bind (m.step oracle))^[steps] (m.step oracle c) = some e
      rw [step, hn, ht]
      exact ih
  | @query c e steps cost qs next hq hr ih =>
      simpa [Function.iterate_succ_apply, flip, step, hq] using ih

/-- A charged run yields mathlib's actual bounded-iteration witness. -/
def evalsToInTime (h : m.Run oracle c d steps cost qs) :
    StateTransition.EvalsToInTime (m.step oracle) c (some d) cost :=
  ⟨⟨steps, h.evalsInSteps⟩, h.steps_le⟩

/-- Finite execution segments compose with additive cost and concatenated transcripts.
Machine-level polynomial-time composition is established separately. -/
theorem trans {e : m.Cfg} {s₂ t₂ : ℕ} {qs₂ : Transcript}
    (h₁ : m.Run oracle c d steps cost qs) (h₂ : m.Run oracle d e s₂ t₂ qs₂) :
    m.Run oracle c e (steps + s₂) (cost + t₂) (qs ++ qs₂) := by
  induction h₁ with
  | refl => simpa using h₂
  | ordinary hn ht hr ih =>
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        Run.ordinary hn ht (ih h₂)
  | query next hq hr ih =>
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        Run.query next hq (ih h₂)

end Run

/-- Disabling all request labels recovers the underlying TM2 step, definitionally
on every ordinary instruction. This prevents a unit-cost host-language gap. -/
theorem step_eq_of_no_queries (m : OracleTM2) (h : ∀ l, m.request l = none)
    (oracle : Bits → Bits) : m.step oracle = m.core.tm.step := by
  funext c
  have hc : m.continuation c = none := by
    cases he : c.l <;> simp [continuation, he, h]
  simp [step, hc]
  rfl

/-- Query-free runs use mathlib's original exact input/output and time conventions. -/
def outputsInTime_of_no_queries (m : OracleTM2) (h : ∀ l, m.request l = none)
    {oracle : Bits → Bits} {x y : Bits} {steps cost : ℕ} {qs : Transcript}
    (run : m.Run oracle (m.initial x) (m.final y) steps cost qs) :
    Turing.TM2OutputsInTime m.core.tm (x.map m.core.inputAlphabet.symm)
      (some (y.map m.core.outputAlphabet.symm)) cost := by
  have ht := run.evalsToInTime
  rw [m.step_eq_of_no_queries h oracle] at ht
  exact ht

end OracleTM2

/-- An exact polynomial-time Turing reduction on binary strings in the charged
oracle-TM2 model. It records real machine executions and bounds all query and
answer lengths, rather than counting arbitrary host-language functions as steps. -/
structure PolyTimeTuringReduction (target oracle : Bits → Bits) where
  machine : OracleTM2
  time : Polynomial ℕ
  computes : ∀ x, ∃ steps cost qs,
    machine.Run oracle (machine.initial x) (machine.final (target x)) steps cost qs ∧
    cost ≤ time.eval x.length

namespace PolyTimeTuringReduction

/-- With no query labels, the reduction is an actual polynomial-time computer in
mathlib's original model, with the same binary codewords and polynomial bound. -/
noncomputable def toComputerOfNoQueries {target oracle : Bits → Bits}
    (r : PolyTimeTuringReduction target oracle)
    (h : ∀ l, r.machine.request l = none) :
    Turing.TM2ComputableInPolyTime BitEncoding.bits.toFinEncoding.encode
      BitEncoding.bits.toFinEncoding.encode target where
  toTM2ComputableAux := r.machine.core
  time := r.time
  outputsFun x := Classical.choice (by
    obtain ⟨steps, cost, qs, hr, ht⟩ := r.computes x
    have out := r.machine.outputsInTime_of_no_queries h hr
    exact ⟨⟨out.toEvalsTo, out.steps_le_m.trans ht⟩⟩)

theorem fp_of_no_queries {target oracle : Bits → Bits}
    (r : PolyTimeTuringReduction target oracle)
    (h : ∀ l, r.machine.request l = none) :
    FP BitEncoding.bits BitEncoding.bits target :=
  ⟨r.toComputerOfNoQueries h⟩

/-- Every reduction's queried words and answers satisfy its polynomial bit bound. -/
theorem query_bound {target oracle : Bits → Bits}
    (r : PolyTimeTuringReduction target oracle) (x : Bits) :
    ∃ steps cost qs,
      r.machine.Run oracle (r.machine.initial x) (r.machine.final (target x)) steps cost qs ∧
      qs.length ≤ r.time.eval x.length ∧
      ∀ q a, (q, a) ∈ qs → q.length + a.length ≤ r.time.eval x.length := by
  obtain ⟨steps, cost, qs, hr, ht⟩ := r.computes x
  exact ⟨steps, cost, qs, hr, hr.query_count_le.trans ht,
    fun _ _ hqa => (hr.query_answer_length_le hqa).trans ht⟩

end PolyTimeTuringReduction

/-- A proposition-valued reduction relation whose witnesses are concrete machines. -/
def TuringReduces (target oracle : Bits → Bits) : Prop :=
  Nonempty (PolyTimeTuringReduction target oracle)

/-- A minimal concrete oracle machine: query the input once, then halt with the
answer on its input/output stack. All alphabets and control sets are explicitly finite. -/
abbrev directQueryMachine : OracleTM2 where
  core := {
    tm := {
      K := Unit
      k₀ := ()
      k₁ := ()
      Γ := fun _ => Bool
      Λ := Bool
      main := false
      σ := Unit
      initialState := ()
      Γk₀Fin := inferInstance
      m := fun _ => Turing.TM2.Stmt.halt }
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool }
  finiteAlphabet := fun _ => inferInstance
  queryStack := ()
  answerStack := ()
  queryAlphabet := Equiv.refl Bool
  answerAlphabet := Equiv.refl Bool
  request := fun l => if l then none else some true

private theorem initList_stack (tm : Turing.FinTM2)
    (s : List (tm.Γ tm.k₀)) : (Turing.initList tm s).stk tm.k₀ = s := by
  simp [Turing.initList]

/-- The direct query machine has a verified two-transition execution, and charges
the entire oracle output. This is a concrete test of the oracle semantics. -/
theorem directQueryMachine_run (oracle : Bits → Bits) (x : Bits) :
    directQueryMachine.Run oracle (directQueryMachine.initial x)
      (directQueryMachine.final (oracle x)) 2 (2 + x.length + (oracle x).length)
      [(x, oracle x)] := by
  have hq : directQueryMachine.continuation (directQueryMachine.initial x) = some true := rfl
  have hn : directQueryMachine.continuation
      (directQueryMachine.answerCfg oracle (directQueryMachine.initial x) true) = none := rfl
  have hw : directQueryMachine.queryWord (directQueryMachine.initial x) = x := by
    change ((Turing.initList directQueryMachine.core.tm (x.map (Equiv.refl Bool))).stk ()).map
      (Equiv.refl Bool) = x
    rw [initList_stack]
    simp
  have hs : directQueryMachine.core.tm.step
      (directQueryMachine.answerCfg oracle (directQueryMachine.initial x) true) =
      some (directQueryMachine.final (oracle x)) := by
    simp [Turing.FinTM2.step, OracleTM2.answerCfg, OracleTM2.final, directQueryMachine,
      Turing.TM2.step, Turing.TM2.stepAux, Turing.haltList,
      OracleTM2.initial, OracleTM2.queryWord, Turing.initList]
    congr 1
  simpa [hw, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
    OracleTM2.Run.query true hq
      (OracleTM2.Run.ordinary hn hs (OracleTM2.Run.refl _))

/-- Reflexivity is available for polynomial-output-size oracles. Charging the
answer makes this hypothesis explicit instead of silently allowing enormous outputs. -/
noncomputable def directQueryReduction (oracle : Bits → Bits) (p : Polynomial ℕ)
    (sizeBound : ∀ x, (oracle x).length ≤ p.eval x.length) :
    PolyTimeTuringReduction oracle oracle where
  machine := directQueryMachine
  time := 2 + Polynomial.X + p
  computes x := by
    refine ⟨2, 2 + x.length + (oracle x).length, [(x, oracle x)],
      directQueryMachine_run oracle x, ?_⟩
    simpa using Nat.add_le_add_left (sizeBound x) (2 + x.length)

/-- A promise separates syntactic input validity and the permitted graph class
from the exact value. No planarity algorithm is silently assumed. -/
structure PromiseProblem where
  valid : Bits → Prop
  value : Bits → Bits

/-- A promised reduction must query only source-valid strings and work against
every extension of the promised oracle. Invalid oracle values cannot act as advice. -/
structure PromisePolyTimeTuringReduction (target source : PromiseProblem) where
  machine : OracleTM2
  time : Polynomial ℕ
  computes : ∀ oracle : Bits → Bits,
    (∀ q, source.valid q → oracle q = source.value q) →
    ∀ x, target.valid x → ∃ steps cost qs,
      machine.Run oracle (machine.initial x) (machine.final (target.value x)) steps cost qs ∧
      cost ≤ time.eval x.length ∧ ∀ q a, (q, a) ∈ qs → source.valid q

/-- The concrete certificate-counting form of a counting computation: there are
exactly `p(length x)` binary choices and a deterministic binary verifier. -/
noncomputable def certificateCount (p : Polynomial ℕ) (verifier : Bits × Bits → Bool)
    (x : Bits) : ℕ :=
  Fintype.card {w : Fin (p.eval x.length) → Bool // verifier (x, List.ofFn w) = true}

/-- A machine-based certificate-counting class. A proof of equivalence with an
independently defined nondeterministic-TM #P class is not supplied here. -/
def CertificateSharpP (f : Bits → ℕ) : Prop :=
  ∃ p : Polynomial ℕ, ∃ verifier : Bits × Bits → Bool,
    FP (BitEncoding.bits.prod BitEncoding.bits) BitEncoding.bool verifier ∧
    ∀ x, f x = certificateCount p verifier x

/-- Hardness for the explicitly defined certificate-counting class. This does not
silently assume the missing nondeterministic-machine equivalence or any hard endpoint. -/
def CertificateSharpPHard (oracle : Bits → Bits) : Prop :=
  ∀ f : Bits → ℕ, CertificateSharpP f →
    TuringReduces (fun x => BitEncoding.nat.encode (f x)) oracle

/-- A decoded function becomes a total exact binary oracle. Malformed input is
sent to a fixed, explicit output; promise restrictions must be tracked separately. -/
def encodedFunction {α β : Type} (ea : BitEncoding α) (eb : BitEncoding β)
    (f : α → β) (invalid : Bits) (x : Bits) : Bits :=
  match ea.decode x with
  | some a => eb.encode (f a)
  | none => invalid

@[simp] theorem encodedFunction_encode {α β : Type} (ea : BitEncoding α)
    (eb : BitEncoding β) (f : α → β) (invalid : Bits) (a : α) :
    encodedFunction ea eb f invalid (ea.encode a) = eb.encode (f a) := by
  simp [encodedFunction, ea.decode_encode]

end Undec.Core.Planar.Complexity
