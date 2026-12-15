module

public import Undec.Core.Holant.Problem.CountingExactThreeRawCNFFormulaSerializer
public import Undec.Core.Holant.Complexity.TM2.Run
public import Undec.Core.Holant.Complexity.Structured.UnaryConversion
public import Undec.Core.Holant.Complexity.Structured.UnaryArithmetic
public import Undec.Core.Holant.Complexity.Structured.OfPolytime

/-!
# Physical public-unary to framed-unary transcoder

The public count word contains one `Γ'.bit false` per unit. Bitized, it
has three bits per unit. The structured unary count is a framed list of
unit markers and has two bits per unit plus a finish token. This finite
machine performs the fixed `011 → 10` block conversion and appends `11`.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.PublicUnaryCount

open scoped Classical
open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity.TM2Run
open Undec.Core.Holant.Complexity.Structured
open Turing

inductive Stack | input | output deriving DecidableEq

instance : Fintype Stack where
  elems := {.input, .output}
  complete stack := by cases stack <;> simp

inductive Label
  | initFirst | initSecond | scan | second | third
  | emitFalse | emitTrue
  deriving DecidableEq

instance : Fintype Label where
  elems := {.initFirst, .initSecond, .scan, .second,
    .third, .emitFalse, .emitTrue}
  complete label := by cases label <;> simp

abbrev machine : Turing.FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ := fun _ => Bool
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  Λ := Label
  main := .initFirst
  σ := Option Bool
  initialState := none
  m
    | .initFirst =>
        .push .output (fun _ => true)
          (.goto fun _ => .initSecond)
    | .initSecond =>
        .push .output (fun _ => true)
          (.goto fun _ => .scan)
    | .scan =>
        .pop .input (fun _ value => value)
          (.branch Option.isSome
            (.goto fun _ => .second)
            .halt)
    | .second =>
        .pop .input (fun _ value => value)
          (.goto fun _ => .third)
    | .third =>
        .pop .input (fun _ value => value)
          (.goto fun _ => .emitFalse)
    | .emitFalse =>
        .push .output (fun _ => false)
          (.goto fun _ => .emitTrue)
    | .emitTrue =>
        .push .output (fun _ => true)
          (.goto fun _ => .scan)

def wordStacks (input output : List Bool) :
    Stack → List Bool
  | .input => input
  | .output => output

def cfg (label : Label) (state : Option Bool)
    (input output : List Bool) : machine.Cfg :=
  ⟨label, state, wordStacks input output⟩

@[simp] theorem wordStacks_update_input
    (input replacement output : List Bool) :
    Function.update (wordStacks input output)
      .input replacement =
        wordStacks replacement output := by
  funext stack
  cases stack <;> simp [wordStacks, Function.update]

@[simp] theorem wordStacks_update_output
    (input output replacement : List Bool) :
    Function.update (wordStacks input output)
      .output replacement =
        wordStacks input replacement := by
  funext stack
  cases stack <;> simp [wordStacks, Function.update]

theorem initList_eq_cfg (word : List Bool) :
    Turing.initList machine word =
      cfg .initFirst none word [] := by
  unfold Turing.initList cfg wordStacks machine
  congr 1
  funext stack
  cases stack <;> rfl

theorem step_initFirst (state : Option Bool)
    (input output : List Bool) :
    machine.step (cfg .initFirst state input output) =
      some (cfg .initSecond state input (true :: output)) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg]
  rfl

theorem step_initSecond (state : Option Bool)
    (input output : List Bool) :
    machine.step (cfg .initSecond state input output) =
      some (cfg .scan state input (true :: output)) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg]
  rfl

theorem step_scan_cons (state : Option Bool)
    (bit : Bool) (input output : List Bool) :
    machine.step (cfg .scan state (bit :: input) output) =
      some (cfg .second (some bit) input output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg]
  rfl

theorem step_second_cons (state : Option Bool)
    (bit : Bool) (input output : List Bool) :
    machine.step (cfg .second state (bit :: input) output) =
      some (cfg .third (some bit) input output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg]
  rfl

theorem step_third_cons (state : Option Bool)
    (bit : Bool) (input output : List Bool) :
    machine.step (cfg .third state (bit :: input) output) =
      some (cfg .emitFalse (some bit) input output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg]
  rfl

theorem step_emitFalse (state : Option Bool)
    (input output : List Bool) :
    machine.step (cfg .emitFalse state input output) =
      some (cfg .emitTrue state input (false :: output)) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg]
  rfl

theorem step_emitTrue (state : Option Bool)
    (input output : List Bool) :
    machine.step (cfg .emitTrue state input output) =
      some (cfg .scan state input (true :: output)) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg]
  rfl

theorem step_scan_nil (state : Option Bool)
    (output : List Bool) :
    machine.step (cfg .scan state [] output) =
      some (Turing.haltList machine output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, Turing.haltList, cfg,
    wordStacks]
  congr 2
  funext stack
  cases stack <;> rfl

/-- Consume one canonical three-bit public marker and prepend one
two-bit framed unit marker. -/
def block_evalsInTime (state : Option Bool)
    (remaining output : List Bool) :
    StateTransition.EvalsToInTime machine.step
      (cfg .scan state
        (false :: true :: true :: remaining) output)
      (some (cfg .scan (some true) remaining
        (true :: false :: output))) 5 := by
  have h1 := evalsToInTime_one machine.step
    (step_scan_cons state false
      (true :: true :: remaining) output)
  have h2 := evalsToInTime_one machine.step
    (step_second_cons (some false) true
      (true :: remaining) output)
  have h3 := evalsToInTime_one machine.step
    (step_third_cons (some true) true remaining output)
  have h4 := evalsToInTime_one machine.step
    (step_emitFalse (some true) remaining output)
  have h5 := evalsToInTime_one machine.step
    (step_emitTrue (some true) remaining
      (false :: output))
  have h12 := StateTransition.EvalsToInTime.trans
    machine.step 1 1
    (cfg .scan state
      (false :: true :: true :: remaining) output)
    (cfg .second (some false)
      (true :: true :: remaining) output)
    (some (cfg .third (some true)
      (true :: remaining) output)) h1 h2
  have h123 := StateTransition.EvalsToInTime.trans
    machine.step 2 1
    (cfg .scan state
      (false :: true :: true :: remaining) output)
    (cfg .third (some true)
      (true :: remaining) output)
    (some (cfg .emitFalse (some true)
      remaining output)) h12 h3
  have h1234 := StateTransition.EvalsToInTime.trans
    machine.step 3 1
    (cfg .scan state
      (false :: true :: true :: remaining) output)
    (cfg .emitFalse (some true) remaining output)
    (some (cfg .emitTrue (some true) remaining
      (false :: output))) h123 h4
  simpa using StateTransition.EvalsToInTime.trans
    machine.step 4 1
    (cfg .scan state
      (false :: true :: true :: remaining) output)
    (cfg .emitTrue (some true) remaining
      (false :: output))
    (some (cfg .scan (some true) remaining
      (true :: false :: output))) h1234 h5

/-- The bitized public word contains one `011` block per unit. -/
def publicBits (count : ℕ) : List Bool :=
  (List.replicate count [false, true, true]).flatten

/-- The framed unary word's unit markers, before the final `11` token. -/
def markerBits (count : ℕ) : List Bool :=
  (List.replicate count [true, false]).flatten

private theorem markerBits_commute (count : ℕ) :
    markerBits count ++ [true, false] =
      [true, false] ++ markerBits count := by
  induction count with
  | zero => rfl
  | succ count ih =>
      simpa [markerBits, List.replicate_succ,
        List.append_assoc] using
        congrArg (fun bits => [true, false] ++ bits) ih

/-- The exact run on an arbitrary number of canonical public markers. -/
@[no_expose]
def markers_evalsInTime (count : ℕ)
    (state : Option Bool) (output : List Bool) :
    StateTransition.EvalsToInTime machine.step
      (cfg .scan state (publicBits count) output)
      (some (Turing.haltList machine
        (markerBits count ++ output)))
      (5 * count + 1) := by
  induction count generalizing state output with
  | zero =>
      simpa [publicBits, markerBits] using
        (evalsToInTime_one machine.step
          (step_scan_nil state output))
  | succ count ih =>
      have hblock := block_evalsInTime state
        (publicBits count) output
      have hrest := ih (some true)
        (true :: false :: output)
      have h := StateTransition.EvalsToInTime.trans
        machine.step 5 (5 * count + 1)
        (cfg .scan state
          (false :: true :: true :: publicBits count)
          output)
        (cfg .scan (some true)
          (publicBits count) (true :: false :: output))
        (some (Turing.haltList machine
          (markerBits count ++
            true :: false :: output)))
        hblock hrest
      convert h using 1
      · simp [publicBits, List.replicate_succ]
      · simpa [markerBits, List.replicate_succ,
          List.append_assoc] using
          congrArg (fun bits =>
            Turing.haltList machine (bits ++ output))
            (markerBits_commute count).symm

private theorem publicBits_encode (count : ℕ) :
    publicBits count =
      ThreeCNF.bitizedUnaryCountEncoding.encode count := by
  induction count with
  | zero => rfl
  | succ count ih =>
      change [false, true, true] ++ publicBits count =
        [false, true, true] ++
          ThreeCNF.bitizedUnaryCountEncoding.encode count
      exact congrArg ([false, true, true] ++ ·) ih

private theorem markerBits_encode (count : ℕ) :
    markerBits count ++ [true, true] =
      unaryNatBitEncoding.encode count := by
  change markerBits count ++ [true, true] =
    (listBitEncoding unitBitEncoding).encode (List.replicate count ())
  induction count with
  | zero => exact (listBitEncoding_encode_nil unitBitEncoding).symm
  | succ count ih =>
      rw [List.replicate_succ, listBitEncoding_encode_cons, ← ih]
      rfl

/-- The complete exact run includes the two-step output terminator. -/
@[no_expose]
def transcode_evalsInTime (count : ℕ) :
    StateTransition.EvalsToInTime machine.step
      (Turing.initList machine
        (ThreeCNF.bitizedUnaryCountEncoding.encode count))
      (some (Turing.haltList machine
        (unaryNatBitEncoding.encode count)))
      (5 * count + 3) := by
  have h1 := evalsToInTime_one machine.step
    (step_initFirst none (publicBits count) [])
  have h2 := evalsToInTime_one machine.step
    (step_initSecond none (publicBits count) [true])
  have h12 := StateTransition.EvalsToInTime.trans
    machine.step 1 1
    (cfg .initFirst none (publicBits count) [])
    (cfg .initSecond none (publicBits count) [true])
    (some (cfg .scan none
      (publicBits count) [true, true])) h1 h2
  have hrest := markers_evalsInTime count none
    [true, true]
  have h := StateTransition.EvalsToInTime.trans
    machine.step 2 (5 * count + 1)
    (cfg .initFirst none (publicBits count) [])
    (cfg .scan none (publicBits count) [true, true])
    (some (Turing.haltList machine
      (markerBits count ++ [true, true]))) h12 hrest
  convert h using 1
  · simp [initList_eq_cfg, publicBits_encode]
  · rw [markerBits_encode]

/-- Standard TM2 polynomial time from the bitized public unary word
to the framed unary count used by the structured arithmetic library. -/
noncomputable def publicToFramedWitness :
    Turing.TM2ComputableInPolyTime
      ThreeCNF.bitizedUnaryCountEncoding.encode
      unaryNatBitEncoding.encode
      (id : ℕ → ℕ) where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C 3 + Polynomial.C 2 * Polynomial.X
  outputsFun count := by
    unfold Turing.TM2OutputsInTime
    have htime : 5 * count + 3 ≤
        (Polynomial.C 3 + Polynomial.C 2 * Polynomial.X).eval
          (ThreeCNF.bitizedUnaryCountEncoding.encode count).length := by
      simp [ThreeCNF.bitizedUnaryCountEncoding,
        ThreeCNF.encodeUnaryCount,
        Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_X]
      omega
    simpa using
      (Undec.Core.Holant.Complexity.TM2Run.EvalsToInTime.mono
        (transcode_evalsInTime count) htime)

/-- Structured reusable encoding converter. -/
noncomputable def toFramed :
    Program ℕ ℕ
      ThreeCNF.bitizedUnaryCountEncoding
      unaryNatBitEncoding :=
  Program.ofPolytime
    ThreeCNF.bitizedUnaryCountEncoding
    unaryNatBitEncoding id ⟨publicToFramedWitness⟩

@[simp] theorem toFramed_run (count : ℕ) :
    toFramed.run count = count := rfl

/-- The same source-paid public count can be converted directly to
the canonical binary number needed by local Tseitin arithmetic. -/
noncomputable def toBinary :
    Program ℕ ℕ
      ThreeCNF.bitizedUnaryCountEncoding
      natBitEncoding :=
  unaryToBinary.comp toFramed

@[simp] theorem toBinary_run (count : ℕ) :
    toBinary.run count = count := by
  simp [toBinary]

namespace FramedToPublic

inductive Stack | input | output deriving DecidableEq

instance : Fintype Stack where
  elems := {.input, .output}
  complete stack := by cases stack <;> simp

inductive Label
  | scan | second | emitThird | emitSecond | emitFirst
  deriving DecidableEq

instance : Fintype Label where
  elems := {.scan, .second, .emitThird,
    .emitSecond, .emitFirst}
  complete label := by cases label <;> simp

abbrev machine : Turing.FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ := fun _ => Bool
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  Λ := Label
  main := .scan
  σ := Option Bool
  initialState := none
  m
    | .scan =>
        .pop .input (fun _ value => value)
          (.goto fun _ => .second)
    | .second =>
        .pop .input (fun _ value =>
            if value == some false then some false else none)
          (.branch Option.isSome
            (.goto fun _ => .emitThird)
            .halt)
    | .emitThird =>
        .push .output (fun _ => true)
          (.goto fun _ => .emitSecond)
    | .emitSecond =>
        .push .output (fun _ => true)
          (.goto fun _ => .emitFirst)
    | .emitFirst =>
        .push .output (fun _ => false)
          (.goto fun _ => .scan)

def wordStacks (input output : List Bool) :
    Stack → List Bool
  | .input => input
  | .output => output

def cfg (label : Label) (state : Option Bool)
    (input output : List Bool) : machine.Cfg :=
  ⟨label, state, wordStacks input output⟩

@[simp] theorem wordStacks_update_input
    (input replacement output : List Bool) :
    Function.update (wordStacks input output)
      .input replacement =
        wordStacks replacement output := by
  funext stack
  cases stack <;> simp [wordStacks, Function.update]

@[simp] theorem wordStacks_update_output
    (input output replacement : List Bool) :
    Function.update (wordStacks input output)
      .output replacement =
        wordStacks input replacement := by
  funext stack
  cases stack <;> simp [wordStacks, Function.update]

theorem initList_eq_cfg (word : List Bool) :
    Turing.initList machine word =
      cfg .scan none word [] := by
  unfold Turing.initList cfg wordStacks machine
  congr 1
  funext stack
  cases stack <;> rfl

theorem step_scan_cons (state : Option Bool)
    (bit : Bool) (input output : List Bool) :
    machine.step (cfg .scan state (bit :: input) output) =
      some (cfg .second (some bit) input output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg]
  rfl

theorem step_second_marker (state : Option Bool)
    (input output : List Bool) :
    machine.step (cfg .second state
      (false :: input) output) =
      some (cfg .emitThird (some false) input output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg]
  rfl

theorem step_second_finish (state : Option Bool)
    (output : List Bool) :
    machine.step (cfg .second state [true] output) =
      some (Turing.haltList machine output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, Turing.haltList, cfg,
    wordStacks]
  congr 2
  funext stack
  cases stack <;> rfl

theorem step_emitThird (state : Option Bool)
    (input output : List Bool) :
    machine.step (cfg .emitThird state input output) =
      some (cfg .emitSecond state input
        (true :: output)) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg]
  rfl

theorem step_emitSecond (state : Option Bool)
    (input output : List Bool) :
    machine.step (cfg .emitSecond state input output) =
      some (cfg .emitFirst state input
        (true :: output)) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg]
  rfl

theorem step_emitFirst (state : Option Bool)
    (input output : List Bool) :
    machine.step (cfg .emitFirst state input output) =
      some (cfg .scan state input
        (false :: output)) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg]
  rfl

/-- One framed marker `10` becomes one public marker `011`. -/
def block_evalsInTime (state : Option Bool)
    (remaining output : List Bool) :
    StateTransition.EvalsToInTime machine.step
      (cfg .scan state (true :: false :: remaining) output)
      (some (cfg .scan (some false) remaining
        (false :: true :: true :: output))) 5 := by
  have h1 := evalsToInTime_one machine.step
    (step_scan_cons state true
      (false :: remaining) output)
  have h2 := evalsToInTime_one machine.step
    (step_second_marker (some true) remaining output)
  have h3 := evalsToInTime_one machine.step
    (step_emitThird (some false) remaining output)
  have h4 := evalsToInTime_one machine.step
    (step_emitSecond (some false) remaining
      (true :: output))
  have h5 := evalsToInTime_one machine.step
    (step_emitFirst (some false) remaining
      (true :: true :: output))
  have h12 := StateTransition.EvalsToInTime.trans
    machine.step 1 1
    (cfg .scan state
      (true :: false :: remaining) output)
    (cfg .second (some true)
      (false :: remaining) output)
    (some (cfg .emitThird (some false)
      remaining output)) h1 h2
  have h123 := StateTransition.EvalsToInTime.trans
    machine.step 2 1
    (cfg .scan state
      (true :: false :: remaining) output)
    (cfg .emitThird (some false)
      remaining output)
    (some (cfg .emitSecond (some false)
      remaining (true :: output))) h12 h3
  have h1234 := StateTransition.EvalsToInTime.trans
    machine.step 3 1
    (cfg .scan state
      (true :: false :: remaining) output)
    (cfg .emitSecond (some false)
      remaining (true :: output))
    (some (cfg .emitFirst (some false)
      remaining (true :: true :: output))) h123 h4
  simpa using StateTransition.EvalsToInTime.trans
    machine.step 4 1
    (cfg .scan state
      (true :: false :: remaining) output)
    (cfg .emitFirst (some false)
      remaining (true :: true :: output))
    (some (cfg .scan (some false) remaining
      (false :: true :: true :: output))) h1234 h5

/-- The final framed token `11` ends the machine. -/
def finish_evalsInTime (state : Option Bool)
    (output : List Bool) :
    StateTransition.EvalsToInTime machine.step
      (cfg .scan state [true, true] output)
      (some (Turing.haltList machine output)) 2 := by
  have h1 := evalsToInTime_one machine.step
    (step_scan_cons state true [true] output)
  have h2 := evalsToInTime_one machine.step
    (step_second_finish (some true) output)
  simpa using StateTransition.EvalsToInTime.trans
    machine.step 1 1
    (cfg .scan state [true, true] output)
    (cfg .second (some true) [true] output)
    (some (Turing.haltList machine output)) h1 h2

private theorem publicBits_commute (count : ℕ) :
    publicBits count ++ [false, true, true] =
      [false, true, true] ++ publicBits count := by
  induction count with
  | zero => rfl
  | succ count ih =>
      simpa [publicBits, List.replicate_succ,
        List.append_assoc] using
        congrArg (fun bits =>
          [false, true, true] ++ bits) ih

/-- Exact run over an arbitrary number of framed unit markers and
their final `11` token. -/
@[no_expose]
def markers_evalsInTime (count : ℕ)
    (state : Option Bool) (output : List Bool) :
    StateTransition.EvalsToInTime machine.step
      (cfg .scan state
        (markerBits count ++ [true, true]) output)
      (some (Turing.haltList machine
        (publicBits count ++ output)))
      (5 * count + 2) := by
  induction count generalizing state output with
  | zero =>
      simpa [markerBits, publicBits] using
        (finish_evalsInTime state output)
  | succ count ih =>
      have hblock := block_evalsInTime state
        (markerBits count ++ [true, true]) output
      have hrest := ih (some false)
        (false :: true :: true :: output)
      have h := StateTransition.EvalsToInTime.trans
        machine.step 5 (5 * count + 2)
        (cfg .scan state
          (true :: false ::
            (markerBits count ++ [true, true])) output)
        (cfg .scan (some false)
          (markerBits count ++ [true, true])
          (false :: true :: true :: output))
        (some (Turing.haltList machine
          (publicBits count ++
            false :: true :: true :: output)))
        hblock hrest
      convert h using 1
      · simp [markerBits, List.replicate_succ]
      · simpa [publicBits, List.replicate_succ,
          List.append_assoc] using
          congrArg (fun bits =>
            Turing.haltList machine (bits ++ output))
            (publicBits_commute count).symm

/-- The reverse finite machine prints the exact bitized public unary
word from the structured framed unary count. -/
@[no_expose]
def transcode_evalsInTime (count : ℕ) :
    StateTransition.EvalsToInTime machine.step
      (Turing.initList machine
        (unaryNatBitEncoding.encode count))
      (some (Turing.haltList machine
        (ThreeCNF.bitizedUnaryCountEncoding.encode count)))
      (5 * count + 2) := by
  have h := markers_evalsInTime count none []
  convert h using 1
  · simp [initList_eq_cfg, markerBits_encode]
  · simp [publicBits_encode]

/-- Linear-time reverse transcoder. -/
noncomputable def framedToPublicWitness :
    Turing.TM2ComputableInPolyTime
      unaryNatBitEncoding.encode
      ThreeCNF.bitizedUnaryCountEncoding.encode
      (id : ℕ → ℕ) where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C 3 * Polynomial.X
  outputsFun count := by
    unfold Turing.TM2OutputsInTime
    have hsize :
        (unaryNatBitEncoding.encode count).length =
          2 * (count + 1) :=
      unaryNatBitEncoding_size count
    have htime : 5 * count + 2 ≤
        (Polynomial.C 3 * Polynomial.X).eval
          (unaryNatBitEncoding.encode count).length := by
      simp [hsize, Polynomial.eval_mul]
      omega
    simpa using
      (Undec.Core.Holant.Complexity.TM2Run.EvalsToInTime.mono
        (transcode_evalsInTime count) htime)

/-- Structured reusable reverse converter. -/
noncomputable def toPublic :
    Program ℕ ℕ unaryNatBitEncoding
      ThreeCNF.bitizedUnaryCountEncoding :=
  Program.ofPolytime unaryNatBitEncoding
    ThreeCNF.bitizedUnaryCountEncoding id
    ⟨framedToPublicWitness⟩

@[simp] theorem toPublic_run (count : ℕ) :
    toPublic.run count = count := rfl

end FramedToPublic

/-- Add two source-paid public unary width fields and return the exact
public unary word for their sum. -/
noncomputable def addPublicUnary :
    Program (ℕ × ℕ) ℕ
      (prodBitEncoding
        ThreeCNF.bitizedUnaryCountEncoding
        ThreeCNF.bitizedUnaryCountEncoding)
      ThreeCNF.bitizedUnaryCountEncoding :=
  FramedToPublic.toPublic.comp
    (addUnary.comp (toFramed.parallel toFramed))

@[simp] theorem addPublicUnary_run (first second : ℕ) :
    addPublicUnary.run (first, second) =
      first + second := by
  simp [addPublicUnary]

end Undec.Core.Holant.Problem.PublicUnaryCount
