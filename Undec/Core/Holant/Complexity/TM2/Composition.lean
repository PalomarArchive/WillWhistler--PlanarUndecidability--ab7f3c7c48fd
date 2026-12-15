module

public import Undec.Core.Holant.Complexity.BitModel
public import Undec.Core.Holant.Complexity.PolynomialBound
public import Undec.Core.Holant.Complexity.TM2.Transfer

/-!
# Size-aware polynomial-time composition for TM2 machines

This module transports complete runs through the two disjoint machine
embeddings, composes them with the independently audited linear transfer,
and packages the resulting finite machine under Undec.Core.Holant's standard
`PolytimeComputable` endpoint.

The public theorem requires an explicit polynomial bound on the
intermediate encoding length.  This is the precise size premise needed to
bound both the transfer and the second machine's running time.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2Composition

open Turing

/-- Pointwise simulation of successful steps transports every fixed-length
successful iteration. -/
theorem iterate_simulation
    {sourceState targetState : Type}
    (source :
      sourceState → Option sourceState)
    (target :
      targetState → Option targetState)
    (embed : sourceState → targetState)
    (stepSimulation :
      ∀ {start finish},
        source start = some finish →
          target (embed start) =
            some (embed finish))
    {steps : ℕ}
    {start finish : sourceState}
    (run :
      (flip bind source)^[steps] start =
        some finish) :
    (flip bind target)^[steps] (embed start) =
      some (embed finish) := by
  induction steps generalizing start with
  | zero =>
      simp only [Function.iterate_zero_apply] at run ⊢
      cases Option.some.inj run
      rfl
  | succ steps induction =>
      rw [Function.iterate_succ_apply] at run ⊢
      change
        (flip bind source)^[steps]
            (source start) =
          some finish at run
      change
        (flip bind target)^[steps]
            (target (embed start)) =
          some (embed finish)
      cases hstep : source start with
      | none =>
          rw [hstep] at run
          have fixed :
              flip bind source none = none :=
            rfl
          rw [Function.iterate_fixed
            fixed steps] at run
          cases run
      | some next =>
          rw [stepSimulation hstep]
          apply induction
          rwa [hstep] at run

/-- Fixed-time iteration transport preserves the original upper bound
verbatim. -/
def transportEvalsToInTime
    {sourceState targetState : Type}
    (source :
      sourceState → Option sourceState)
    (target :
      targetState → Option targetState)
    (embed : sourceState → targetState)
    (stepSimulation :
      ∀ {start finish},
        source start = some finish →
          target (embed start) =
            some (embed finish))
    {start finish : sourceState}
    {time : ℕ}
    (run :
      StateTransition.EvalsToInTime
        source start (some finish) time) :
    StateTransition.EvalsToInTime
      target (embed start)
      (some (embed finish)) time where
  steps := run.steps
  evals_in_steps :=
    iterate_simulation source target embed
      stepSimulation run.evals_in_steps
  steps_le_m := run.steps_le_m

/-- A bounded run may be widened to any larger public time bound without
changing its actual execution trace. -/
def widenEvalsToInTime
    {state : Type}
    {transition :
      state → Option state}
    {start : state}
    {finish : Option state}
    {firstBound secondBound : ℕ}
    (run :
      StateTransition.EvalsToInTime
        transition start finish firstBound)
    (hle : firstBound ≤ secondBound) :
    StateTransition.EvalsToInTime
      transition start finish secondBound where
  steps := run.steps
  evals_in_steps := run.evals_in_steps
  steps_le_m :=
    run.steps_le_m.trans hle

namespace Simulation

variable {inputAlphabet middleAlphabet outputAlphabet : Type}
variable
    (first : Turing.TM2ComputableAux
      inputAlphabet middleAlphabet)
    (second : Turing.TM2ComputableAux
      middleAlphabet outputAlphabet)

/-- Every successful first-machine step is simulated by exactly one
combined-machine step. -/
theorem first_step
    {configuration next :
      Turing.TM2.Cfg first.tm.Γ
        first.tm.Λ first.tm.σ}
    (step :
      first.tm.step configuration =
        some next) :
    (Transfer.machine first second).step
        (Layout.liftFirstCfg first second
          configuration) =
      some
        (Layout.liftFirstCfg first second
          next) := by
  cases configuration with
  | mk label state sourceStacks =>
      cases label with
      | none =>
          simp [Turing.FinTM2.step,
            Turing.TM2.step] at step
      | some label =>
          unfold Turing.FinTM2.step at step
          change
            Turing.TM2.step
                (Layout.program first second
                  (Transfer.program first second))
                (Layout.liftFirstCfg first second
                  { l := some label
                    var := state
                    stk := sourceStacks }) =
              some
                (Layout.liftFirstCfg first second
                  next)
          rw [Layout.step_liftFirst_some
            first second
            (Transfer.program first second)
            label state sourceStacks]
          rw [step]
          rfl

/-- Every successful second-machine step is simulated by exactly one
combined-machine step. -/
theorem second_step
    {configuration next :
      Turing.TM2.Cfg second.tm.Γ
        second.tm.Λ second.tm.σ}
    (step :
      second.tm.step configuration =
        some next) :
    (Transfer.machine first second).step
        (Layout.liftSecondCfg first second
          configuration) =
      some
        (Layout.liftSecondCfg first second
          next) := by
  unfold Turing.FinTM2.step at step
  change
    Turing.TM2.step
        (Layout.program first second
          (Transfer.program first second))
        (Layout.liftSecondCfg first second
          configuration) =
      some
        (Layout.liftSecondCfg first second
          next)
  rw [Layout.step_liftSecond
    first second
    (Transfer.program first second)
    configuration]
  rw [step]
  rfl

/-- Transport a complete bounded first-machine run through the first
embedding. -/
def first_evalsInTime
    {start finish :
      Turing.TM2.Cfg first.tm.Γ
        first.tm.Λ first.tm.σ}
    {time : ℕ}
    (run :
      StateTransition.EvalsToInTime
        first.tm.step start
        (some finish) time) :
    StateTransition.EvalsToInTime
      (Transfer.machine first second).step
      (Layout.liftFirstCfg first second start)
      (some
        (Layout.liftFirstCfg first second finish))
      time :=
  transportEvalsToInTime
    first.tm.step
    (Transfer.machine first second).step
    (Layout.liftFirstCfg first second)
    (first_step first second)
    run

/-- Transport a complete bounded second-machine run through the second
embedding. -/
def second_evalsInTime
    {start finish :
      Turing.TM2.Cfg second.tm.Γ
        second.tm.Λ second.tm.σ}
    {time : ℕ}
    (run :
      StateTransition.EvalsToInTime
        second.tm.step start
        (some finish) time) :
    StateTransition.EvalsToInTime
      (Transfer.machine first second).step
      (Layout.liftSecondCfg first second start)
      (some
        (Layout.liftSecondCfg first second finish))
      time :=
  transportEvalsToInTime
    second.tm.step
    (Transfer.machine first second).step
    (Layout.liftSecondCfg first second)
    (second_step first second)
    run

end Simulation

/-- Polynomial time bound for the composed machine: second-machine time at
the intermediate majorant, linear transfer time at that majorant, then
first-machine time. -/
noncomputable def compositionTime
    (firstTime secondTime intermediateBound :
      Polynomial ℕ) :
    Polynomial ℕ :=
  secondTime.comp intermediateBound +
    (Polynomial.C 4 * intermediateBound +
      Polynomial.C 2) +
    firstTime

@[simp]
theorem compositionTime_eval
    (firstTime secondTime intermediateBound :
      Polynomial ℕ)
    (inputLength : ℕ) :
    (compositionTime firstTime secondTime
        intermediateBound).eval inputLength =
      secondTime.eval
          (intermediateBound.eval inputLength) +
        (4 * intermediateBound.eval inputLength + 2) +
        firstTime.eval inputLength := by
  simp [compositionTime]

/-- Concrete finite-machine witness underlying the public
output-size-aware composition theorem. -/
noncomputable def composeWitness
    {Input Middle Output InputAlphabet MiddleAlphabet OutputAlphabet : Type}
    (inputEncode : Input → List InputAlphabet)
    (middleEncode : Middle → List MiddleAlphabet)
    (outputEncode : Output → List OutputAlphabet)
    (firstFunction : Input → Middle)
    (secondFunction : Middle → Output)
    (first :
      Turing.TM2ComputableInPolyTime
        inputEncode
        middleEncode
        firstFunction)
    (second :
      Turing.TM2ComputableInPolyTime
        middleEncode
        outputEncode
        secondFunction)
    (intermediateBound : Polynomial ℕ)
    (intermediate_le :
      ∀ input,
        (middleEncode
            (firstFunction input)).length ≤
          intermediateBound.eval
            (inputEncode input).length) :
    Turing.TM2ComputableInPolyTime
      inputEncode
      outputEncode
      (secondFunction ∘ firstFunction) := by
  let firstAux :=
    first.toTM2ComputableAux
  let secondAux :=
    second.toTM2ComputableAux
  refine
    { tm :=
        Transfer.machine firstAux secondAux
      inputAlphabet :=
        first.inputAlphabet
      outputAlphabet :=
        second.outputAlphabet
      time :=
        compositionTime first.time second.time
          intermediateBound
      outputsFun := ?_ }
  intro input
  let inputWord :=
    List.map first.inputAlphabet.invFun
      (inputEncode input)
  let middleWord :=
    middleEncode
      (firstFunction input)
  let firstOutputWord :=
    List.map first.outputAlphabet.invFun
      middleWord
  let secondInputWord :=
    List.map second.inputAlphabet.invFun
      middleWord
  let outputWord :=
    List.map second.outputAlphabet.invFun
      (outputEncode
        (secondFunction
          (firstFunction input)))
  have firstRun :
      StateTransition.EvalsToInTime
        first.tm.step
        (Turing.initList first.tm inputWord)
        (some
          (Turing.haltList first.tm
            firstOutputWord))
        (first.time.eval
          (inputEncode input).length) := by
    simpa only [Turing.TM2OutputsInTime,
      Option.map_some] using
      (first.outputsFun input)
  have liftedFirst :
      StateTransition.EvalsToInTime
        (Transfer.machine firstAux secondAux).step
        (Layout.liftFirstCfg firstAux secondAux
          (Turing.initList first.tm inputWord))
        (some
          (Layout.liftFirstCfg firstAux secondAux
            (Turing.haltList first.tm
              firstOutputWord)))
        (first.time.eval
          (inputEncode input).length) :=
    Simulation.first_evalsInTime
      firstAux secondAux firstRun
  have transferRun :
      StateTransition.EvalsToInTime
        (Transfer.machine firstAux secondAux).step
        (Layout.liftFirstCfg firstAux secondAux
          (Turing.haltList first.tm
            firstOutputWord))
        (some
          (Layout.liftSecondCfg firstAux secondAux
            (Turing.initList second.tm
              secondInputWord)))
        (4 * middleWord.length + 2) := by
    simpa [firstAux, secondAux,
      firstOutputWord, secondInputWord,
      List.map_map, Function.comp_def] using
      (Transfer.lifted_halt_to_lifted_init
        firstAux secondAux firstOutputWord)
  have secondRun :
      StateTransition.EvalsToInTime
        second.tm.step
        (Turing.initList second.tm
          secondInputWord)
        (some
          (Turing.haltList second.tm
            outputWord))
        (second.time.eval middleWord.length) := by
    simpa only [Turing.TM2OutputsInTime,
      Option.map_some] using
      (second.outputsFun
        (firstFunction input))
  have liftedSecond :
      StateTransition.EvalsToInTime
        (Transfer.machine firstAux secondAux).step
        (Layout.liftSecondCfg firstAux secondAux
          (Turing.initList second.tm
            secondInputWord))
        (some
          (Layout.liftSecondCfg firstAux secondAux
            (Turing.haltList second.tm
              outputWord)))
        (second.time.eval middleWord.length) :=
    Simulation.second_evalsInTime
      firstAux secondAux secondRun
  have firstThenTransfer :=
    StateTransition.EvalsToInTime.trans
      (Transfer.machine firstAux secondAux).step
      (first.time.eval
        (inputEncode input).length)
      (4 * middleWord.length + 2)
      (Layout.liftFirstCfg firstAux secondAux
        (Turing.initList first.tm inputWord))
      (Layout.liftFirstCfg firstAux secondAux
        (Turing.haltList first.tm
          firstOutputWord))
      (some
        (Layout.liftSecondCfg firstAux secondAux
          (Turing.initList second.tm
            secondInputWord)))
      liftedFirst transferRun
  have complete :=
    StateTransition.EvalsToInTime.trans
      (Transfer.machine firstAux secondAux).step
      ((4 * middleWord.length + 2) +
        first.time.eval
          (inputEncode input).length)
      (second.time.eval middleWord.length)
      (Layout.liftFirstCfg firstAux secondAux
        (Turing.initList first.tm inputWord))
      (Layout.liftSecondCfg firstAux secondAux
        (Turing.initList second.tm
          secondInputWord))
      (some
        (Layout.liftSecondCfg firstAux secondAux
          (Turing.haltList second.tm
            outputWord)))
      firstThenTransfer liftedSecond
  have middleLength_le :
      middleWord.length ≤
        intermediateBound.eval
          (inputEncode input).length := by
    simpa [middleWord] using
      intermediate_le input
  have time_le :
      second.time.eval middleWord.length +
            ((4 * middleWord.length + 2) +
              first.time.eval
                (inputEncode input).length) ≤
        (compositionTime first.time second.time
            intermediateBound).eval
          (inputEncode input).length := by
    rw [compositionTime_eval]
    have secondTime_le :
        second.time.eval middleWord.length ≤
          second.time.eval
            (intermediateBound.eval
              (inputEncode input).length) :=
      polynomial_eval_mono second.time
        middleLength_le
    omega
  have widened :=
    widenEvalsToInTime complete time_le
  unfold Turing.TM2OutputsInTime
  simp only [Option.map_some]
  change
    StateTransition.EvalsToInTime
      (Transfer.machine firstAux secondAux).step
      (Turing.initList
        (Transfer.machine firstAux secondAux)
        inputWord)
      (some
        (Turing.haltList
          (Transfer.machine firstAux secondAux)
          outputWord))
      ((compositionTime first.time second.time
        intermediateBound).eval
          (inputEncode input).length)
  rw [Layout.initList_machine
    firstAux secondAux
    (Transfer.program firstAux secondAux)
    inputWord]
  rw [Layout.haltList_machine
    firstAux secondAux
    (Transfer.program firstAux secondAux)
    outputWord]
  exact widened

end Undec.Core.Holant.Complexity.TM2Composition

namespace Undec.Core.Holant.Complexity

/-- Standard TM2 polynomial-time machines compose over arbitrary finite
alphabets once the intermediate word has a polynomial length bound. The
encoding functions need no decoders. -/
theorem tm2Polytime_comp_of_output_length
    {Input Middle Output InputAlphabet MiddleAlphabet OutputAlphabet : Type}
    {inputEncode : Input → List InputAlphabet}
    {middleEncode : Middle → List MiddleAlphabet}
    {outputEncode : Output → List OutputAlphabet}
    {firstFunction : Input → Middle}
    {secondFunction : Middle → Output}
    (first : Nonempty
      (Turing.TM2ComputableInPolyTime inputEncode middleEncode
        firstFunction))
    (second : Nonempty
      (Turing.TM2ComputableInPolyTime middleEncode outputEncode
        secondFunction))
    (intermediateBound : Polynomial ℕ)
    (intermediate_le : ∀ input,
      (middleEncode (firstFunction input)).length ≤
        intermediateBound.eval (inputEncode input).length) :
    Nonempty
      (Turing.TM2ComputableInPolyTime inputEncode outputEncode
        (secondFunction ∘ firstFunction)) := by
  obtain ⟨first⟩ := first
  obtain ⟨second⟩ := second
  exact ⟨TM2Composition.composeWitness inputEncode middleEncode
    outputEncode firstFunction secondFunction first second
    intermediateBound intermediate_le⟩

/-- Polynomial-time standard-machine functions compose once the
intermediate encoded output has an explicit polynomial size bound. -/
theorem PolytimeComputable.comp
    {Input Middle Output : Type}
    {inputEncoding : BitEncoding Input}
    {middleEncoding : BitEncoding Middle}
    {outputEncoding : BitEncoding Output}
    {firstFunction : Input → Middle}
    {secondFunction : Middle → Output}
    (second :
      PolytimeComputable
        middleEncoding outputEncoding
        secondFunction)
    (first :
      PolytimeComputable
        inputEncoding middleEncoding
        firstFunction)
    (middleSize :
      PolynomialOutputSize
        inputEncoding middleEncoding
        firstFunction) :
    PolytimeComputable
      inputEncoding outputEncoding
      (secondFunction ∘ firstFunction) := by
  rcases first with ⟨first⟩
  rcases second with ⟨second⟩
  rcases middleSize.exists_polynomial_majorant with
    ⟨intermediateBound, intermediate_le⟩
  exact
    ⟨TM2Composition.composeWitness
      inputEncoding.encode middleEncoding.encode outputEncoding.encode
      firstFunction secondFunction
      first second intermediateBound
      intermediate_le⟩

end Undec.Core.Holant.Complexity
