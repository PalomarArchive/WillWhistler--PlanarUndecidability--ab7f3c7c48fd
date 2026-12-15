module

public import Undec.Core.Holant.Complexity.BitModel
public import Undec.Core.Holant.Complexity.TM2.Run
public import Undec.Core.Holant.Encoding.Product

/-!
# Finite host for defaulting an encoded option

For a fixed default value, this machine computes

```text
none   ↦ default
some x ↦ x.
```

The `some` payload remains opaque.  The fixed default word is represented
by a finite suffix table in control, so the machine is finite even when the
semantic value type itself is infinite.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2OptionDefault

open Turing

/-- Semantic option default. -/
def getD {α : Type}
    (default : α) (value : Option α) : α :=
  value.getD default

/-- All suffixes of the reversed fixed default word. -/
def defaultSuffixes
    (defaultWord : List Bool) :
    Finset (List Bool) :=
  defaultWord.reverse.tails.toFinset

/-- Finite writer state for the fixed default word. -/
abbrev DefaultSuffix
    (defaultWord : List Bool) :=
  ↥(defaultSuffixes defaultWord)

/-- The complete reversed default word is a writer state. -/
def initialDefaultSuffix
    (defaultWord : List Bool) :
    DefaultSuffix defaultWord :=
  ⟨defaultWord.reverse, by
    simp [defaultSuffixes]⟩

/-- The default suffix table is closed under deleting its head. -/
theorem tail_mem_defaultSuffixes
    (defaultWord suffix : List Bool)
    (hsuffix :
      suffix ∈ defaultSuffixes defaultWord) :
    suffix.tail ∈ defaultSuffixes defaultWord := by
  simp only [defaultSuffixes,
    List.mem_toFinset, List.mem_tails] at hsuffix ⊢
  exact (List.tail_suffix suffix).trans hsuffix

/-- Delete the next fixed-writer bit. -/
def tailDefaultSuffix
    (defaultWord : List Bool)
    (suffix : DefaultSuffix defaultWord) :
    DefaultSuffix defaultWord :=
  ⟨suffix.val.tail,
    tail_mem_defaultSuffixes
      defaultWord suffix.val suffix.property⟩

inductive Stack
  | input
  | reverse
  | output
  deriving DecidableEq

instance : Fintype Stack where
  elems := {.input, .reverse, .output}
  complete stack := by
    cases stack <;> simp

inductive BaseLabel
  | tag
  | reverseSome
  | emitSome
  deriving DecidableEq

instance : Fintype BaseLabel where
  elems := {.tag, .reverseSome, .emitSome}
  complete label := by
    cases label <;> simp

/-- Ordinary phases or a finite fixed-default writer state. -/
abbrev Label
    (defaultWord : List Bool) :=
  BaseLabel ⊕ DefaultSuffix defaultWord

abbrev State := Option Bool

/-- Option-default machine for one fixed encoded default word. -/
abbrev machine
    (defaultWord : List Bool) :
    Turing.FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ _ := Bool
  Λ := Label defaultWord
  main := .inl .tag
  σ := State
  initialState := none
  m
    | .inl .tag =>
        .pop .input (fun _ value => value)
          (.branch Option.isSome
            (.branch (fun state => state.getD false)
              (.goto fun _ => .inl .reverseSome)
              (.goto fun _ =>
                .inr (initialDefaultSuffix defaultWord)))
            .halt)
    | .inl .reverseSome =>
        .pop .input (fun _ value => value)
          (.branch Option.isSome
            (.push .reverse
              (fun state => state.getD false)
              (.goto fun _ => .inl .reverseSome))
            (.goto fun _ => .inl .emitSome))
    | .inl .emitSome =>
        .pop .reverse (fun _ value => value)
          (.branch Option.isSome
            (.push .output
              (fun state => state.getD false)
              (.goto fun _ => .inl .emitSome))
            (.load (fun _ => none) .halt))
    | .inr suffix =>
        match suffix.val with
        | [] =>
            .load (fun _ => none) .halt
        | bit :: _ =>
            .push .output (fun _ => bit)
              (.goto fun _ =>
                .inr
                  (tailDefaultSuffix
                    defaultWord suffix))

def optionStacks
    (input reverse output : List Bool) :
    ∀ stack : Stack,
      List ((machine []).Γ stack)
  | .input => input
  | .reverse => reverse
  | .output => output

def baseCfg
    (defaultWord : List Bool)
    (label : BaseLabel)
    (state : State)
    (input reverse output : List Bool) :
    (machine defaultWord).Cfg where
  l := some (.inl label)
  var := state
  stk := optionStacks input reverse output

def writeCfg
    (defaultWord : List Bool)
    (suffix : DefaultSuffix defaultWord)
    (output : List Bool) :
    (machine defaultWord).Cfg where
  l := some (.inr suffix)
  var := some false
  stk := optionStacks [] [] output

end Undec.Core.Holant.Complexity.TM2OptionDefault
