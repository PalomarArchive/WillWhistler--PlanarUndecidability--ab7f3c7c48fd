module

public import Undec.Core.Holant.Complexity.Structured.Basic
public import Undec.Core.Holant.Complexity.Structured.Product
public import Undec.Core.Holant.Complexity.Structured.ProductMap
public import Undec.Core.Holant.Complexity.TM2.ProductDuplicate
public import Undec.Core.Holant.Complexity.TM2.ProductSwap

/-!
# Structured product routing

This module supplies the cartesian data-routing operations needed to assemble
larger standard-bit programs from small audited clients:

* opaque duplication and component exchange;
* mapping either or both product components;
* fanout of two programs sharing one input; and
* both product associators.

Duplication and exchange are independently realised finite machines.
Everything else is a visible size-aware composition of those machines,
product projection, and retained-context mapping.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.Structured

/-- Duplicate one arbitrarily encoded value into a self-delimiting product. -/
noncomputable def duplicateValue
    {α : Type}
    (encoding : BitEncoding α) :
    Program α (α × α)
      encoding
      (prodBitEncoding encoding encoding) where
  run := TM2ProductDuplicate.duplicate
  outputSize :=
    TM2ProductDuplicate.duplicate_polynomialOutputSize
      encoding
  polytime :=
    TM2ProductDuplicate.duplicate_polytime encoding

@[simp]
theorem duplicateValue_run
    {α : Type}
    (encoding : BitEncoding α)
    (value : α) :
    (duplicateValue encoding).run value =
      (value, value) :=
  rfl

/-- Exchange two opaque components of a self-delimiting product. -/
noncomputable def swapProduct
    {First Second : Type}
    (firstEncoding : BitEncoding First)
    (secondEncoding : BitEncoding Second) :
    Program
      (First × Second) (Second × First)
      (prodBitEncoding firstEncoding secondEncoding)
      (prodBitEncoding secondEncoding firstEncoding) where
  run := TM2ProductSwap.swap
  outputSize :=
    TM2ProductSwap.swap_polynomialOutputSize
      firstEncoding secondEncoding
  polytime :=
    TM2ProductSwap.swap_polytime
      firstEncoding secondEncoding

@[simp]
theorem swapProduct_run
    {First Second : Type}
    (firstEncoding : BitEncoding First)
    (secondEncoding : BitEncoding Second)
    (first : First)
    (second : Second) :
    (swapProduct firstEncoding secondEncoding).run
        (first, second) =
      (second, first) :=
  rfl

namespace Program

/-- Apply a structured program to the first component while retaining the
second component literally. -/
noncomputable def mapFirst
    {Input Output Context : Type}
    {inputEncoding : BitEncoding Input}
    {outputEncoding : BitEncoding Output}
    (program :
      Program Input Output
        inputEncoding outputEncoding)
    (contextEncoding : BitEncoding Context) :
    Program
      (Input × Context) (Output × Context)
      (prodBitEncoding inputEncoding contextEncoding)
      (prodBitEncoding outputEncoding contextEncoding) :=
  ((swapProduct contextEncoding outputEncoding).comp
    ((program.mapSecond contextEncoding).comp
      (swapProduct inputEncoding contextEncoding))).transport
        (fun input => (program.run input.1, input.2))
        (fun input => by
          rcases input with ⟨value, context⟩
          rfl)

@[simp]
theorem mapFirst_run
    {Input Output Context : Type}
    {inputEncoding : BitEncoding Input}
    {outputEncoding : BitEncoding Output}
    (program :
      Program Input Output
        inputEncoding outputEncoding)
    (contextEncoding : BitEncoding Context)
    (input : Input)
    (context : Context) :
    (program.mapFirst contextEncoding).run
        (input, context) =
      (program.run input, context) :=
  rfl

/-- Apply two structured programs independently to the two components of a
product. -/
noncomputable def parallel
    {FirstInput FirstOutput SecondInput SecondOutput : Type}
    {firstInputEncoding : BitEncoding FirstInput}
    {firstOutputEncoding : BitEncoding FirstOutput}
    {secondInputEncoding : BitEncoding SecondInput}
    {secondOutputEncoding : BitEncoding SecondOutput}
    (first :
      Program FirstInput FirstOutput
        firstInputEncoding firstOutputEncoding)
    (second :
      Program SecondInput SecondOutput
        secondInputEncoding secondOutputEncoding) :
    Program
      (FirstInput × SecondInput)
      (FirstOutput × SecondOutput)
      (prodBitEncoding
        firstInputEncoding secondInputEncoding)
      (prodBitEncoding
        firstOutputEncoding secondOutputEncoding) :=
  ((second.mapSecond firstOutputEncoding).comp
    (first.mapFirst secondInputEncoding)).transport
      (fun input =>
        (first.run input.1, second.run input.2))
      (fun input => by
        rcases input with ⟨firstInput, secondInput⟩
        rfl)

@[simp]
theorem parallel_run
    {FirstInput FirstOutput SecondInput SecondOutput : Type}
    {firstInputEncoding : BitEncoding FirstInput}
    {firstOutputEncoding : BitEncoding FirstOutput}
    {secondInputEncoding : BitEncoding SecondInput}
    {secondOutputEncoding : BitEncoding SecondOutput}
    (first :
      Program FirstInput FirstOutput
        firstInputEncoding firstOutputEncoding)
    (second :
      Program SecondInput SecondOutput
        secondInputEncoding secondOutputEncoding)
    (firstInput : FirstInput)
    (secondInput : SecondInput) :
    (first.parallel second).run
        (firstInput, secondInput) =
      (first.run firstInput, second.run secondInput) :=
  rfl

/-- Run two structured programs on the same input and pair their results. -/
noncomputable def fanout
    {Input FirstOutput SecondOutput : Type}
    {inputEncoding : BitEncoding Input}
    {firstOutputEncoding : BitEncoding FirstOutput}
    {secondOutputEncoding : BitEncoding SecondOutput}
    (first :
      Program Input FirstOutput
        inputEncoding firstOutputEncoding)
    (second :
      Program Input SecondOutput
        inputEncoding secondOutputEncoding) :
    Program
      Input (FirstOutput × SecondOutput)
      inputEncoding
      (prodBitEncoding
        firstOutputEncoding secondOutputEncoding) :=
  ((first.parallel second).comp
    (duplicateValue inputEncoding)).transport
      (fun input =>
        (first.run input, second.run input))
      (fun _ => rfl)

@[simp]
theorem fanout_run
    {Input FirstOutput SecondOutput : Type}
    {inputEncoding : BitEncoding Input}
    {firstOutputEncoding : BitEncoding FirstOutput}
    {secondOutputEncoding : BitEncoding SecondOutput}
    (first :
      Program Input FirstOutput
        inputEncoding firstOutputEncoding)
    (second :
      Program Input SecondOutput
        inputEncoding secondOutputEncoding)
    (input : Input) :
    (first.fanout second).run input =
      (first.run input, second.run input) :=
  rfl

end Program

/-- Reassociate a nested product from `((A × B) × C)` to
`(A × (B × C))`. -/
noncomputable def associateRightProduct
    {A B C : Type}
    (aEncoding : BitEncoding A)
    (bEncoding : BitEncoding B)
    (cEncoding : BitEncoding C) :
    Program
      ((A × B) × C) (A × (B × C))
      (prodBitEncoding
        (prodBitEncoding aEncoding bEncoding)
        cEncoding)
      (prodBitEncoding
        aEncoding
        (prodBitEncoding bEncoding cEncoding)) := by
  let pairEncoding :=
    prodBitEncoding aEncoding bEncoding
  let getPair :=
    projectFirst pairEncoding cEncoding
  let getA :=
    (projectFirst aEncoding bEncoding).comp getPair
  let getB :=
    (projectSecond aEncoding bEncoding).comp getPair
  let getC :=
    projectSecond pairEncoding cEncoding
  let getBC :=
    getB.fanout getC
  exact
    (getA.fanout getBC).transport
      (fun input =>
        (input.1.1, (input.1.2, input.2)))
      (fun input => by
        rcases input with ⟨⟨a, b⟩, c⟩
        rfl)

@[simp]
theorem associateRightProduct_run
    {A B C : Type}
    (aEncoding : BitEncoding A)
    (bEncoding : BitEncoding B)
    (cEncoding : BitEncoding C)
    (a : A) (b : B) (c : C) :
    (associateRightProduct
      aEncoding bEncoding cEncoding).run
        ((a, b), c) =
      (a, (b, c)) :=
  rfl

/-- Reassociate a nested product from `(A × (B × C))` to
`((A × B) × C)`. -/
noncomputable def associateLeftProduct
    {A B C : Type}
    (aEncoding : BitEncoding A)
    (bEncoding : BitEncoding B)
    (cEncoding : BitEncoding C) :
    Program
      (A × (B × C)) ((A × B) × C)
      (prodBitEncoding
        aEncoding
        (prodBitEncoding bEncoding cEncoding))
      (prodBitEncoding
        (prodBitEncoding aEncoding bEncoding)
        cEncoding) := by
  let pairEncoding :=
    prodBitEncoding bEncoding cEncoding
  let getA :=
    projectFirst aEncoding pairEncoding
  let getPair :=
    projectSecond aEncoding pairEncoding
  let getB :=
    (projectFirst bEncoding cEncoding).comp getPair
  let getC :=
    (projectSecond bEncoding cEncoding).comp getPair
  let getAB :=
    getA.fanout getB
  exact
    (getAB.fanout getC).transport
      (fun input =>
        ((input.1, input.2.1), input.2.2))
      (fun input => by
        rcases input with ⟨a, b, c⟩
        rfl)

@[simp]
theorem associateLeftProduct_run
    {A B C : Type}
    (aEncoding : BitEncoding A)
    (bEncoding : BitEncoding B)
    (cEncoding : BitEncoding C)
    (a : A) (b : B) (c : C) :
    (associateLeftProduct
      aEncoding bEncoding cEncoding).run
        (a, (b, c)) =
      ((a, b), c) :=
  rfl

end Undec.Core.Holant.Complexity.Structured
