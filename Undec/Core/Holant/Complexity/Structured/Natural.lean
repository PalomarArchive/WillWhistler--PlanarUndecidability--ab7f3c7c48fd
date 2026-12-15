module

public import Undec.Core.Holant.Complexity.Structured.Definition
public import Undec.Core.Holant.Complexity.Structured.Constant
public import Undec.Core.Holant.Complexity.Structured.Finite
public import Undec.Core.Holant.Complexity.Structured.ProductRouting
public import Undec.Core.Holant.Complexity.TM2.Natural
public import Undec.Core.Holant.Complexity.TM2.NaturalAddition
public import Undec.Core.Holant.Complexity.TM2.NaturalAttachmentReflection
public import Undec.Core.Holant.Complexity.TM2.NaturalComparison
public import Undec.Core.Holant.Complexity.TM2.NaturalCompressOne
public import Undec.Core.Holant.Complexity.TM2.NaturalGuardedReflection
public import Undec.Core.Holant.Complexity.TM2.NaturalSubtraction

/-!
# Structured canonical binary-natural primitives

Registration of independently proved parity, division-by-two, `2n+1`,
addition, strict-comparison, and truncated-subtraction machines at the
proof-carrying structured-program interface, together with the
data-retaining guarded reflection and complete parity-tagged attachment
reflection required by unchecked boundary syntax.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.Structured

/-- Proof-carrying canonical binary parity. -/
def parity :
    Program ℕ Bool natBitEncoding boolBitEncoding where
  run := TM2Natural.parity
  outputSize :=
    TM2Natural.parity_polynomialOutputSize
  polytime :=
    TM2Natural.parity_polytime

@[simp]
theorem parity_run
    (value : ℕ) :
    parity.run value =
      decide (value % 2 = 1) :=
  rfl

/-- Proof-carrying canonical binary division by two. -/
def divTwo :
    Program ℕ ℕ natBitEncoding natBitEncoding where
  run value := value / 2
  outputSize :=
    TM2Natural.divTwo_polynomialOutputSize
  polytime :=
    TM2Natural.divTwo_polytime

@[simp]
theorem divTwo_run
    (value : ℕ) :
    divTwo.run value = value / 2 :=
  rfl

/-- Proof-carrying canonical binary operation `n ↦ 2n+1`. -/
def twoMulAddOne :
    Program ℕ ℕ natBitEncoding natBitEncoding where
  run value := 2 * value + 1
  outputSize :=
    TM2Natural.twoMulAddOne_polynomialOutputSize
  polytime :=
    TM2Natural.twoMulAddOne_polytime

@[simp]
theorem twoMulAddOne_run
    (value : ℕ) :
    twoMulAddOne.run value = 2 * value + 1 :=
  rfl

/-- Proof-carrying strict comparison of two canonical binary naturals. -/
def lessThan :
    Program (ℕ × ℕ) Bool
      (prodBitEncoding natBitEncoding natBitEncoding)
      boolBitEncoding where
  run := TM2NaturalComparison.lessThan
  outputSize :=
    TM2NaturalComparison.lessThan_polynomialOutputSize
  polytime :=
    TM2NaturalComparison.lessThan_polytime

@[simp]
theorem lessThan_run
    (first second : ℕ) :
    lessThan.run (first, second) =
      decide (first < second) :=
  rfl

/-- Proof-carrying equality test for two canonical binary naturals.

Equality is derived visibly from the two strict comparisons: neither
`first < second` nor `second < first` holds exactly when the values agree.
-/
noncomputable def equal :
    Program (ℕ × ℕ) Bool
      (prodBitEncoding natBitEncoding natBitEncoding)
      boolBitEncoding := by
  let reversed :
      Program (ℕ × ℕ) Bool
        (prodBitEncoding natBitEncoding natBitEncoding)
        boolBitEncoding :=
    lessThan.comp
      (swapProduct natBitEncoding natBitEncoding)
  let comparisons :
      Program (ℕ × ℕ) (Bool × Bool)
        (prodBitEncoding natBitEncoding natBitEncoding)
        (prodBitEncoding boolBitEncoding boolBitEncoding) :=
    lessThan.fanout reversed
  let neither :
      Program (Bool × Bool) Bool
        (prodBitEncoding boolBitEncoding boolBitEncoding)
        boolBitEncoding :=
    ofFiniteDomain
      (prodBitEncoding boolBitEncoding boolBitEncoding)
      boolBitEncoding
      (fun result => decide (result = (false, false)))
  exact
    (neither.comp comparisons).transport
      (fun input => decide (input.1 = input.2))
      (fun input => by
        rcases input with ⟨first, second⟩
        by_cases hforward : first < second
        · have hne : first ≠ second := by omega
          simp [neither, comparisons, reversed,
            hforward, hne]
        · by_cases hbackward : second < first
          · have hne : first ≠ second := by omega
            simp [neither, comparisons, reversed,
              hforward, hbackward, hne]
          · have hequal : first = second := by omega
            simp [neither, comparisons, reversed,
              hequal])

@[simp]
theorem equal_run
    (first second : ℕ) :
    equal.run (first, second) =
      decide (first = second) :=
  rfl

/-- Proof-carrying compression of an old index after deleting one
position. -/
def compressOne :
    Program (ℕ × ℕ) ℕ
      (prodBitEncoding natBitEncoding natBitEncoding)
      natBitEncoding where
  run := TM2NaturalCompressOne.compressOne
  outputSize :=
    TM2NaturalCompressOne.compressOne_polynomialOutputSize
  polytime :=
    TM2NaturalCompressOne.compressOne_polytime

@[simp]
theorem compressOne_run
    (removed index : ℕ) :
    compressOne.run (removed, index) =
      Undec.Core.Holant.Encoding.IndexRemoval.compressOne
        removed index :=
  rfl

/-- Proof-carrying canonical natural addition with a fixed incoming carry. -/
def addWithCarry
    (incomingCarry : Bool) :
    Program (ℕ × ℕ) ℕ
      (prodBitEncoding natBitEncoding natBitEncoding)
      natBitEncoding where
  run :=
    TM2NaturalAddition.addWithCarry incomingCarry
  outputSize :=
    TM2NaturalAddition.addWithCarry_polynomialOutputSize
      incomingCarry
  polytime :=
    TM2NaturalAddition.addWithCarry_polytime
      incomingCarry

@[simp]
theorem addWithCarry_run
    (incomingCarry : Bool)
    (first second : ℕ) :
    (addWithCarry incomingCarry).run
        (first, second) =
      first + second + incomingCarry.toNat :=
  rfl

/-- Proof-carrying ordinary natural addition. -/
def add :
    Program (ℕ × ℕ) ℕ
      (prodBitEncoding natBitEncoding natBitEncoding)
      natBitEncoding :=
  addWithCarry false

/-- Proof-carrying natural addition with one extra unit. -/
def addOne :
    Program (ℕ × ℕ) ℕ
      (prodBitEncoding natBitEncoding natBitEncoding)
      natBitEncoding :=
  addWithCarry true

@[simp]
theorem add_run
    (first second : ℕ) :
    add.run (first, second) =
      first + second := by
  simp [add]

@[simp]
theorem addOne_run
    (first second : ℕ) :
    addOne.run (first, second) =
      first + second + 1 := by
  simp [addOne]

/-- Proof-carrying canonical natural successor.  This is the ordinary
addition-with-carry client supplied with a visibly fixed zero second
operand. -/
noncomputable def successor :
    Program ℕ ℕ natBitEncoding natBitEncoding := by
  let zero :=
    constant natBitEncoding natBitEncoding 0
  exact
    (addOne.comp
      ((Program.identity natBitEncoding).fanout
        zero)).transport
      Nat.succ
      (fun value => by
        simp [zero, Nat.succ_eq_add_one])

@[simp]
theorem successor_run
    (value : ℕ) :
    successor.run value = value + 1 :=
  rfl

/-- Proof-carrying truncated subtraction with a fixed incoming borrow. -/
def subtractWithBorrow
    (incomingBorrow : Bool) :
    Program (ℕ × ℕ) ℕ
      (prodBitEncoding natBitEncoding natBitEncoding)
      natBitEncoding where
  run :=
    TM2NaturalSubtraction.subtractWithBorrow
      incomingBorrow
  outputSize :=
    TM2NaturalSubtraction.subtractWithBorrow_polynomialOutputSize
      incomingBorrow
  polytime :=
    TM2NaturalSubtraction.subtractWithBorrow_polytime
      incomingBorrow

@[simp]
theorem subtractWithBorrow_run
    (incomingBorrow : Bool)
    (first second : ℕ) :
    (subtractWithBorrow incomingBorrow).run
        (first, second) =
      first - (second + incomingBorrow.toNat) :=
  rfl

/-- Proof-carrying ordinary truncated subtraction. -/
def subtract :
    Program (ℕ × ℕ) ℕ
      (prodBitEncoding natBitEncoding natBitEncoding)
      natBitEncoding :=
  subtractWithBorrow false

/-- Proof-carrying subtraction of the successor of the second input. -/
def subtractSucc :
    Program (ℕ × ℕ) ℕ
      (prodBitEncoding natBitEncoding natBitEncoding)
      natBitEncoding :=
  subtractWithBorrow true

@[simp]
theorem subtract_run
    (first second : ℕ) :
    subtract.run (first, second) =
      first - second := by
  simp [subtract]

@[simp]
theorem subtractSucc_run
    (first second : ℕ) :
    subtractSucc.run (first, second) =
      first - (second + 1) := by
  simp [subtractSucc]

/-- Proof-carrying guarded reflection below an exclusive natural bound. -/
def guardedReflect :
    Program (ℕ × ℕ) ℕ
      (prodBitEncoding natBitEncoding natBitEncoding)
      natBitEncoding where
  run := TM2NaturalGuardedReflection.guardedReflect
  outputSize :=
    TM2NaturalGuardedReflection.guardedReflect_polynomialOutputSize
  polytime :=
    TM2NaturalGuardedReflection.guardedReflect_polytime

@[simp]
theorem guardedReflect_run
    (bound value : ℕ) :
    guardedReflect.run (bound, value) =
      if value < bound then
        bound - 1 - value
      else
        value :=
  rfl

/-- Proof-carrying reflection of one parity-tagged natural attachment. -/
def reflectAttachment :
    Program (ℕ × ℕ) ℕ
      (prodBitEncoding natBitEncoding natBitEncoding)
      natBitEncoding where
  run :=
    TM2NaturalAttachmentReflection.reflectAttachment
  outputSize :=
    TM2NaturalAttachmentReflection.reflectAttachment_polynomialOutputSize
  polytime :=
    TM2NaturalAttachmentReflection.reflectAttachment_polytime

@[simp]
theorem reflectAttachment_run
    (boundaryCount entry : ℕ) :
    reflectAttachment.run (boundaryCount, entry) =
      if entry % 2 = 1 then
        2 *
            TM2NaturalGuardedReflection.guardedReflect
              (boundaryCount, entry / 2) +
          1
      else
        entry :=
  rfl

end Undec.Core.Holant.Complexity.Structured
