module

public import Undec.Network.BooleanTensors
public import Undec.Network.TileAlgorithm
public import Undec.Medial.CableReading

/-! Standard lettering and the selectors on two and three values. -/

@[expose] public section

namespace Undec.Lettering

open scoped BigOperators

variable {q : ℕ} {Γ : Type}

theorem standard_wordTile (deg : Fin q → Γ) (word : List (Fin q)) :
    BooleanTensors.tensor Qbar (BooleanTensors.wordGate word) = (standard q deg).tile word.get := by
  apply congrArg (Signature.mk word.length (K := Qbar) (d := q))
  funext a
  have eq : List.ofFn a = word ↔ ∀ i, a i = word.get i := by
    constructor
    · intro h
      exact congrFun (List.ofFn_inj.mp (h.trans (List.ofFn_get word).symm))
    · intro h
      exact (congrArg List.ofFn (funext h)).trans (List.ofFn_get word)
  simp [BooleanTensors.wordGate, eq, standard_letter, Fintype.prod_boole, eq_comm]

theorem standard_wordTile_reading [Group Γ] (deg : Fin q → Γ) (word : List (Fin q))
    (a : Fin word.length → Fin q) (support :
      (standard q deg).coefficient (BooleanTensors.tensor Qbar (BooleanTensors.wordGate word)) a ≠ 0) :
    (standard q deg).constraintReading a = (word.map deg).prod := by
  have letters : List.ofFn a = word := by
    by_contra no
    apply support
    exact (standard_coefficient deg (BooleanTensors.tensor Qbar (BooleanTensors.wordGate word)) a).trans
      (by simp [BooleanTensors.tensor, BooleanTensors.wordGate, no])
  change (List.ofFn (deg ∘ a)).prod = _
  rw [← List.map_ofFn, letters]

theorem standard_switch_reading [Group Γ] {k : ℕ} (deg : Fin q → Γ) (word : List (Fin q))
    (gate : (Fin k → Fin q) → Bool)
    (tail : ∀ a, gate a → (standard q deg).constraintReading a = 1)
    (a : Fin (word.length + k) → Fin q) (support :
      (standard q deg).coefficient (BooleanTensors.tensor Qbar (BooleanTensors.switchGate word gate)) a ≠ 0) :
    (standard q deg).constraintReading a = (word.map deg).prod := by
  have legal : BooleanTensors.switchGate word gate a := by
    by_contra no
    exact support ((standard_coefficient deg (BooleanTensors.tensor Qbar (BooleanTensors.switchGate word gate)) a).trans
      (ite_eq_right no))
  obtain ⟨pref, rest⟩ := Bool.and_eq_true_iff.mp legal
  have ordered : List.ofFn (a ∘ Fin.castAdd k) = word := of_decide_eq_true pref
  have one := tail (a ∘ Fin.natAdd word.length) rest
  calc
    _ = ((List.ofFn (a ∘ Fin.castAdd k)).map deg).prod *
        (standard q deg).constraintReading (a ∘ Fin.natAdd word.length) := by
      unfold constraintReading
      rw [List.ofFn_add, List.prod_append, List.map_ofFn]
      rfl
    _ = _ := by rw [ordered, one, mul_one]

end Undec.Lettering

namespace Undec.StandardSwitch

open Medial.RestrictedCables
open BooleanTensors

/-- The two disjoint conditions that turn the two loop smoothings on and off. -/
def selectingGate (q : ℕ) [NeZero q] (a : Fin 6 → Fin q) : Bool := decide
  ((a 4 = 0 ∧ a 5 = 0 ∧ a 0 = a 3 ∧ a 1 = a 2) ∨
    (a 4 = 1 ∧ a 5 = 1 ∧ a 0 = a 1 ∧ a 2 = a 3))

/-- The three-colour selector of arity six. -/
def selectorThree (K : Type) [Zero K] [One K] : Signature K 3 := tensor K (selectingGate 3)

theorem selectingGate_reading {q : ℕ} [NeZero q] {G : Type} [Group G] (deg : Fin q → G)
    (square : ∀ i, deg i * deg i = 1) (a : Fin 6 → Fin q) (legal : selectingGate q a) :
    (Lettering.standard q deg).constraintReading a = 1 := by
  let d := deg ∘ a
  change d 0 * (d 1 * (d 2 * (d 3 * (d 4 * (d 5 * 1))))) = 1
  rcases of_decide_eq_true legal with ⟨h4, h5, h03, h12⟩ | ⟨h4, h5, h01, h23⟩
  · have select : d 4 * d 5 = 1 := by simp [d, h4, h5, square]
    have inner : d 1 * d 2 = 1 := by simp [d, ← h12, square]
    have outer : d 0 * d 3 = 1 := by simp [d, ← h03, square]
    rw [mul_one, select, mul_one, ← mul_assoc (d 1), inner, one_mul, outer]
  · have select : d 4 * d 5 = 1 := by simp [d, h4, h5, square]
    have first : d 0 * d 1 = 1 := by simp [d, ← h01, square]
    have second : d 2 * d 3 = 1 := by simp [d, ← h23, square]
    rw [mul_one, select, mul_one, second, mul_one, first]

/-- The two-colour selector of arity twelve, written on restricted cables. -/
def selectorGateTwo (a : Fin 12 → Fin 2) : Bool :=
  decide (IsCabled (n := 6) a) && selectingGate 2 (decode false a)

/-- The Boolean structural table of the cable junction. -/
def junctionGate (a : Fin 4 → Fin 2) : Bool :=
  decide (IsCabled (n := 2) a ∧ ∀ i j : Fin 2, decode true a i = decode true a j)

theorem tensor_selectorGateTwo (K : Type) [Zero K] [One K] :
    tensor K selectorGateTwo = Medial.RestrictedCables.selector K := by
  apply congrArg (Signature.mk 12 (K := K) (d := 2))
  funext a
  by_cases cabling : IsCabled (n := 6) a <;>
    simp [selectorGateTwo, logicalSelector, selectingGate, cabling]

theorem tensor_junctionGate (K : Type) [Zero K] [One K] :
    tensor K junctionGate = Medial.RestrictedCables.junction K := by
  apply congrArg (Signature.mk 4 (K := K) (d := 2))
  funext a
  by_cases cabling : IsCabled (n := 2) a <;>
    simp [junctionGate, equality, cabling]

end Undec.StandardSwitch
