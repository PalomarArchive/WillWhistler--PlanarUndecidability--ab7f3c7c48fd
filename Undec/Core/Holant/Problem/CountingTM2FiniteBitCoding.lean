module

public import Undec.Core.Holant.Problem.CountingTM2TableauBounds

/-!
# Finite, fixed-width Boolean coding of bounded TM2 configurations

A fixed machine may declare infinite internal stack alphabets, but only
finitely many symbols can occur in a run from a public input. A bounded
configuration is represented by one-hot bits for its label, state, and
each possible cell of each stack. The code is injective and uses a number
of bits linear in the supplied stack-width bound.

This coding is an interface for a later uniform Boolean implementation
of one TM2 transition. It does not claim that the transition circuit has
been compiled yet.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.TM2FiniteBitCoding

open Undec.Core.Holant.Problem.TM2FiniteAlphabet

/-- Symbols on one stack that can arise in a run of the fixed machine. -/
abbrev ReachableStackSymbol (tm : Turing.FinTM2) (k : tm.K) :=
  {symbol : tm.Γ k //
    (⟨k, symbol⟩ : Σ index, tm.Γ index) ∈
      machineReachableSymbols tm}

@[instance_reducible]
noncomputable def reachableStackSymbolFintype
    (tm : Turing.FinTM2) (k : tm.K) :
    Fintype (ReachableStackSymbol tm k) := by
  letI : Finite (ReachableStackSymbol tm k) :=
    (reachableStackSymbols_finite tm k).to_subtype
  exact Fintype.ofFinite _

/-- A physical configuration with proved finite-alphabet support and
a uniform physical stack-length bound. -/
abbrev BoundedCfg (tm : Turing.FinTM2) (width : ℕ) :=
  {cfg : tm.Cfg //
    CfgSupported tm (machineReachableSymbols tm) cfg ∧
      ∀ k : tm.K, (cfg.stk k).length ≤ width}

/-- The finite symbol, if any, in a fixed bounded stack slot. -/
noncomputable def slot
    (tm : Turing.FinTM2) (width : ℕ)
    (cfg : BoundedCfg tm width)
    (k : tm.K) (index : Fin width) :
    Option (ReachableStackSymbol tm k) :=
  ((cfg.val.stk k).attach[index.val]?).map
    (fun symbol =>
      ⟨symbol.val, cfg.property.1 k symbol.val symbol.property⟩)

theorem slot_val
    (tm : Turing.FinTM2) (width : ℕ)
    (cfg : BoundedCfg tm width)
    (k : tm.K) (index : Fin width) :
    (slot tm width cfg k index).map Subtype.val =
      (cfg.val.stk k)[index.val]? := by
  calc
    (slot tm width cfg k index).map Subtype.val =
        ((cfg.val.stk k).attach[index.val]?).map Subtype.val := by
      simp [slot, Option.map_map]
    _ = (((cfg.val.stk k).attach.map Subtype.val)[index.val]?) := by
      rw [List.getElem?_map]
    _ = (cfg.val.stk k)[index.val]? := by
      rw [List.attach_map_subtype_val]

/-- Each bit asks whether one field equals one candidate value.
The dependent stack slot type keeps symbols sorted by physical stack. -/
def BitIndex (tm : Turing.FinTM2) (width : ℕ) : Type :=
  (Option tm.Λ) ⊕ tm.σ ⊕
    (Σ k : tm.K,
      Fin width × Option (ReachableStackSymbol tm k))

@[instance_reducible]
noncomputable def bitIndexFintype
    (tm : Turing.FinTM2) (width : ℕ) :
    Fintype (BitIndex tm width) := by
  letI : Fintype tm.K := tm.kFin
  letI : Fintype tm.Λ := tm.ΛFin
  letI : Fintype tm.σ := tm.σFin
  letI : (k : tm.K) → Fintype (ReachableStackSymbol tm k) :=
    fun k => reachableStackSymbolFintype tm k
  unfold BitIndex
  infer_instance

/-- One-hot Boolean code of every field and bounded stack slot. -/
noncomputable def bits
    (tm : Turing.FinTM2) (width : ℕ)
    (cfg : BoundedCfg tm width) :
    BitIndex tm width → Bool := by
  classical
  intro bit
  cases bit with
  | inl label => exact decide (cfg.val.l = label)
  | inr other =>
      cases other with
      | inl state => exact decide (cfg.val.var = state)
      | inr triple =>
          exact decide
            (slot tm width cfg triple.1 triple.2.1 = triple.2.2)

/-- The Boolean code determines the entire bounded configuration. -/
theorem bits_injective
    (tm : Turing.FinTM2) (width : ℕ) :
    Function.Injective (bits tm width) := by
  classical
  intro first second hbits
  have hlabel : first.val.l = second.val.l := by
    have h := congrFun hbits (Sum.inl first.val.l)
    simp [bits] at h
    exact h.symm
  have hstate : first.val.var = second.val.var := by
    have h := congrFun hbits (Sum.inr (Sum.inl first.val.var))
    simp [bits] at h
    exact h.symm
  have hslot (k : tm.K) (index : Fin width) :
      slot tm width first k index =
        slot tm width second k index := by
    have h := congrFun hbits
      (Sum.inr (Sum.inr ⟨k, index,
        slot tm width first k index⟩))
    simp [bits] at h
    exact h.symm
  have hstorage : first.val.stk = second.val.stk := by
    funext k
    apply List.ext_getElem?
    intro n
    by_cases hn : n < width
    · have h := congrArg (Option.map Subtype.val)
          (hslot k ⟨n, hn⟩)
      simpa only [slot_val] using h
    · have hfirst : (first.val.stk k)[n]? = none :=
        List.getElem?_eq_none (by have := first.property.2 k; omega)
      have hsecond : (second.val.stk k)[n]? = none :=
        List.getElem?_eq_none (by have := second.property.2 k; omega)
      rw [hfirst, hsecond]
  rcases first with ⟨⟨label₁, state₁, storage₁⟩, hfirst⟩
  rcases second with ⟨⟨label₂, state₂, storage₂⟩, hsecond⟩
  change label₁ = label₂ at hlabel
  change state₁ = state₂ at hstate
  change storage₁ = storage₂ at hstorage
  cases hlabel
  cases hstate
  cases hstorage
  rfl

/-- Machine-dependent control and state bits. -/
noncomputable def bitBase (tm : Turing.FinTM2) : ℕ := by
  letI : Fintype tm.Λ := tm.ΛFin
  letI : Fintype tm.σ := tm.σFin
  exact Fintype.card (Option tm.Λ) + Fintype.card tm.σ

/-- Machine-dependent number of one-hot bits for one cell on every
physical stack. This is constant as the public input varies. -/
noncomputable def bitPerCell (tm : Turing.FinTM2) : ℕ := by
  letI : Fintype tm.K := tm.kFin
  letI : (k : tm.K) → Fintype (ReachableStackSymbol tm k) :=
    fun k => reachableStackSymbolFintype tm k
  exact ∑ k : tm.K,
    Fintype.card (Option (ReachableStackSymbol tm k))

/-- The actual number of Boolean coordinates is linear in stack
width, with constants depending only on the fixed TM2 program. -/
theorem bitIndex_card (tm : Turing.FinTM2) (width : ℕ) :
    @Fintype.card (BitIndex tm width)
      (bitIndexFintype tm width) =
      bitBase tm + width * bitPerCell tm := by
  classical
  letI : Fintype tm.K := tm.kFin
  letI : Fintype tm.Λ := tm.ΛFin
  letI : Fintype tm.σ := tm.σFin
  letI : (k : tm.K) → Fintype (ReachableStackSymbol tm k) :=
    fun k => reachableStackSymbolFintype tm k
  change Fintype.card
      ((Option tm.Λ) ⊕ tm.σ ⊕
        (Σ k : tm.K,
          Fin width × Option (ReachableStackSymbol tm k))) =
        Fintype.card (Option tm.Λ) + Fintype.card tm.σ +
          width * (∑ k : tm.K,
            Fintype.card (Option (ReachableStackSymbol tm k)))
  simp only [Fintype.card_sum, Fintype.card_sigma,
    Fintype.card_prod, Fintype.card_fin]
  rw [Finset.mul_sum]
  rw [add_assoc]

/-- Reindex the finite Boolean coordinates by the standard `Fin n`
input-wire convention of `SequentialBooleanCircuit`. -/
noncomputable def bitVector
    (tm : Turing.FinTM2) (width : ℕ)
    (cfg : BoundedCfg tm width) :
    Fin (@Fintype.card (BitIndex tm width)
      (bitIndexFintype tm width)) → Bool := by
  letI : Fintype (BitIndex tm width) :=
    bitIndexFintype tm width
  exact fun index =>
    bits tm width cfg ((Fintype.equivFin _).symm index)

theorem bitVector_injective
    (tm : Turing.FinTM2) (width : ℕ) :
    Function.Injective (bitVector tm width) := by
  classical
  intro first second hbits
  apply bits_injective tm width
  funext bit
  letI : Fintype (BitIndex tm width) :=
    bitIndexFintype tm width
  have h := congrFun hbits
    ((Fintype.equivFin (BitIndex tm width)) bit)
  simpa [bitVector] using h

end Undec.Core.Holant.Problem.TM2FiniteBitCoding

namespace Undec.Core.Holant.Statement

open Undec.Core.Holant.Problem.TM2FiniteBitCoding

/-- Explicit source-length polynomial paying for one full verifier
configuration word. Its coefficients depend on the fixed machine. -/
noncomputable def CountingProblem.verifierBitPolynomial
    (problem : CountingProblem) : Polynomial ℕ :=
  Polynomial.C (bitBase problem.verifierMachine.tm) +
    problem.verifierStackPolynomial *
      Polynomial.C (bitPerCell problem.verifierMachine.tm)

@[simp]
theorem CountingProblem.verifierBitPolynomial_eval
    (problem : CountingProblem) (length : ℕ) :
    problem.verifierBitPolynomial.eval length =
      bitBase problem.verifierMachine.tm +
        problem.verifierStackPolynomial.eval length *
          bitPerCell problem.verifierMachine.tm := by
  simp [CountingProblem.verifierBitPolynomial]

/-- The actual number of Boolean coordinates of a verifier row equals
the explicitly derived source-length polynomial. -/
theorem CountingProblem.verifierBitIndex_card
    (problem : CountingProblem) (input : List Bool) :
    @Fintype.card
      (BitIndex problem.verifierMachine.tm
        (problem.verifierStackPolynomial.eval input.length))
      (bitIndexFintype problem.verifierMachine.tm
        (problem.verifierStackPolynomial.eval input.length)) =
      problem.verifierBitPolynomial.eval input.length := by
  rw [bitIndex_card, CountingProblem.verifierBitPolynomial_eval]

/-- Package a real verifier row with its proved support and width. -/
noncomputable def CountingProblem.verifierBoundedRow
    (problem : CountingProblem) (input : List Bool)
    (witness : Fin (problem.witnessLength.eval input.length) → Bool)
    (index : Fin (problem.verifierTimePolynomial.eval input.length + 1)) :
    BoundedCfg problem.verifierMachine.tm
      (problem.verifierStackPolynomial.eval input.length) :=
  ⟨problem.verifierRows input witness index,
    problem.verifierRows_supported input witness index,
    problem.verifierRows_stack_length_le input witness index⟩

/-- The actual verifier row, as a Boolean vector on a fixed finite
set of coordinate indices. -/
noncomputable def CountingProblem.verifierRowBits
    (problem : CountingProblem) (input : List Bool)
    (witness : Fin (problem.witnessLength.eval input.length) → Bool)
    (index : Fin (problem.verifierTimePolynomial.eval input.length + 1)) :
    Fin (@Fintype.card
      (BitIndex problem.verifierMachine.tm
        (problem.verifierStackPolynomial.eval input.length))
      (bitIndexFintype problem.verifierMachine.tm
        (problem.verifierStackPolynomial.eval input.length))) → Bool :=
  bitVector problem.verifierMachine.tm
    (problem.verifierStackPolynomial.eval input.length)
    (problem.verifierBoundedRow input witness index)

/-- Public bit-word form of one actual verifier row. -/
noncomputable def CountingProblem.encodeVerifierRow
    (problem : CountingProblem) (input : List Bool)
    (witness : Fin (problem.witnessLength.eval input.length) → Bool)
    (index : Fin (problem.verifierTimePolynomial.eval input.length + 1)) :
    List Bool :=
  List.ofFn (problem.verifierRowBits input witness index)

theorem CountingProblem.encodeVerifierRow_length
    (problem : CountingProblem) (input : List Bool)
    (witness : Fin (problem.witnessLength.eval input.length) → Bool)
    (index : Fin (problem.verifierTimePolynomial.eval input.length + 1)) :
    (problem.encodeVerifierRow input witness index).length =
      problem.verifierBitPolynomial.eval input.length := by
  rw [CountingProblem.encodeVerifierRow, List.length_ofFn]
  exact problem.verifierBitIndex_card input

end Undec.Core.Holant.Statement
