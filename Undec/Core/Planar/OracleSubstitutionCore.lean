/-
Licensed under the Apache License, Version 2.0.
The typed bank definitions are separated from the oracle replacement compiler.
`Alphabet` is abbreviated so dependent bank updates reduce at the current
Mathlib elaborator's implicit transparency level.
The same applies to the temporary-bank index.
See `LICENSE`.
-/

module

public import Undec.Core.Planar.Complexity
public import Undec.Core.Planar.StackTransfer

@[expose] public section

namespace Undec.Core.Planar.OracleSubstitution

noncomputable section

open Turing Turing.TM2 Undec.Core.Planar.Complexity Undec.Core.Planar.MachineComposition

theorem cfg_ext {K Λ σ : Type} {Γ : K → Type} {c d : Cfg Γ Λ σ}
    (hl : c.l = d.l) (hv : c.var = d.var) (hs : c.stk = d.stk) : c = d := by
  cases c; cases d; cases hl; cases hv; cases hs; rfl

inductive Phase | save | copy | clear | drain | restore
  deriving DecidableEq

instance : Fintype Phase where
  elems := { .save, .copy, .clear, .drain, .restore }
  complete x := by cases x <;> simp

abbrev Bank (a b : FinTM2) := a.K ⊕ (b.K ⊕ Unit)
abbrev Alphabet (a b : FinTM2) : Bank a b → Type :=
  Sum.elim a.Γ (Sum.elim b.Γ (fun _ => Bool))
abbrev Label (a b : FinTM2) := a.Λ ⊕ ((Phase × a.Λ) ⊕ (a.Λ × b.Λ))
abbrev State (a b : FinTM2) := (a.σ × b.σ) × Option Bool

def caller {a b : FinTM2} (l : a.Λ) : Label a b := .inl l
def phase {a b : FinTM2} (p : Phase) (l : a.Λ) : Label a b := .inr (.inl (p,l))
def callee {a b : FinTM2} (next : a.Λ) (l : b.Λ) : Label a b := .inr (.inr (next,l))
abbrev temp {a b : FinTM2} : Bank a b := .inr (.inr ())

def callerEmbedding (a b : FinTM2) : StackEmbedding a.Γ (Alphabet a b) where
  index := ⟨Sum.inl, Sum.inl_injective⟩
  alphabet _ := Equiv.refl _
def calleeEmbedding (a b : FinTM2) : StackEmbedding b.Γ (Alphabet a b) where
  index := ⟨fun k => Sum.inr (Sum.inl k), by intro x y h; simpa using h⟩
  alphabet _ := Equiv.refl _

def callerState (a b : FinTM2) : (a.σ × (b.σ × Option Bool)) ≃ State a b :=
  (Equiv.prodAssoc _ _ _).symm

def calleeState (a b : FinTM2) : (b.σ × (a.σ × Option Bool)) ≃ State a b where
  toFun v := ((v.2.1,v.1),v.2.2)
  invFun v := (v.1.2,(v.1.1,v.2))
  left_inv _ := rfl
  right_inv _ := rfl

def callerStmt (a b : FinTM2) (q : a.Stmt) : Stmt (Alphabet a b) (Label a b) (State a b) :=
  renameState (callerState a b) (liftStmt (callerEmbedding a b) caller q)

def calleeStmt (a b : FinTM2) (next : a.Λ) (q : b.Stmt) :
    Stmt (Alphabet a b) (Label a b) (State a b) :=
  redirectHalt (phase .drain next)
    (renameState (calleeState a b) (liftStmt (calleeEmbedding a b) (callee next) q))

def store (a b : FinTM2) (A : ∀ k, List (a.Γ k)) (B : ∀ k, List (b.Γ k))
    (T : List Bool) : ∀ k, List (Alphabet a b k) :=
  fun | .inl k => A k | .inr (.inl k) => B k | .inr (.inr _) => T

@[simp] theorem store_left (a b : FinTM2) (A B T) (k : a.K) :
    store a b A B T (.inl k) = A k := rfl
@[simp] theorem store_right (a b : FinTM2) (A B T) (k : b.K) :
    store a b A B T (.inr (.inl k)) = B k := rfl
@[simp] theorem store_temp (a b : FinTM2) (A B T) :
    store a b A B T temp = T := rfl

def idle (a b : FinTM2) (c : a.Cfg) : Cfg (Alphabet a b) (Label a b) (State a b) :=
  ⟨c.l.map caller, ((c.var,b.initialState),none), store a b c.stk (fun _ => []) []⟩

def active (a b : FinTM2) (next : a.Λ) (v : a.σ) (A : ∀ k, List (a.Γ k))
    (c : b.Cfg) : Cfg (Alphabet a b) (Label a b) (State a b) :=
  ⟨(c.l.map (callee next)).or (some (phase .drain next)),
    ((v,c.var),none), store a b A c.stk []⟩


end
end Undec.Core.Planar.OracleSubstitution
