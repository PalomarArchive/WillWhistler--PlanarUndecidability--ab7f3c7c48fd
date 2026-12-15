/-
Licensed under the Apache License, Version 2.0.
See `LICENSE`.
-/
module

public import Undec.Core.Planar.RationalMultiplicationMachine
public import Undec.Core.Planar.MachineCodeTransport
public import Undec.Core.Planar.ConstantMachines
public import Undec.Core.Planar.PairProjectionMachines

/-! # Actual finite Boolean gates and exact codec views for arithmetic circuits -/
@[expose] public section

namespace Undec.Core.Planar.Complexity
open Turing Turing.TM2 StateTransition

/-- Extensional replacement does not change the machine or its cost. -/
theorem FP.congr {α β : Type} {ea : BitEncoding α} {eb : BitEncoding β} {f g : α→β}
    (hf : FP ea eb f) (h : ∀ a, f a=g a) : FP ea eb g := by
  have he : f=g := funext h
  rw [←he]
  exact hf

/-- Literal codeword identity is realized by the identity TM2. -/
theorem fp_code_view {α β : Type} (ea : BitEncoding α) (eb : BitEncoding β)
    (view : α→β) (same : ∀ a, eb.encode (view a)=ea.encode a) : FP ea eb view := by
  simpa only [Function.id_comp] using FP.transportInput view same (fp_id eb)

end Undec.Core.Planar.Complexity

namespace Undec.Core.Planar.ArithmeticCircuitPrimitives
open Turing Turing.TM2 Complexity BinaryArithmetic

theorem update_unit (S : Unit→Bits) (w : Bits) : Function.update S () w = (fun _ => w) := by
  funext k; cases k; rfl

/-- A fixed truth table selects one of two statically compiled output words. -/
def unaryMachine {β : Type} (eb : BitEncoding β) (f : Bool→β) : FinTM2 where
  K := Unit
  Γ _ := Bool
  k₀ := ()
  k₁ := ()
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  m _ := .pop () (fun _ b => b) <| .branch (fun v => v.getD false)
    (.load (fun _ => none) (ConstantMachines.pushWord (eb.encode (f true)) .halt))
    (.load (fun _ => none) (ConstantMachines.pushWord (eb.encode (f false)) .halt))

theorem unary_step {β : Type} (eb : BitEncoding β) (f : Bool→β) (b : Bool) :
    (unaryMachine eb f).step (initList (unaryMachine eb f) [b]) =
      some (haltList (unaryMachine eb f) (eb.encode (f b))) := by
  have hi : initList (unaryMachine eb f) [b] =
      { l := some (), var := none, stk := fun _ => [b] } := by
    apply Undec.Core.Planar.MachineComposition.cfg_ext
    · rfl
    · rfl
    · funext k; cases k; rfl
  have ho : haltList (unaryMachine eb f) (eb.encode (f b)) =
      { l := none, var := none, stk := fun _ => eb.encode (f b) } := by
    apply Undec.Core.Planar.MachineComposition.cfg_ext
    · rfl
    · rfl
    · funext k; cases k; rfl
  rw [hi, ho]
  dsimp only [unaryMachine]
  cases b <;> simp [unaryMachine, step, stepAux, update_unit,
    ConstantMachines.pushWord_correct]
  all_goals rfl

noncomputable def unaryComputer {β : Type} (eb : BitEncoding β) (f : Bool→β) :
    TM2ComputableInPolyTime BitEncoding.bool.toFinEncoding.encode eb.toFinEncoding.encode f where
  tm := unaryMachine eb f
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 1
  outputsFun b := by
    have hi : List.map (Equiv.refl Bool).invFun (BitEncoding.bool.toFinEncoding.encode b) =
        [b] := by simp [BitEncoding.bool, BitEncoding.toFinEncoding]
    have ho : List.map (Equiv.refl Bool).invFun (eb.toFinEncoding.encode (f b)) =
        eb.encode (f b) := by simp [BitEncoding.toFinEncoding]
    change TM2OutputsInTime (unaryMachine eb f)
      (List.map (Equiv.refl Bool).invFun (BitEncoding.bool.toFinEncoding.encode b))
      (some (List.map (Equiv.refl Bool).invFun (eb.toFinEncoding.encode (f b))))
      (Polynomial.eval (BitEncoding.bool.toFinEncoding.encode b).length 1)
    dsimp only [unaryMachine]
    rw [hi, ho]
    simp only [Polynomial.eval_one]
    change StateTransition.EvalsToInTime (unaryMachine eb f).step
      (initList (unaryMachine eb f) [b])
      (some (haltList (unaryMachine eb f) (eb.encode (f b)))) 1
    exact oneStep (unaryMachine eb f).step (unary_step eb f b)

theorem fp_bool_unary {β : Type} (eb : BitEncoding β) (f : Bool→β) :
    FP BitEncoding.bool eb f := ⟨unaryComputer eb f⟩

/-- Four input symbols encode a Boolean pair; one finite transition consumes all. -/
def gateMachine (f : Bool×Bool→Bool) : FinTM2 where
  K := Unit
  Γ _ := Bool
  k₀ := ()
  k₁ := ()
  Λ := Unit
  main := ()
  σ := Bool×Bool
  initialState := (false,false)
  m _ := .pop () (fun v _ => v) <| .pop () (fun v b => (b.getD false,v.2)) <|
    .pop () (fun v _ => v) <| .pop () (fun v b => (v.1,b.getD false)) <|
    .push () f (.load (fun _ => (false,false)) .halt)

theorem gate_step (f : Bool×Bool→Bool) (a b : Bool) :
    (gateMachine f).step (initList (gateMachine f) [true,a,false,b]) =
      some (haltList (gateMachine f) [f (a,b)]) := by
  have hi : initList (gateMachine f) [true,a,false,b] =
      { l := some (), var := (false,false), stk := fun _ => [true,a,false,b] } := by
    apply Undec.Core.Planar.MachineComposition.cfg_ext
    · rfl
    · rfl
    · funext k; cases k; rfl
  have ho : haltList (gateMachine f) [f (a,b)] =
      { l := none, var := (false,false), stk := fun _ => [f (a,b)] } := by
    apply Undec.Core.Planar.MachineComposition.cfg_ext
    · rfl
    · rfl
    · funext k; cases k; rfl
  rw [hi, ho]
  simp [gateMachine, step, stepAux]
  apply congrArg some
  apply Undec.Core.Planar.MachineComposition.cfg_ext
  · rfl
  · rfl
  · funext k; cases k; simp [Function.update]

noncomputable def gateComputer (f : Bool×Bool→Bool) :
    TM2ComputableInPolyTime (BitEncoding.bool.prod BitEncoding.bool).toFinEncoding.encode
      BitEncoding.bool.toFinEncoding.encode f where
  tm := gateMachine f
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 1
  outputsFun p := by
    have hi : List.map (Equiv.refl Bool).invFun
        ((BitEncoding.bool.prod BitEncoding.bool).toFinEncoding.encode p) =
        [true,p.1,false,p.2] := by
      simp [BitEncoding.toFinEncoding, BitEncoding.prod, BitEncoding.bool, BitEncoding.frame]
    have ho : List.map (Equiv.refl Bool).invFun
        (BitEncoding.bool.toFinEncoding.encode (f p)) = [f p] := by
      simp [BitEncoding.toFinEncoding, BitEncoding.bool]
    change TM2OutputsInTime (gateMachine f)
      (List.map (Equiv.refl Bool).invFun
        ((BitEncoding.bool.prod BitEncoding.bool).toFinEncoding.encode p))
      (some (List.map (Equiv.refl Bool).invFun
        (BitEncoding.bool.toFinEncoding.encode (f p))))
      (Polynomial.eval ((BitEncoding.bool.prod BitEncoding.bool).toFinEncoding.encode p).length 1)
    dsimp only [gateMachine]
    rw [hi, ho]
    simp only [Polynomial.eval_one]
    change StateTransition.EvalsToInTime (gateMachine f).step
      (initList (gateMachine f) [true,p.1,false,p.2])
      (some (haltList (gateMachine f) [f p])) 1
    exact oneStep (gateMachine f).step (gate_step f p.1 p.2)

theorem fp_bool_gate (f : Bool×Bool→Bool) :
    FP (BitEncoding.bool.prod BitEncoding.bool) BitEncoding.bool f := ⟨gateComputer f⟩

def intParts : ℤ→Bool×ℕ
  | .ofNat n => (false,n)
  | .negSucc n => (true,n)

theorem fp_int_parts : FP BitEncoding.int (BitEncoding.bool.prod BitEncoding.nat) intParts :=
  fp_code_view _ _ _ (by intro z; cases z <;> rfl)

theorem fp_parts_int : FP (BitEncoding.bool.prod BitEncoding.nat) BitEncoding.int
    (fun p => signedIndex p.1 p.2) :=
  fp_code_view _ _ _ (by rintro ⟨s,n⟩; cases s <;> rfl)

theorem fp_nat_int : FP BitEncoding.nat BitEncoding.int (fun n : ℕ => (n : ℤ)) := by
  exact ((fp_const BitEncoding.nat BitEncoding.bool false).pair (fp_id BitEncoding.nat)).comp fp_parts_int

theorem fp_rat_parts : FP BitEncoding.rat (BitEncoding.int.prod BitEncoding.nat)
    (fun q => (q.num,q.den)) := fp_code_view _ _ _ (by intro q; rfl)

theorem fp_rat_num : FP BitEncoding.rat BitEncoding.int Rat.num :=
  fp_rat_parts.comp (PairProjectionMachines.fp_fst _ _)

theorem fp_rat_den : FP BitEncoding.rat BitEncoding.nat Rat.den :=
  fp_rat_parts.comp (PairProjectionMachines.fp_snd _ _)

theorem fp_int_rat : FP BitEncoding.int BitEncoding.rat (fun z : ℤ => (z : ℚ)) := by
  exact (((fp_id BitEncoding.int).pair (fp_const BitEncoding.int BitEncoding.nat 1)).comp
    fp_rational_normalization).congr (fun z => Rat.mkRat_one z)

/-- Integral multiplication through the already verified canonical rational multiplier. -/
theorem fp_int_mul : FP (BitEncoding.int.prod BitEncoding.int) BitEncoding.int
    (fun p : ℤ×ℤ => p.1*p.2) := by
  exact (((fp_int_rat.prodMap fp_int_rat).comp fp_rational_multiplication).comp fp_rat_num).congr
    (fun p => by simp only [Function.comp_def,Prod.map,←Rat.intCast_mul,Rat.num_intCast])

theorem fp_int_natAbs : FP BitEncoding.int BitEncoding.nat Int.natAbs := by
  have hs := fp_int_parts.comp (PairProjectionMachines.fp_fst _ _)
  have hn := fp_int_parts.comp (PairProjectionMachines.fp_snd _ _)
  have hb := hs.comp (fp_bool_unary BitEncoding.nat (fun s => if s then 1 else 0))
  exact ((hn.pair hb).comp fp_addition).congr (fun z => by cases z <;> rfl)

end Undec.Core.Planar.ArithmeticCircuitPrimitives
