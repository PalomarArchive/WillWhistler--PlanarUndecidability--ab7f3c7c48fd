module

public import Undec.Network.SettingPresentations
public import TauCeti.Computability.Primrec.Bitwise
public import TauCeti.Computability.Primrec.List

/-! Reflection of tensors and their finite table codes. -/

@[expose] public section

namespace Undec

namespace Signature

variable {K : Type} {d : ℕ}

@[simp] theorem reflect_reflect (t : Signature K d) : t.reflect.reflect = t := by
  cases t
  simp [reflect, Function.comp_def]

@[simp] theorem reflect_equality [Zero K] [One K] (n : ℕ) :
    (equality K d n).reflect = equality K d n := by
  unfold reflect equality
  congr 1
  funext x
  have same : (∀ i j, x (Fin.rev i) = x (Fin.rev j)) ↔ ∀ i j, x i = x j :=
    ⟨fun h i j => by simpa using h i.rev j.rev, fun h i j => h i.rev j.rev⟩
  simp only [Function.comp_apply, same]

theorem reflect_map {L : Type} [NonAssocSemiring K] [NonAssocSemiring L]
    (f : K →+* L) (t : Signature K d) : (t.map f).reflect = t.reflect.map f :=
  rfl

/-- Adjoining the reflections makes a list stable under argument reversal. -/
theorem reflect_mem_append (ts : List (Signature K d)) {t : Signature K d}
    (h : t ∈ ts ++ ts.map reflect) : t.reflect ∈ ts ++ ts.map reflect := by
  rcases List.mem_append.mp h with h | h
  · exact List.mem_append.mpr (Or.inr (List.mem_map_of_mem h))
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
    simpa only [reflect_reflect] using List.mem_append.mpr (Or.inl hu)

end Signature

namespace TensorCode

private def reverseIndex (d n a : ℕ) : ℕ :=
  ((List.range n).map fun j => (a / d ^ (n - (j + 1)) % d) * d ^ j).sum

private theorem reverseIndex_primrec (d : ℕ) : Primrec₂ (reverseIndex d) := by
  open Primrec in
  let Input := (ℕ × ℕ) × ℕ
  have arity : Primrec fun x : Input => x.1.1 := fst.comp fst
  have number : Primrec fun x : Input => x.1.2 := snd.comp fst
  have base := const (α := Input) d
  have digit := nat_mod.comp
    (nat_div.comp number (nat_pow.comp base (nat_sub.comp arity (succ.comp snd)))) base
  have term := nat_mul.comp digit (nat_pow.comp base snd)
  exact ((list_sum_of_add nat_add).comp (list_map (list_range.comp fst) term.to₂)).to₂

private theorem reverseIndex_eq {d n : ℕ} (x : Fin n → Fin d) :
    reverseIndex d n (finFunctionFinEquiv x).val = (finFunctionFinEquiv (x ∘ Fin.rev)).val := by
  let a := (finFunctionFinEquiv x).val
  let term (j : ℕ) := (a / d ^ (n - (j + 1)) % d) * d ^ j
  have hlist : (List.range n).map term = List.ofFn (fun j : Fin n => term j.val) := by
    apply List.ext_getElem
    · simp
    · intro j hj hj'
      simp
  change ((List.range n).map term).sum = _
  rw [hlist, List.sum_ofFn, finFunctionFinEquiv_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have digit := congrArg Fin.val (congrFun (finFunctionFinEquiv.symm_apply_apply x) j.rev)
  change a / d ^ j.rev.val % d = (x j.rev).val at digit
  simpa only [term, Function.comp_apply, Fin.val_rev] using congrArg (· * d ^ j.val) digit

/-- Reverse a dense tensor's arguments, filling any missing entries with the usual zero index. -/
@[no_expose]
def reflect (d : ℕ) (t : TensorCode) : TensorCode :=
  (t.1, (List.range (d ^ t.1.val)).map fun a => t.2.getD (reverseIndex d t.1.val a) 0)

theorem reflect_primrec (d : ℕ) : Primrec (reflect d) := by
  open Primrec in
  have val : Primrec (PNat.val : ℕ+ → ℕ) :=
    (succ.comp Primrec.encode).of_eq fun x => Nat.succ_pred_eq_of_pos x.pos
  have arity : Primrec fun t : TensorCode => t.1.val := val.comp fst
  have len := nat_pow.comp (const d) arity
  have entry : Primrec₂ fun (t : TensorCode) a => t.2.getD (reverseIndex d t.1.val a) 0 :=
    ((list_getD 0).comp (snd.comp fst) ((reverseIndex_primrec d).comp (arity.comp fst) snd)).to₂
  exact fst.pair (list_map (list_range.comp len) entry)

theorem reflect_computable (d : ℕ) : Computable (reflect d) :=
  (reflect_primrec d).to_comp

@[simp] theorem reflect_arity (d : ℕ) (t : TensorCode) : (t.reflect d).1 = t.1 := by
  unfold reflect
  rfl

theorem reflect_entry (d : ℕ) (t : TensorCode) (x : Fin t.1.val → Fin d) :
    (reflect d t).2.getD (finFunctionFinEquiv x).val 0 =
      t.2.getD (finFunctionFinEquiv (x ∘ Fin.rev)).val 0 := by
  unfold reflect
  rw [List.getD_eq_getElem _ _ (by simpa using (finFunctionFinEquiv x).isLt),
    List.getElem_map, List.getElem_range, reverseIndex_eq]

end TensorCode

namespace Setting

@[simp] theorem tensorWithEntries_reflect {K : Type} [Zero K] (s : Setting) (entries : List K)
    (t : TensorCode) : s.tensorWithEntries entries (TensorCode.reflect s.domain t) =
      (s.tensorWithEntries entries t).reflect := by
  unfold tensorWithEntries Signature.reflect
  congr 1
  funext x
  exact congrArg (fun j => entries.getD j 0) (TensorCode.reflect_entry s.domain t x)

@[simp] theorem tensor_reflect (s : Setting) (t : TensorCode) :
    s.tensor (TensorCode.reflect s.domain t) = (s.tensor t).reflect :=
  s.tensorWithEntries_reflect s.entries t

@[simp] theorem reflectionFamily_left (s : Setting) (background : SetCode) (switch mirror : TensorCode) :
    (s.reflectionFamily background switch mirror).left =
      s.tensor switch :: s.tensor mirror :: (s.palette background).left := by
  cases h : s.framework <;> simp [reflectionFamily, reflectionFamilyCode, palette, h]

@[simp] theorem reflectionFamily_right (s : Setting) (background : SetCode) (switch mirror : TensorCode) :
    (s.reflectionFamily background switch mirror).right = (s.palette background).right := by
  cases h : s.framework <;> simp [reflectionFamily, reflectionFamilyCode, palette, h]

@[simp] theorem reflectionFamily_equalities (s : Setting) (background : SetCode)
    (switch mirror : TensorCode) :
    (s.reflectionFamily background switch mirror).equalities = (s.palette background).equalities := by
  cases h : s.framework <;> simp [reflectionFamily, reflectionFamilyCode, palette, h]

theorem reflectionFamily_closed (s : Setting) (background : SetCode) (switch mirror : TensorCode)
    (hbackground : (s.palette background).ReflectionClosed)
    (hmirror : s.tensor mirror = (s.tensor switch).reflect) :
    (s.reflectionFamily background switch mirror).ReflectionClosed := by
  constructor
  · simp only [reflectionFamily_left, List.mem_cons]
    intro t h
    rcases h with rfl | rfl | h
    · exact Or.inr (Or.inl hmirror.symm)
    · exact Or.inl (by rw [hmirror, Signature.reflect_reflect])
    · exact Or.inr (Or.inr (hbackground.1 t h))
  · simpa only [reflectionFamily_right] using hbackground.2

end Setting

end Undec
