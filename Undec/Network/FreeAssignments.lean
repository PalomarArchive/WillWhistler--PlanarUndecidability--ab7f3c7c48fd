module

public import Undec.Network.FreeEdges

/-! Restricting the lettering expansion to finitely many free edges. -/

@[expose] public section

namespace Undec.Code

variable (c : Code) {q m : ℕ} {Γ : Type} (L : Lettering q Γ) (p : Palette Qbar q)
  {selected : ℕ → Bool}

/-- An enumeration of the free edges and the fixed letters at other edges. -/
structure Pinning (c : Code) (q m : ℕ) (selected : ℕ → Bool) where
  number : (c.freeEdges selected : Set (Fin c.edgeCount)) ≃ Fin m
  fixed : Fin c.edgeCount → Fin q

namespace Pinning

variable {c} (pinning : c.Pinning q m selected)

/-- Give a fixed letter or the variable assigned to an edge. -/
noncomputable def port (e : Fin c.edgeCount) : Fin q ⊕ Fin m := by
  classical
  exact if he : e ∈ c.freeEdges selected then .inr (pinning.number ⟨e, he⟩)
    else .inl (pinning.fixed e)

theorem port_free (e : (c.freeEdges selected : Set (Fin c.edgeCount))) :
    pinning.port e = .inr (pinning.number e) := by
  classical
  simp [port]

theorem port_fixed (e : Fin c.edgeCount) (he : e ∉ c.freeEdges selected) :
    pinning.port e = .inl (pinning.fixed e) := by
  classical
  simp [port, he]

/-- Extend an assignment of variables to all edges. -/
noncomputable def assign (a : Fin m → Fin q) (e : Fin c.edgeCount) : Fin q :=
  (pinning.port e).elim id a

theorem assign_fixed (a : Fin m → Fin q) (e : Fin c.edgeCount)
    (he : e ∉ c.freeEdges selected) : pinning.assign a e = pinning.fixed e := by
  rw [assign, pinning.port_fixed e he]
  rfl

theorem port_inr_injective {e f : Fin c.edgeCount} {k : Fin m}
    (he : pinning.port e = .inr k) (hf : pinning.port f = .inr k) : e = f := by
  classical
  have free (edge : Fin c.edgeCount) (h : pinning.port edge = .inr k) :
      edge ∈ c.freeEdges selected := by
    by_contra notMem
    rw [pinning.port_fixed edge notMem] at h
    cases h
  have eFree := free e he
  have fFree := free f hf
  have eq : pinning.number ⟨e, eFree⟩ = pinning.number ⟨f, fFree⟩ := by
    exact Sum.inr.inj ((pinning.port_free ⟨e, eFree⟩).symm.trans (he.trans
      (hf.symm.trans (pinning.port_free ⟨f, fFree⟩))))
  exact congrArg Subtype.val (pinning.number.injective eq)

def Agrees (a : Fin c.edgeCount → Fin q) : Prop :=
  ∀ e ∉ c.freeEdges selected, a e = pinning.fixed e

/-- Assignments of the free letters are in bijection with assignments
respecting all the fixed letters. -/
noncomputable def assignmentEquiv : (Fin m → Fin q) ≃
    {a : Fin c.edgeCount → Fin q // pinning.Agrees a} where
  toFun a := ⟨pinning.assign a, pinning.assign_fixed a⟩
  invFun a := fun i => a.val (pinning.number.symm i)
  left_inv a := by
    funext i
    change pinning.assign a (pinning.number.symm i).val = a i
    rw [assign, pinning.port_free, pinning.number.apply_symm_apply]
    rfl
  right_inv a := by
    apply Subtype.ext
    funext e
    change pinning.assign (fun i => a.val (pinning.number.symm i).val) e = a.val e
    by_cases he : e ∈ c.freeEdges selected
    · rw [assign, pinning.port_free ⟨e, he⟩]
      change a.val (pinning.number.symm (pinning.number ⟨e, he⟩)) = a.val e
      rw [pinning.number.symm_apply_apply]
    · exact (pinning.assign_fixed _ _ he).trans (a.property e he).symm

end Pinning

/-- After fixing the tiled edges from one supported assignment, only the
letters on the free edges need to be summed. -/
theorem gadget_expansion_on_free (h : c.WellFormed p) (tiles : L.TiledOutside p selected)
    (pinning : c.Pinning q m selected) (support : c.Supported L p pinning.fixed)
    (x : Fin c.legs.length → Fin q) : gadgetValue p c x =
      ∑ a : Fin m → Fin q, c.configurationWeight L p (pinning.assign a) *
        c.boundaryFactor L x (pinning.assign a) := by
  classical
  rw [c.gadget_expansion L p h]
  let term (a : Fin c.edgeCount → Fin q) :=
    c.configurationWeight L p a * c.boundaryFactor L x a
  calc
    _ = ∑ a with pinning.Agrees a, term a := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro a _ notMem
      have disagrees : ¬pinning.Agrees a := by simpa only [Finset.mem_filter, Finset.mem_univ,
        true_and] using notMem
      have unsupported : ¬c.Supported L p a := fun ha => disagrees fun e he =>
        c.supported_agree_of_not_free L p h tiles ha support e he
      have zero : c.configurationWeight L p a = 0 := by
        by_contra hn
        exact unsupported ((c.configurationWeight_ne_zero_iff L p a).mp hn)
      simp [term, zero]
    _ = ∑ a : {a : Fin c.edgeCount → Fin q // pinning.Agrees a}, term a.val := by
      exact Finset.sum_subtype _ (fun a => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) _
    _ = _ := (Fintype.sum_equiv pinning.assignmentEquiv _ _ fun _ => rfl).symm

end Undec.Code
