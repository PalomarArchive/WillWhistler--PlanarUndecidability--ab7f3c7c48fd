module

public import Undec.Network.TileEvaluation

/-! Finite local factor libraries for the finite-type argument. -/

@[expose] public section

namespace Undec

namespace Lettering

variable {q : ℕ} {Γ : Type} (L : Lettering q Γ)

/-- Evaluate a structural form with pinned letters on the left of the sum
and variables on the right. -/
noncomputable def partialFactor {m : ℕ} (S : Signature Qbar q)
    (ports : Fin S.arity → Fin q ⊕ Fin m) (a : Fin m → Fin q) : Qbar :=
  S.onLetters (fun j => L.letter ((ports j).elim id a))

/-- The remaining structural factors have finitely many values up to scalar
for any fixed finite set of variables. Each free edge appears at most once. -/
def Tame (p : Palette Qbar q) : Prop :=
  ∀ m, ∃ forms : Set ((Fin m → Fin q) → Qbar), forms.Finite ∧
    ∀ (e : ℕ) (r : Row e), r.ValidStructural p →
      ∀ ports : Fin r.ports.length → Fin q ⊕ Fin m,
        (∃ j k, ports j = .inr k) →
        (∀ i j k, ports i = .inr k → ports j = .inr k → i = j) →
        ∃ f ∈ forms, ∃ a : Qbar, ∀ state,
          L.partialFactor (r.structuralTensor p) ports state = a * f state

/-- A finite structural side is tame for every lettering. -/
theorem tame_of_finite (p : Palette Qbar q) (finite : p.equalities = false) : L.Tame p := by
  intro m
  classical
  let Name := Σ j : Fin p.right.length, Fin (p.right.get j).arity → Fin q ⊕ Fin m
  let form (j : Name) := L.partialFactor (p.right.get j.1) j.2
  refine ⟨Set.range form, Set.finite_range _, ?_⟩
  intro e r hr ports _ _
  have valid : r.Valid p.right := by simpa [Row.ValidStructural, finite] using hr
  obtain ⟨hlabel, harity⟩ := valid
  let j : Fin p.right.length := ⟨r.label, hlabel⟩
  have same : r.structuralTensor p = p.right.get j :=
    (r.structuralTensor_eq_listed p hlabel).trans (r.listedTensor_eq p.right hlabel harity)
  have transport (S T : Signature Qbar q) (h : S = T) (args : Fin S.arity → Fin q ⊕ Fin m) :
      L.partialFactor S args = L.partialFactor T (args ∘ Fin.cast (congrArg Signature.arity h).symm) := by
    subst T
    rfl
  let args : Fin (p.right.get j).arity → Fin q ⊕ Fin m := ports ∘ Fin.cast harity.symm
  refine ⟨form ⟨j, args⟩, ⟨⟨j, args⟩, rfl⟩, 1, ?_⟩
  intro state
  rw [one_mul]
  exact congrFun (transport _ _ same ports) state

end Lettering

namespace Network

/-- Lists of bounded length using a fixed finite set of entries form a finite family. -/
theorem finite_bounded_lists {A : Type*} {T : Set A} (hT : T.Finite) (bound : ℕ) :
    {ls : List A | ls.length ≤ bound ∧ ∀ x ∈ ls, x ∈ T}.Finite := by
  classical
  let : Fintype T := hT.fintype
  let names := Σ k : Fin (bound + 1), Fin k.val → T
  let decode (p : names) : List A := List.ofFn fun j => (p.2 j).val
  apply (Set.finite_range decode).subset
  rintro ls ⟨short, hls⟩
  refine ⟨⟨⟨ls.length, Nat.lt_succ_of_le short⟩,
    fun i => ⟨ls.get i, hls _ (List.get_mem ls i)⟩⟩, ?_⟩
  exact List.ofFn_get ls

/-- A contraction over finitely many variables, with bounded lists of local
factors and a finite boundary library, ranges over a finite family. -/
theorem finite_contractions {Vars X : Type*} [Fintype Vars] {T : Set (Vars → Qbar)}
    {B : Set (Vars → X → Qbar)} (Tfinite : T.Finite) (Bfinite : B.Finite) (bound : ℕ) :
    {tensor : X → Qbar | ∃ factors : List (Vars → Qbar),
      (factors.length ≤ bound ∧ ∀ f ∈ factors, f ∈ T) ∧
      ∃ boundary ∈ B, tensor = fun x => ∑ a, (factors.map (fun f => f a)).prod * boundary a x}.Finite := by
  let factors := {fs : List (Vars → Qbar) | fs.length ≤ bound ∧ ∀ f ∈ fs, f ∈ T}
  let evaluate (data : List (Vars → Qbar) × (Vars → X → Qbar)) (x : X) : Qbar :=
    ∑ a, (data.1.map (fun f => f a)).prod * data.2 a x
  have finite := ((finite_bounded_lists Tfinite bound).prod Bfinite).image evaluate
  apply finite.subset
  rintro tensor ⟨fs, legal, boundary, hb, rfl⟩
  exact ⟨(fs, boundary), ⟨legal, hb⟩, rfl⟩

end Network

end Undec
