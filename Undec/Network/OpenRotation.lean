module

public import Undec.Network.CloseBoundary

/-! A cyclic shift changes the marked corner and reindexes the boundary tensor. -/

@[expose] public section

namespace Undec.Code

variable (c : Code)

abbrev rotateBoundary (k : ℕ) : Code := { c with legs := c.legs.rotate k }

private theorem rotateBoundary_rotation (k : ℕ) : c.legs ~r (c.rotateBoundary k).legs := ⟨k, rfl⟩

theorem rotateBoundary_wellFormed {K : Type} {q : ℕ} {p : Palette K q}
    (h : c.WellFormed p) (k : ℕ) : (c.rotateBoundary k).WellFormed p := by
  refine ⟨h.1, h.2.1, fun e => ?_⟩
  have perm := (c.rotateBoundary_rotation k).perm
  have h₀ := perm.count_eq (e, false)
  have h₁ := perm.count_eq (e, true)
  change _ + (c.legs.rotate k).count (e, false) = 1 ∧
    _ + (c.legs.rotate k).count (e, true) = 1 ∧ _ at ⊢
  simpa only [← h₀, ← h₁] using h.2.2 e

theorem rotateBoundary_isPlane {K : Type} {q : ℕ} {p : Palette K q}
    (h : c.WellFormed p) (hp : c.IsPlane) (k : ℕ) : (c.rotateBoundary k).IsPlane := by
  let t := c.rotateBoundary k
  have ht := c.rotateBoundary_wellFormed h k
  have rows : Network.VertexRows (c.canonicalRotation h) (t.legs.reverse :: t.vertexDartRows) :=
    (c.closedDartRows_vertexRows h).rotate_head (c.rotateBoundary_rotation k).reverse
  have hr : c.canonicalRotation h = t.canonicalRotation ht :=
    Equiv.ext (congrFun (rows.rotation_eq (t.closedDartRows_vertexRows ht)))
  obtain ⟨r, hmatch, euler⟩ := hp
  have he : t.vertexCount = c.vertexCount := by
    simp [t, vertexCount, List.rotate_eq_nil_iff]
  refine ⟨r, ?_, ?_⟩
  · rw [c.rotationMatches_unique h r hmatch, hr]
    exact t.canonicalRotation_matches ht
  · change (t.vertexCount : ℤ) - c.edgeCount + _ = _
    rw [he]
    exact euler

/-- A left rotation by `k` reads the old port at index `i + k` at its new index `i`. -/
def boundaryShift (n k : ℕ) [NeZero n] : Equiv.Perm (Fin n) :=
  Equiv.addRight ⟨k % n, Nat.mod_lt _ (NeZero.pos n)⟩

theorem boundaryShift_val (n k : ℕ) [NeZero n] (i : Fin n) :
    (boundaryShift n k i).val = (i.val + k) % n := by
  change (i.val + k % n) % n = (i.val + k) % n
  exact (Nat.add_mod_mod _ _ _)

variable {c}

theorem Realizes.rotate {K : Type} [CommSemiring K] {q n : ℕ} [NeZero n] {p : Palette K q}
    {V : (Fin n → Fin q) → K} (h : c.Realizes p V) (k : ℕ) :
    (c.rotateBoundary k).Realizes p (fun a => V (a ∘ (boundaryShift n k).symm)) := by
  classical
  let t := c.rotateBoundary k
  have width : t.legs.length = n := (List.length_rotate _ _).trans h.width
  refine ⟨width, c.rotateBoundary_wellFormed h.wellFormed k, c.rotateBoundary_isPlane h.wellFormed h.plane k,
    fun d hd => h.structural d ((c.rotateBoundary_rotation k).perm.mem_iff.mpr hd), ?_⟩
  intro a
  let e : Fin t.legs.length ≃ Fin c.legs.length :=
    ((finCongr width).trans (boundaryShift n k)).trans (finCongr h.width).symm
  have he (i : Fin t.legs.length) : t.legs.get i = c.legs.get (e i) := by
    change (c.legs.rotate k).get i = _
    rw [List.get_rotate]
    apply congrArg c.legs.get
    apply Fin.ext
    change (i.val + k) % c.legs.length = (boundaryShift n k (i.cast width)).val
    rw [boundaryShift_val, h.width]
    rfl
  have pin (s : Fin c.edgeCount → Fin q) :
      (∀ i, s (t.legs.get i).1 = a i) ↔ ∀ i, s (c.legs.get i).1 = (a ∘ e.symm) i := by
    constructor
    · intro hs i
      simpa only [he, Equiv.apply_symm_apply, Function.comp_apply] using hs (e.symm i)
    · intro hs i
      simpa only [he, Equiv.symm_apply_apply, Function.comp_apply] using hs (e i)
  have values : gadgetValue p t a = gadgetValue p c (a ∘ e.symm) := by
    unfold gadgetValue
    apply Finset.sum_congr rfl
    intro s _
    exact ite_congr (propext (pin s)) (fun _ => rfl) (fun _ => rfl)
  refine values.trans ((h.value (a ∘ e.symm)).trans ?_)
  apply congrArg V
  funext i
  simp [e]

end Undec.Code
