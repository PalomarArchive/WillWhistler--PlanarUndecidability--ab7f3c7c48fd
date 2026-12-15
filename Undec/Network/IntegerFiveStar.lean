module

public import Undec.Network.IntegerFiveEdge
public import Undec.Network.CloseBoundary

/-! A four-leg cubic gadget with one shared internal value. -/

@[expose] public section

namespace Undec.IntegerFiveValues

open scoped BigOperators Classical

/-- The central equality receives the two internal ports of each cubic
in inverse order. -/
abbrev cubicStarCentralPorts : List (Fin 12) := [2, 1, 5, 4, 8, 7, 11, 10]

/-- Four cubic vertices each use two adjacent ports at the same central
equality vertex. Their remaining ports appear in order around the boundary. -/
abbrev cubicStarCode (label : ℕ) : Code :=
  ⟨12, [⟨label, [0, 1, 2]⟩, ⟨label, [3, 4, 5]⟩, ⟨label, [6, 7, 8]⟩, ⟨label, [9, 10, 11]⟩],
    [⟨0, cubicStarCentralPorts⟩], [(0, true), (3, true), (6, true), (9, true)]⟩

variable {K : Type} [CommRing K] {p : Palette K 5}

theorem cubicStarCode_wellFormed (mode : p.equalities = true) (right : p.right = [])
    (j : Fin p.left.length) (signature : p.left.get j = cubicTensor K) :
    (cubicStarCode j.val).WellFormed p := by
  refine ⟨?_, ?_, fun e => ?_⟩
  · intro row mem
    have arity := congrArg Signature.arity signature
    simp only [cubicStarCode, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> exact ⟨j.isLt, arity.symm⟩
  · intro row mem
    change row ∈ [_] at mem
    obtain rfl := List.mem_singleton.mp mem
    exact Or.inr ⟨mode, (congrArg List.length right).symm, List.cons_ne_nil _ _⟩
  · exact of_decide_eq_true (by fin_cases e <;> rfl)

private def starRotation : Equiv.Perm (Fin 12 × Bool) where
  toFun d := (if d.2 then ![9, 5, 1, 0, 8, 4, 3, 11, 7, 6, 2, 10] d.1
    else ![1, 2, 0, 4, 5, 3, 7, 8, 6, 10, 11, 9] d.1, d.2)
  invFun d := (if d.2 then ![3, 2, 10, 6, 5, 1, 9, 8, 4, 0, 11, 7] d.1
    else ![2, 0, 1, 5, 3, 4, 8, 6, 7, 11, 9, 10] d.1, d.2)
  left_inv := by intro ⟨i, b⟩; cases b <;> fin_cases i <;> rfl
  right_inv := by intro ⟨i, b⟩; cases b <;> fin_cases i <;> rfl

private abbrev starMap : Core.Holant.Source.MapCode :=
  Core.Holant.Bridge.toMapCode ⟨12, [], []⟩ starRotation

private def mapStep (M : Core.Holant.Source.MapCode) (d : Fin M.dartCount) (rotate : Bool) :
    Fin M.dartCount := if rotate then M.rotation d else M.pairing d

private theorem path_reaches (M : Core.Holant.Source.MapCode) (d : Fin M.dartCount) (path : List Bool) :
    Relation.EqvGen M.ComponentStep d (path.foldl (mapStep M) d) := by
  induction path generalizing d with
  | nil => exact .refl _
  | cons step path ih =>
      have next : M.ComponentStep d (mapStep M d step) := by
        cases step
        · exact Or.inr rfl
        · exact Or.inl rfl
      exact .trans _ _ _ (.rel _ _ next) (ih _)

-- A short path from dart zero to each numbered dart. A false step crosses a wire.
private abbrev starPaths : Fin 24 → List Bool :=
  ![[], [false], [true], [true, false], [true, true], [true, true, false],
    [false, true, true, true, false], [false, true, true, true],
    [true, false, true, true, false], [true, false, true, true], [true, false, true, false],
    [true, false, true], [false, true, true, false], [false, true, true],
    [false, true, true, false, true], [false, true, true, false, true, false],
    [false, true, true, false, true, true], [true, false, true, true, true],
    [false, true, false], [false, true], [false, true, false, true],
    [false, true, false, true, false], [false, true, false, true, true],
    [false, true, false, true, true, false]]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1500000 in
private theorem starMap_planar : starMap.IsPlanar := by
  let rot : Fin 24 → Fin 24 :=
    ![2, 19, 4, 11, 0, 3, 8, 1, 10, 17, 6, 9, 14, 7, 16, 23, 12, 15, 20, 13, 22, 5, 18, 21]
  let pair : Fin 24 → Fin 24 :=
    ![1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14, 17, 16, 19, 18, 21, 20, 23, 22]
  have hrot : (show Fin 24 → Fin 24 from starMap.rotation) = rot := by
    funext i
    fin_cases i <;> exact of_decide_eq_true rfl
  have hpair : (show Fin 24 → Fin 24 from starMap.pairing) = pair := by
    funext i
    fin_cases i <;> exact of_decide_eq_true rfl
  let M : Core.Holant.Source.MapCode := ⟨24, rot, pair⟩
  have tables : starMap = M := congrArg₂ (Core.Holant.Source.MapCode.mk 24) hrot hpair
  have well : M.WellFormed :=
    tables ▸ Core.Holant.Bridge.toMapCode_wellFormed ⟨12, [], []⟩ starRotation
  have walks : ∀ d : Fin 24, (starPaths d).foldl (mapStep M) 0 = d := by decide
  have fromZero (d : Fin 24) : Relation.EqvGen M.ComponentStep 0 d :=
    (walks d) ▸ path_reaches M 0 (starPaths d)
  have connected : M.Connected := fun d e =>
    (M.mem_reachableFrom_iff_eqvGen well d e).mpr
      (.trans _ _ _ (.symm _ _ (fromZero d)) (fromZero e))
  have one : M.componentCount = 1 := M.componentCount_eq_one_of_connected connected (by decide)
  have euler : M.eulerCharacteristic = 2 := by decide
  have cert : M.IsPlanar := ⟨well, by rw [one, euler]; decide⟩
  exact tables.symm ▸ cert

theorem cubicStarCode_isPlane (mode : p.equalities = true) (right : p.right = [])
    (j : Fin p.left.length) (signature : p.left.get j = cubicTensor K) :
    (cubicStarCode j.val).IsPlane := by
  let c := cubicStarCode j.val
  let well := cubicStarCode_wellFormed mode right j signature
  have matching : RotationMatches c starRotation := by
    refine ⟨?_, ?_, ?_⟩
    · intro row mem
      change row ∈ (cubicStarCode j.val).left at mem
      simp only [cubicStarCode, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl <;> intro i <;> fin_cases i <;> simp [cyclicNext, starRotation]
    · intro row mem
      change row ∈ [_] at mem
      obtain rfl := List.mem_singleton.mp mem
      intro i
      fin_cases i <;> simp [cyclicNext, starRotation]
    · intro i
      fin_cases i <;> simp [c, cyclicNext, starRotation]
  apply (c.isPlane_iff_toMapCode well).mpr
  change (Core.Holant.Bridge.toMapCode c.toHolant (c.canonicalRotation well)).IsPlanar
  rw [← c.rotationMatches_unique well starRotation matching]
  exact starMap_planar

private def starPins (a : Fin 4 → Fin 5) (s : Fin 12 → Fin 5) : Prop :=
  s 0 = a 0 ∧ s 3 = a 1 ∧ s 6 = a 2 ∧ s 9 = a 3

private def starEqual (s : Fin 12 → Fin 5) : Prop :=
  ∀ e ∈ cubicStarCentralPorts, s e = s 1

private def starAssignment (a : Fin 4 → Fin 5) (u : Fin 5) : Fin 12 → Fin 5 :=
  ![a 0, u, u, a 1, u, u, a 2, u, u, a 3, u, u]

private def starAssignmentEquiv (a : Fin 4 → Fin 5) :
    Fin 5 ≃ {s : Fin 12 → Fin 5 // starPins a s ∧ starEqual s} where
  toFun u := ⟨starAssignment a u, ⟨⟨rfl, rfl, rfl, rfl⟩, by
    intro e mem
    simp only [cubicStarCentralPorts, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl⟩⟩
  invFun s := s.val 1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨s, ⟨⟨h0, h3, h6, h9⟩, e⟩⟩
    apply Subtype.ext
    funext i
    fin_cases i
    · exact h0.symm
    · rfl
    · exact (e 2 (by decide)).symm
    · exact h3.symm
    · exact (e 4 (by decide)).symm
    · exact (e 5 (by decide)).symm
    · exact h6.symm
    · exact (e 7 (by decide)).symm
    · exact (e 8 (by decide)).symm
    · exact h9.symm
    · exact (e 10 (by decide)).symm
    · exact (e 11 (by decide)).symm

private theorem centralValue (mode : p.equalities = true) (right : p.right = [])
    (s : Fin 12 → Fin 5) :
    structuralValue p s ⟨0, cubicStarCentralPorts⟩ = if starEqual s then 1 else 0 := by
  have eq : (∀ e ∈ cubicStarCentralPorts, ∀ e' ∈ cubicStarCentralPorts, s e = s e') ↔ starEqual s :=
    ⟨fun h e mem => h e mem 1 (by decide), fun h e mem e' mem' => (h e mem).trans (h e' mem').symm⟩
  simp only [structuralValue, mode, right, List.length_nil, and_self, ite_true, eq]

/-- All four cubic factors use the same internal value. -/
theorem cubicStarCode_gadgetValue (mode : p.equalities = true) (right : p.right = [])
    (j : Fin p.left.length) (signature : p.left.get j = cubicTensor K) (a : Fin 4 → Fin 5) :
    gadgetValue p (cubicStarCode j.val) a =
      ∑ u : Fin 5, ∏ i : Fin 4, (cubicEntry ![a i, u, u] : K) := by
  classical
  let value (s : Fin 12 → Fin 5) :=
    (cubicEntry ![s 0, s 1, s 2] : K) * (cubicEntry ![s 3, s 4, s 5] : K) *
      ((cubicEntry ![s 6, s 7, s 8] : K) * (cubicEntry ![s 9, s 10, s 11] : K))
  have pin (s : Fin 12 → Fin 5) :
      (∀ i : Fin 4, s (((cubicStarCode j.val).legs.get i).1) = a i) ↔ starPins a s := by
    refine ⟨fun h => ⟨h 0, h 1, h 2, h 3⟩, ?_⟩
    rintro ⟨h0, h1, h2, h3⟩ i
    fin_cases i <;> assumption
  have summand (s : Fin 12 → Fin 5) :
      (if ∀ i : Fin 4, s (((cubicStarCode j.val).legs.get i).1) = a i
        then (cubicStarCode j.val).weight p s else 0) =
        if starPins a s ∧ starEqual s then value s else 0 := by
    rw [show (cubicStarCode j.val).weight p s =
      value s * (if starEqual s then 1 else 0) by
        simp only [Code.weight, cubicStarCode, List.map_cons, List.map_nil, List.prod_cons,
          List.prod_nil, mul_one, cubicRowValue j signature, centralValue mode right]
        simp only [value, mul_assoc]]
    by_cases pins : starPins a s <;> by_cases equal : starEqual s <;>
      simp only [pin, pins, equal, mul_one, mul_zero, and_true, and_false, ite_true, ite_false]
  unfold gadgetValue
  refine (Finset.sum_congr rfl (fun s _ => summand s)).trans ?_
  rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ,
    ← Equiv.sum_comp (starAssignmentEquiv a) (fun s => value s.val)]
  apply Finset.sum_congr rfl
  intro u _
  rw [Fin.prod_univ_four]
  simp only [value, starAssignmentEquiv, Equiv.coe_fn_mk, starAssignment, mul_assoc]
  rfl

theorem cubicStarCode_realizes (mode : p.equalities = true) (right : p.right = [])
    (j : Fin p.left.length) (signature : p.left.get j = cubicTensor K) :
    (cubicStarCode j.val).Realizes p (fun a => ∑ u : Fin 5, ∏ i : Fin 4, (cubicEntry ![a i, u, u] : K)) := by
  refine ⟨rfl, cubicStarCode_wellFormed mode right j signature,
    cubicStarCode_isPlane mode right j signature, ?_, cubicStarCode_gadgetValue mode right j signature⟩
  intro d mem
  change d ∈ [(0, true), (3, true), (6, true), (9, true)] at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl <;> rfl

end Undec.IntegerFiveValues
