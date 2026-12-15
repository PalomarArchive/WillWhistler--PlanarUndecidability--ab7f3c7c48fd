module

public import Undec.Network.OpenGadget
public import Undec.Network.Coefficients
public import Undec.Core.Holant.Bridge.GadgetHardnessTransfer
public import Undec.Core.Holant.Bridge.PaletteLabelTableSemantics

/-! Append one left signature and substitute a fixed planar realization of it. -/

@[expose] public section

namespace Undec

open Undec.Core.Holant

/-- Preserve the coefficient presentation and append a constraint signature. -/
abbrev Presentation.appendLeft {d : ℕ} (P : Presentation d) (S : Signature P.K d) : Presentation d :=
  {P with palette := {P.palette with left := P.palette.left ++ [S]}}

@[simp] theorem Presentation.appendLeft_toHolant {d : ℕ} (P : Presentation d) (S : Signature P.K d) :
    (P.appendLeft S).toHolant = P.toHolant.extend [S.toHolant] [] := by
  change P.toHolant.withPalette (P.appendLeft S).palette.toHolant =
    P.toHolant.withPalette (P.toHolant.palette.extend [S.toHolant] [])
  apply congrArg P.toHolant.withPalette
  simp [Presentation.appendLeft, Presentation.toHolant, Palette.toHolant, Statement.Palette.extend]
  exact ⟨rfl, (List.append_nil _).symm⟩

/-- The appended label reads the appended signature at its original ordered ports. -/
theorem appendedLeft_get {α : Type*} (rows : List α) (s : α) (h : rows.length < (rows ++ [s]).length) :
    (rows ++ [s]).get ⟨rows.length, h⟩ = s := by
  rw [List.get_eq_getElem, List.getElem_append_right (le_refl _)]
  simp

private theorem appendedLeft_signature {K : Type} [Zero K] {d : ℕ} (p : Statement.Palette K d)
    (S : Statement.Signature K d) (x : Fin S.arity → Fin d) :
    Bridge.closedPaletteSignature (p.extend [S] []) S.arity (false, p.left.length) x =
      S.table (x ∘ Fin.revPerm) := by
  have hlen : p.left.length < (p.left ++ [S]).length := by simp
  let parse (T : Statement.Signature K d) := if h : S.arity = T.arity then
    T.table (fun port => x ((port.cast h.symm).rev)) else 0
  change (if h : p.left.length < (p.left ++ [S]).length then
    parse ((p.left ++ [S]).get ⟨p.left.length, h⟩) else 0) = _
  rw [dite_eq_left hlen]
  exact (congrArg parse (appendedLeft_get p.left S hlen)).trans (by simp [parse]; rfl)

private theorem onlyForeign_leftSingleton {K : Type} {d : ℕ} (p : Statement.Palette K d)
    (S : Statement.Signature K d) (arity : ℕ) (label : Bool × ℕ)
    (hv : Bridge.PaletteLabelValid (p.extend [S] []) arity label) (hf : Bridge.IsForeignLabel p label) :
    label = (false, p.left.length) ∧ arity = S.arity := by
  obtain ⟨side, j⟩ := label
  obtain ⟨i, hi, ha⟩ := hv
  cases side
  · have hj : j < p.left.length + 1 := by
      simpa [Bridge.paletteSide, Statement.Palette.extend, hi] using i.isLt
    have hforeign : p.left.length ≤ j := hf
    have he : j = p.left.length := by omega
    subst j
    refine ⟨rfl, ?_⟩
    have hs : (p.left ++ [S]).get i = S := by
      let i' : Fin (p.left ++ [S]).length := ⟨p.left.length, by simp⟩
      exact (congrArg (p.left ++ [S]).get (show i = i' from Fin.ext hi)).trans (appendedLeft_get _ _ _)
    exact ha.symm.trans (congrArg Statement.Signature.arity hs)
  · have hlt : j < p.right.length := by
      simpa [Bridge.paletteSide, Statement.Palette.extend, hi] using i.isLt
    exact (Nat.not_le_of_lt hlt hf).elim

/-- Substituting a single fixed left tensor needs only the realization at its appended index. -/
@[no_expose]
noncomputable def leftSingletonSubstitution {d : ℕ} (P : Statement.Presentation d)
    (S : Statement.Signature P.K d)
    (G : Bridge.AdjoinedGadgetRealization P [S] [] S.arity (false, P.palette.left.length)) :
    Bridge.FixedPaletteSubstitution P [S] [] where
  realization arity label hv hf := by
    obtain ⟨rfl, rfl⟩ := onlyForeign_leftSingleton P.palette S arity label hv hf
    exact G

/-- A native plane realization gives a standard substitution family for one appended constraint. -/
noncomputable def Code.leftSingletonSubstitution {d : ℕ} (c : Code) (P : Presentation d)
    (S : Signature P.K d) (hf : P.palette.equalities = false)
    (h : c.WellFormed P.palette) (hp : c.IsPlane)
    (width : c.legs.length = S.arity) (hs : ∀ i : Fin c.legs.length, (c.legs.get i).2 = true)
    (scalar : P.K) (hn : scalar ≠ 0)
    (value : ∀ x, gadgetValue P.palette c x = scalar * S.table (x ∘ (finCongr width).symm)) :
    Bridge.FixedPaletteSubstitution P.toHolant [S.toHolant] [] :=
  Undec.leftSingletonSubstitution P.toHolant S.toHolant
    (c.labelledOpen_adjoinedGadgetRealization P [S.toHolant] [] S.arity
      (false, P.toHolant.palette.left.length) h hp hf width hs scalar hn S.table value
      (by exact appendedLeft_signature P.toHolant.palette S.toHolant))

/-- Transfer exact counting hardness through the compiled one-label planar substitution. -/
theorem Presentation.hard_of_appendLeft {d : ℕ} (P : Presentation d) (S : Signature P.K d)
    (G : Bridge.FixedPaletteSubstitution P.toHolant [S.toHolant] [])
    (hard : Statement.IsSharpPHard (P.appendLeft S).toHolant) : Statement.IsSharpPHard P.toHolant := by
  rw [Presentation.appendLeft_toHolant] at hard
  exact Bridge.isSharpPHard_of_gadgetSubstitution P.toHolant [S.toHolant] [] G hard

private theorem get_singleton_index {α : Type*} {rows : List α} {s : α} (h : rows = [s])
    (index : Fin rows.length) : index.val = 0 ∧ rows.get index = s := by
  subst rows
  obtain ⟨i, hi⟩ := index
  have he : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
  subst i
  exact ⟨rfl, rfl⟩

/-- Relabel the two signatures of a single-site, single-wire palette at their exact target indices. -/
def singletonPaletteLabels {K : Type} {d : ℕ} (source target : Statement.Palette K d)
    (site wire : Statement.Signature K d) (hl : source.left = [site]) (hr : source.right = [wire])
    (i : Fin target.left.length) (j : Fin target.right.length)
    (hi : target.left.get i = site) (hj : target.right.get j = wire) :
    Statement.PaletteLabelTable source target where
  leftImages := [i.val]
  rightImages := [j.val]
  leftCorrect a := by
    obtain ⟨ha, hv⟩ := get_singleton_index hl a
    have hlookup : Statement.numericImage [i.val] a.val = i.val := by simp [Statement.numericImage, ha]
    let b : Fin target.left.length := ⟨Statement.numericImage [i.val] a.val, by rw [hlookup]; exact i.isLt⟩
    exact ⟨b.isLt, (congrArg target.left.get (show b = i from Fin.ext hlookup)).trans (hi.trans hv.symm)⟩
  rightCorrect a := by
    obtain ⟨ha, hv⟩ := get_singleton_index hr a
    have hlookup : Statement.numericImage [j.val] a.val = j.val := by simp [Statement.numericImage, ha]
    let b : Fin target.right.length := ⟨Statement.numericImage [j.val] a.val, by rw [hlookup]; exact j.isLt⟩
    exact ⟨b.isLt, (congrArg target.right.get (show b = j from Fin.ext hlookup)).trans (hj.trans hv.symm)⟩

/-- A nonzero projective factor for a nonzero tensor descends along a field embedding. -/
theorem Code.gadgetScalar_descends {K L : Type} [Field K] [Field L] {d n : ℕ} (f : K →+* L)
    (c : Code) (p : Palette K d) (width : c.legs.length = n) (S : (Fin n → Fin d) → K)
    (nonzero : ∃ x, S x ≠ 0) (scalar : L) (hs : scalar ≠ 0)
    (value : ∀ x, gadgetValue (p.map f) c x = scalar * f (S (x ∘ (finCongr width).symm))) :
    ∃ factor : K, factor ≠ 0 ∧ ∀ x, gadgetValue p c x = factor * S (x ∘ (finCongr width).symm) := by
  obtain ⟨a, ha⟩ := nonzero
  let e := finCongr width
  let x := a ∘ e
  let factor := gadgetValue p c x / S a
  have hx : x ∘ e.symm = a := funext fun i => congrArg a (e.apply_symm_apply i)
  have hf : f factor = scalar := by
    change f (gadgetValue p c x / S a) = scalar
    have hvalue := (gadgetValue_map f p c x).symm.trans (value x)
    rw [hx] at hvalue
    rw [map_div₀, hvalue, mul_div_cancel_right₀ _ ((map_ne_zero f).mpr ha)]
  refine ⟨factor, fun h => hs (hf.symm.trans (h ▸ f.map_zero)), fun y => f.injective ?_⟩
  rw [← gadgetValue_map, value y, map_mul, hf]

end Undec
