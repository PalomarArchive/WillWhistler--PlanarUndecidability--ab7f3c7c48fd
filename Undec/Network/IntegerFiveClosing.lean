module

public import Undec.Network.IntegerFiveFamilyData
public import Undec.Network.ClosingUpCaps
public import Undec.Network.FiveValueCaps
public import Undec.Network.BinaryEquality

/-! Noncancellation in the cap made from odd real tiles. -/

@[expose] public section

namespace Undec.IntegerFiveValues

open FiveValues Network.Caps
open scoped BigOperators

noncomputable section

private theorem dual_involutive : Function.Involutive dualIndex := by
  intro i
  fin_cases i <;> decide

private theorem dual_fixed (i : Fin 3) : dualIndex i = i ↔ i = 0 := by
  fin_cases i <;> decide

private theorem blockSize_dual (i : Fin 3) :
    Fourier.blockSize (activeCharacter (dualIndex i)) = Fourier.blockSize (activeCharacter i) := by
  fin_cases i <;> decide

variable {Γ : Type} [Group Γ] (A : FiveValues.Alphabet Γ) (ω : Qbar) (primitive : IsPrimitiveRoot ω 3)

local notation "L" => A.lettering ω primitive
local notation "δ" => (ω - ω ^ 2)

private theorem active_pair (i j : Fin 3) :
    (equality Qbar 5 2).onLetters ![(L).letter (activeLetter i), (L).letter (activeLetter j)] =
      if dualIndex i = j then (Fourier.blockSize (activeCharacter i) : Qbar) else 0 := by
  let e := Fourier.blockNumber 2 3
  have dual : activeCharacter (dualIndex i) = Fourier.dual (activeCharacter i) := by
    fin_cases i <;> decide
  have injective : Function.Injective activeCharacter := by decide
  have pair : activeCharacter j = Fourier.dual (activeCharacter i) ↔ dualIndex i = j := by
    rw [← dual, injective.eq_iff, eq_comm]
  calc
    _ = ∑ x : Fin 5, (L).letter (activeLetter i) x * (L).letter (activeLetter j) x := by
      simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using
        Lettering.equality_onLetters (by decide : 0 < 2)
          ![(L).letter (activeLetter i), (L).letter (activeLetter j)]
    _ = ∑ x : Fourier.Blocks 2 3, Fourier.blockLetter (-1) ω (activeCharacter i) x *
        Fourier.blockLetter (-1) ω (activeCharacter j) x := by
      simpa [Alphabet.lettering, Fourier.lettering, activeLetter, e] using
        Equiv.sum_comp e.symm (fun x : Fourier.Blocks 2 3 =>
          Fourier.blockLetter (-1) ω (activeCharacter i) x * Fourier.blockLetter (-1) ω (activeCharacter j) x)
    _ = _ := by
      simp only [Fourier.blockLetter_pairing (-1) ω (IsPrimitiveRoot.neg_one 0 (by decide)) primitive, pair]

private def edgeSign {e : ℕ} (base a : Fin e → Fin 5) (d : Fin e) : Qbar :=
  if base d = a d then 1 else -1

private theorem wordSign (word : List (Fin 3)) :
    (word.map fun i => if dualIndex i = i then (1 : Qbar) else -1).prod = (-1) ^ cycleCount word := by
  induction word with
  | nil => simp [cycleCount]
  | cons i word ih =>
    rw [List.map_cons, List.prod_cons, ih]
    simp only [dual_fixed]
    by_cases zero : i = 0
    · simp [cycleCount, zero]
    · simp [cycleCount, zero, pow_succ']

private theorem rowSigns {e : ℕ} (r : Row e) (word : List (Fin 3))
    (size : r.ports.length = word.length) (base a : Fin e → Fin 5)
    (fromWord : ∀ i : Fin word.length, base (r.ports.get (i.cast size.symm)) = activeLetter (word.get i))
    (fromDual : ∀ i : Fin word.length, a (r.ports.get (i.cast size.symm)) = activeLetter (dualIndex (word.get i))) :
    (r.ports.map (edgeSign base a)).prod = (-1) ^ cycleCount word := by
  rw [← wordSign]
  congr 1
  apply List.ext_getElem
  · simpa using size
  · intro j hb ha
    let i : Fin word.length := ⟨j, by simpa using ha⟩
    simp only [List.getElem_map]
    change edgeSign base a (r.ports.get (i.cast size.symm)) = if dualIndex (word.get i) = word.get i then 1 else -1
    have equation : word.get i = dualIndex (word.get i) ↔ dualIndex (word.get i) = word.get i := eq_comm
    simp only [edgeSign, fromWord i, fromDual i, activeLetter_injective.eq_iff, equation]

omit [Group Γ] in
private theorem coefficient_at_row {e : ℕ} {q : ℕ} (T : Lettering q Γ) (r : Row e)
    (left : List (Signature Qbar q)) {S : Signature Qbar q} (eq : r.listedTensor left = S)
    (a : Fin e → Fin q) : T.coefficient (r.listedTensor left) (r.onPorts a) =
      T.coefficient S (fun i => a (r.ports.get (i.cast (congrArg Signature.arity eq).symm))) := by
  subst S
  rfl

private theorem left_both {e : ℕ} (r : Row e) (words : List (List (Fin 3)))
    (valid : r.Valid (words.map (Network.ClosingUp.wordTile (L) activeLetter))) :
    r.Valid (words.map realTile) ∧ ∃ word ∈ words,
      r.listedTensor (words.map (Network.ClosingUp.wordTile (L) activeLetter)) =
        (L).tile (fun i => activeLetter (word.get i)) ∧
      r.listedTensor (words.map realTile) = realTile word := by
  obtain ⟨bound, arity⟩ := valid
  let j : Fin words.length := ⟨r.label, by simpa using bound⟩
  let word := words.get j
  have plain : (words.map (Network.ClosingUp.wordTile (L) activeLetter)).get ⟨r.label, bound⟩ =
      Network.ClosingUp.wordTile (L) activeLetter word := by simp [word, j, List.get_eq_getElem]
  have bound' : r.label < (words.map realTile).length := by rw [List.length_map]; exact j.isLt
  have signed : (words.map realTile).get ⟨r.label, bound'⟩ = realTile word := by simp [word, j, List.get_eq_getElem]
  have arity' : r.ports.length = ((words.map realTile).get ⟨r.label, bound'⟩).arity := by
    rw [plain] at arity
    rwa [signed]
  exact ⟨⟨bound', arity'⟩, word, List.get_mem _ _,
    (r.listedTensor_eq _ bound arity).trans plain, (r.listedTensor_eq _ bound' arity').trans signed⟩

private theorem left_scaling (c : Code) (rp : List (Signature Qbar 5)) (sp : List (Signature Qbar 5))
    (r : Row c.edgeCount) (word : List (Fin 3)) (odd : OddWord word)
    (plain : r.listedTensor rp = (L).tile (fun i => activeLetter (word.get i)))
    (signed : r.listedTensor sp = realTile word)
    (base : Fin c.edgeCount → Fin 5)
    (baseSupport : (L).coefficient (r.listedTensor rp) (r.onPorts base) ≠ 0) :
    (L).coefficient (r.listedTensor sp) (r.onPorts base) ≠ 0 ∧
    ∀ a : Fin c.edgeCount → Fin 5, (L).coefficient (r.listedTensor sp) (r.onPorts a) ≠ 0 →
      δ * (L).coefficient (r.listedTensor sp) (r.onPorts a) = (r.ports.map (edgeSign base a)).prod ∧
      ∀ d ∈ r.ports, ∃ i j : Fin 3, base d = activeLetter i ∧ a d = activeLetter j ∧
        (j = i ∨ j = dualIndex i) := by
  classical
  let size : r.ports.length = word.length := congrArg Signature.arity signed
  let port (a : Fin c.edgeCount → Fin 5) (i : Fin word.length) := a (r.ports.get (i.cast size.symm))
  let first (i : Fin word.length) := activeLetter (word.get i)
  let second (i : Fin word.length) := activeLetter (dualIndex (word.get i))
  have distinct : second ≠ first := by
    obtain ⟨i, active⟩ := oddWord_active odd
    intro eq
    exact active ((dual_fixed _).mp (activeLetter_injective (congrFun eq i)))
  have baseEq : first = port base := by
    have value : (L).coefficient (r.listedTensor rp) (r.onPorts base) =
        if first = port base then 1 else 0 :=
      (coefficient_at_row (L) r rp plain base).trans ((L).coefficient_tile first (port base))
    by_contra different
    exact baseSupport (value.trans (ite_eq_right different))
  have value (a : Fin c.edgeCount → Fin 5) : (L).coefficient (r.listedTensor sp) (r.onPorts a) =
      ((if first = port a then 1 else 0) - (if second = port a then 1 else 0)) / δ :=
    (coefficient_at_row (L) r sp signed a).trans (realTile_coefficient A ω primitive word (port a))
  have phase : δ ≠ 0 := phaseDifference_ne_zero primitive
  refine ⟨?_, fun a support => ?_⟩
  · rw [value, ← baseEq, ite_eq_left rfl, ite_eq_right distinct, sub_zero]
    exact one_div_ne_zero phase
  have options : first = port a ∨ second = port a := by
    by_contra! absent
    exact support (by rw [value, ite_eq_right absent.1, ite_eq_right absent.2, sub_self, zero_div])
  rcases options with same | flipped
  · have sameEdge (d) (mem : d ∈ r.ports) : ∃ i : Fin 3, base d = activeLetter i ∧ a d = activeLetter i := by
      obtain ⟨k, rfl⟩ := List.mem_iff_get.mp mem
      let i := k.cast size
      exact ⟨word.get i, (congrFun baseEq i).symm, (congrFun same i).symm⟩
    have signs : (r.ports.map (edgeSign base a)).prod = 1 := by
      rw [show r.ports.map (edgeSign base a) = r.ports.map (fun _ => (1 : Qbar)) from
        List.map_congr_left fun d mem => by
          obtain ⟨i, b, x⟩ := sameEdge d mem
          simp [edgeSign, b, x]]
      simp
    refine ⟨?_, fun d mem => ?_⟩
    · rw [value, ← same, ite_eq_left rfl, ite_eq_right distinct, sub_zero, signs]
      exact mul_one_div_cancel phase
    · obtain ⟨i, b, x⟩ := sameEdge d mem
      exact ⟨i, i, b, x, Or.inl rfl⟩
  · refine ⟨?_, fun d mem => ?_⟩
    · rw [value, ← flipped, ite_eq_left rfl, ite_eq_right (Ne.symm distinct), zero_sub,
        rowSigns r word size base a (fun i => (congrFun baseEq i).symm) (fun i => (congrFun flipped i).symm),
        odd.neg_one_pow, div_eq_mul_inv, ← mul_assoc, mul_comm δ, mul_assoc, mul_inv_cancel₀ phase, mul_one]
    · obtain ⟨k, rfl⟩ := List.mem_iff_get.mp mem
      let i := k.cast size
      exact ⟨word.get i, dualIndex (word.get i), (congrFun baseEq i).symm, (congrFun flipped i).symm, Or.inr rfl⟩

private theorem binary_row {e : ℕ} (r : Row e) (left : List (Signature Qbar 5))
    (valid : r.ValidStructural (binaryEqualityPalette left)) : r.label = 0 ∧ r.ports.length = 2 := by
  simpa [Row.ValidStructural, Row.Valid, binaryEqualityPalette, equality] using valid

private theorem factor_pair (c : Code) (sp : List (Signature Qbar 5)) (d f : Fin c.edgeCount)
    (a : Fin c.edgeCount → Fin 5) (i j : Fin 3) (hd : a d = activeLetter i) (hf : a f = activeLetter j) :
    c.structuralFactor (L) (binaryEqualityPalette sp) ⟨0, [d, f]⟩ a =
      if dualIndex i = j then (Fourier.blockSize (activeCharacter i) : Qbar) else 0 := by
  change (equality Qbar 5 2).onLetters (fun k =>
    (L).letter (a (([d, f] : List (Fin c.edgeCount)).get k))) = _
  have pair : (fun k : Fin 2 => (L).letter (a (([d, f] : List (Fin c.edgeCount)).get k))) =
      ![(L).letter (activeLetter i), (L).letter (activeLetter j)] := by
    funext k
    fin_cases k
    · exact congrArg (L).letter hd
    · exact congrArg (L).letter hf
  exact (congrArg (equality Qbar 5 2).onLetters pair).trans (active_pair A ω primitive i j)

private theorem right_scaling (c : Code) (sp : List (Signature Qbar 5)) (r : Row c.edgeCount)
    (valid : r.ValidStructural (binaryEqualityPalette sp)) (base a : Fin c.edgeCount → Fin 5)
    (related : ∀ d : Fin c.edgeCount, ∃ i j : Fin 3, base d = activeLetter i ∧ a d = activeLetter j ∧
      (j = i ∨ j = dualIndex i))
    (baseSupport : c.structuralFactor (L) (binaryEqualityPalette sp) r base ≠ 0)
    (support : c.structuralFactor (L) (binaryEqualityPalette sp) r a ≠ 0) :
    c.structuralFactor (L) (binaryEqualityPalette sp) r a =
      c.structuralFactor (L) (binaryEqualityPalette sp) r base ∧
    (r.ports.map (edgeSign base a)).prod = 1 := by
  obtain ⟨label, arity⟩ := binary_row r sp valid
  obtain ⟨d, f, ports⟩ := List.length_eq_two.mp arity
  have row : r = ⟨0, [d, f]⟩ := by cases r; simp_all
  subst r
  obtain ⟨i, k, b₁, a₁, change₁⟩ := related d
  obtain ⟨j, l, b₂, a₂, _⟩ := related f
  have basePair : dualIndex i = j := by
    by_contra different
    exact baseSupport ((factor_pair A ω primitive c sp d f base i j b₁ b₂).trans (ite_eq_right different))
  have pair : dualIndex k = l := by
    by_contra different
    exact support ((factor_pair A ω primitive c sp d f a k l a₁ a₂).trans (ite_eq_right different))
  constructor
  · rw [factor_pair A ω primitive c sp d f base i j b₁ b₂, ite_eq_left basePair,
      factor_pair A ω primitive c sp d f a k l a₁ a₂, ite_eq_left pair]
    rcases change₁ with rfl | rfl
    · rfl
    · rw [blockSize_dual]
  · have together : base d = a d ↔ base f = a f := by
      rw [b₁, b₂, a₁, a₂, activeLetter_injective.eq_iff, activeLetter_injective.eq_iff,
        ← basePair, ← pair, dual_involutive.injective.eq_iff]
    by_cases same : base d = a d
    · simp [edgeSign, same, together.mp same]
    · have diff : base f ≠ a f := mt together.mpr same
      simp [edgeSign, same, diff]

private theorem prod_sidePorts {e : ℕ} (rows : List (Row e)) (f : Fin e → Qbar) :
    ((sidePorts rows).map f).prod = (rows.map fun r => (r.ports.map f).prod).prod := by
  induction rows with
  | nil => rfl
  | cons r rows ih => simpa [sidePorts, List.map_append, List.prod_append] using congrArg ((r.ports.map f).prod * ·) ih

private theorem const_prod {α : Type} (rows : List α) (value : Qbar) :
    (rows.map fun _ => value).prod = value ^ rows.length := by simp

private theorem replace_by_real (words : List (List (Fin 3))) (odd : ∀ w ∈ words, OddWord w)
    (c : Code) (closed : c.legs = [])
    (well : c.WellFormed (binaryEqualityPalette (words.map (Network.ClosingUp.wordTile (L) activeLetter))))
    (nonzero : holant (binaryEqualityPalette (words.map (Network.ClosingUp.wordTile (L) activeLetter))) c ≠ 0) :
    c.WellFormed (binaryEqualityPalette (words.map realTile)) ∧
      holant (binaryEqualityPalette (words.map realTile)) c ≠ 0 := by
  classical
  let p := binaryEqualityPalette (words.map (Network.ClosingUp.wordTile (L) activeLetter))
  let s := binaryEqualityPalette (words.map realTile)
  have valid : c.WellFormed s := ⟨fun r mem => (left_both A ω primitive r words (well.1 r mem)).1,
    well.2.1, well.2.2⟩
  obtain ⟨base, plainSupport⟩ := c.exists_supported_of_holant_ne_zero (L) p well closed nonzero
  have left (r : Row c.edgeCount) (mem : r ∈ c.left) : c.constraintFactor (L) s r base ≠ 0 ∧
      ∀ a : Fin c.edgeCount → Fin 5, c.constraintFactor (L) s r a ≠ 0 →
        δ * c.constraintFactor (L) s r a = (r.ports.map (edgeSign base a)).prod ∧
        ∀ d ∈ r.ports, ∃ i j : Fin 3, base d = activeLetter i ∧ a d = activeLetter j ∧
          (j = i ∨ j = dualIndex i) := by
    obtain ⟨word, hword, plain, signed⟩ := (left_both A ω primitive r words (well.1 r mem)).2
    exact left_scaling A ω primitive c p.left s.left r word (odd word hword) plain signed base (plainSupport.1 r mem)
  have baseSupport : c.Supported (L) s base := ⟨fun r mem => (left r mem).1, plainSupport.2⟩
  have counts (d : Fin c.edgeCount) : (sidePorts c.left).count d = 1 ∧ (sidePorts c.right).count d = 1 := by
    simpa only [closed, List.count_nil, add_zero] using And.intro (well.2.2 d).1 (well.2.2 d).2.1
  have perm : (sidePorts c.left).Perm (sidePorts c.right) := List.perm_iff_count.mpr fun d =>
    (counts d).1.trans (counts d).2.symm
  let rightProduct := (c.right.map fun r => c.structuralFactor (L) s r base).prod
  have right_nonzero : rightProduct ≠ 0 := by
    intro zero
    obtain ⟨r, hr, factor⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp zero)
    exact baseSupport.2 r hr factor
  have weight (a : Fin c.edgeCount → Fin 5) (support : c.Supported (L) s a) :
      δ ^ c.left.length * c.configurationWeight (L) s a = rightProduct := by
    have related (d : Fin c.edgeCount) : ∃ i j : Fin 3, base d = activeLetter i ∧ a d = activeLetter j ∧
        (j = i ∨ j = dualIndex i) := by
      have here : d ∈ sidePorts c.left := List.count_pos_iff.mp ((counts d).1 ▸ Nat.one_pos)
      obtain ⟨r, hr, hd⟩ := List.mem_flatMap.mp here
      exact ((left r hr).2 a (support.1 r hr)).2 d hd
    have right (r : Row c.edgeCount) (mem : r ∈ c.right) :=
      right_scaling A ω primitive c s.left r (valid.2.1 r mem) base a related (baseSupport.2 r mem) (support.2 r mem)
    have rightSign : ((sidePorts c.right).map (edgeSign base a)).prod = 1 := by
      rw [prod_sidePorts]
      apply List.prod_eq_one
      intro x mem
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp mem
      exact (right r hr).2
    have leftSign : ((sidePorts c.left).map (edgeSign base a)).prod = 1 :=
      (perm.map (edgeSign base a)).prod_eq.trans rightSign
    unfold Code.configurationWeight
    rw [← mul_assoc, ← const_prod c.left δ, ← List.prod_map_mul]
    have scaledLeft : (c.left.map fun r => δ * c.constraintFactor (L) s r a).prod = 1 := by
      rw [← leftSign, prod_sidePorts]
      exact congrArg List.prod (List.map_congr_left fun r hr => ((left r hr).2 a (support.1 r hr)).1)
    rw [scaledLeft, one_mul]
    exact congrArg List.prod (List.map_congr_left fun r hr => (right r hr).1)
  let supported := Finset.univ.filter (c.Supported (L) s)
  have positive : 0 < supported.card := Finset.card_pos.mpr ⟨base, Finset.mem_filter.mpr ⟨Finset.mem_univ _, baseSupport⟩⟩
  have sum : δ ^ c.left.length * holant s c = (supported.card : Qbar) * rightProduct := calc
    _ = ∑ _ ∈ supported, rightProduct := by
      rw [c.holant_expansion (L) s valid closed, Finset.mul_sum]
      unfold supported
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : c.Supported (L) s a
      · rw [ite_eq_left h, weight a h]
      · have zero := not_ne_iff.mp ((c.configurationWeight_ne_zero_iff (L) s a).not.mpr h)
        rw [ite_eq_right h, zero, mul_zero]
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  refine ⟨valid, fun zero => ?_⟩
  rw [zero, mul_zero] at sum
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr positive.ne') right_nonzero) sum.symm

include A ω primitive in
/-- A picture over odd words remains a nonzero closure when its letters are
replaced by signed real tiles. In the Fourier expansion, each changed wire
has two changed ends and each changed tile contributes its sign. -/
theorem exists_odd_closure (relations : List (List (Fin 3))) (word : List (Fin 3))
    (odd : OddWord word) (oddRelator : ∀ w ∈ relations, OddWord w)
    (picture : NumberedPicture dualIndex (insert word (orientedRelators dualIndex (Network.ClosingUp.relators relations))) word) :
    ∃ c : Code, c.IsNetwork (allEqualitiesPalette ((word :: relations ++ relations.map inverseString).map realTile)) ∧
      c.Contains 0 ∧ holant (allEqualitiesPalette ((word :: relations ++ relations.map inverseString).map realTile)) c ≠ 0 := by
  let words := word :: (relations ++ relations.map inverseString)
  let wire := (equality Qbar 5 2).table
  have pair (i : Fin 3) : Network.ClosingUp.wireOnLetters (L) activeLetter wire i (dualIndex i) ≠ 0 := by
    change (equality Qbar 5 2).onLetters ![(L).letter (activeLetter i), (L).letter (activeLetter (dualIndex i))] ≠ 0
    rw [A.active_wire_value ω primitive]
    exact Nat.cast_ne_zero.mpr (Fourier.blockSize_pos (activeCharacter i)).ne'
  obtain ⟨c, ⟨closed, well, plane⟩, present, nonzero⟩ :=
    Network.ClosingUp.exists_closure_of_picture (L) activeLetter dualIndex relations word wire picture pair
  have palette : Network.ClosingUp.palette (L) activeLetter dualIndex relations word wire =
      binaryEqualityPalette (words.map (Network.ClosingUp.wordTile (L) activeLetter)) := rfl
  rw [palette] at well nonzero
  have odds (w : List (Fin 3)) (mem : w ∈ words) : OddWord w := by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact odd
    rcases List.mem_append.mp mem with mem | mem
    · exact oddRelator w mem
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp mem
    change Odd (cycleCount (inverseString v))
    rw [cycleCount_inverseString]
    exact oddRelator v hv
  obtain ⟨valid, signed⟩ := replace_by_real A ω primitive words odds c closed well nonzero
  exact ⟨c, ⟨closed, Code.wellFormed_allEqualities_of_binary valid, plane⟩, present,
    holant_binaryEquality_eq_all valid ▸ signed⟩

end

end Undec.IntegerFiveValues
