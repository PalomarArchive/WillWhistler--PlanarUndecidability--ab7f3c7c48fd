module

public import Undec.Network.ClosingUpCaps
public import Undec.Network.PresentedCaps
public import Undec.Network.TileEvaluation

/-! The closing-up criterion for a literal tile over a paired-wire palette. -/

@[expose] public section

namespace Undec.Network.ClosingUp

open Caps

variable {A Γ : Type} {q : ℕ}

private abbrev WordGroup (dual : A → A) (relations : List (List A)) :=
  PresentedGroup (presentationRelators dual (relators relations))

private noncomputable def degree (colour : A ↪ Fin q) (dual : A → A) (relations : List (List A))
    (c : Fin q) : WordGroup dual relations := by
  classical
  exact if h : ∃ a, colour a = c then PresentedGroup.of h.choose else 1

private theorem degree_colour (colour : A ↪ Fin q) (dual : A → A) (relations : List (List A)) (a : A) :
    degree colour dual relations (colour a) = PresentedGroup.of a := by
  have mem : ∃ b, colour b = colour a := ⟨a, rfl⟩
  rw [degree, dite_eq_left mem]
  exact congrArg PresentedGroup.of (colour.injective mem.choose_spec)

private theorem inverses_read (dual : A → A) (relations : List (List A)) (w : List A) :
    wordValue dual (relators relations) (inverseWord dual w) = (wordValue dual (relators relations) w)⁻¹ := by
  simp only [wordValue_eq_prod, inverseWord, List.map_map, List.map_reverse, List.prod_reverse_noncomm,
    Function.comp_def, generator_dual, inv_inv]

private theorem background_reads_one (dual : A → A) (relations : List (List A)) {w : List A}
    (member : w ∈ orientedRelators dual (relators relations)) : wordValue dual (relators relations) w = 1 := by
  rcases member with inRel | ⟨original, inRel, rfl⟩
  · exact wordValue_eq_one_of_rel dual _ inRel
  · rw [inverses_read, wordValue_eq_one_of_rel dual _ inRel, inv_one]

private theorem coefficient_cast (L : Lettering q Γ) {S T : Signature Qbar q} (same : S = T)
    (config : Fin S.arity → Fin q) :
    L.coefficient S config = L.coefficient T (config ∘ Fin.cast (congrArg Signature.arity same).symm) := by
  subst T
  rfl

private theorem onLetters_cast {S T : Signature Qbar q} (same : S = T)
    (config : Fin S.arity → Fin q → Qbar) :
    S.onLetters config = T.onLetters (config ∘ Fin.cast (congrArg Signature.arity same).symm) := by
  subst T
  rfl

private theorem ports_read_tile (L : Lettering q Γ) (colour : A → Fin q)
    {p : Palette Qbar q} {c : Code} (r : Row c.edgeCount) (a : Fin c.edgeCount → Fin q) {w : List A}
    (tile : r.listedTensor p.left = wordTile L colour w) (nonzero : c.constraintFactor L p r a ≠ 0) :
    r.ports.map a = w.map colour := by
  have width : r.ports.length = w.length := congrArg Signature.arity tile
  have supported : L.coefficient (L.tile (fun i : Fin w.length => colour (w.get i)))
      (r.onPorts a ∘ Fin.cast width.symm) ≠ 0 := (coefficient_cast L tile (r.onPorts a)) ▸ nonzero
  have fixed : (fun i : Fin w.length => colour (w.get i)) = r.onPorts a ∘ Fin.cast width.symm := by
    by_contra different
    exact supported ((L.coefficient_tile _ _).trans (ite_eq_right different))
  apply List.ext_getElem (by simpa only [List.length_map] using width)
  intro i hi hj
  simp only [List.getElem_map]
  exact (congrFun fixed ⟨i, by simpa only [List.length_map] using hj⟩).symm

private theorem keep_conjugates {G ι : Type*} [Group G] (selected : ι → Bool) (reading : ι → G) (value : G)
    {rows : List ι} {factors : List G} (follows : List.Forall₂ (fun i g => IsConj (reading i) g) rows factors)
    (read : ∀ i ∈ rows, reading i = if selected i then value else 1) :
    ∃ kept : List G, kept.length = rows.countP selected ∧ kept.prod = factors.prod ∧
      ∀ g ∈ kept, IsConj value g := by
  induction follows with
  | nil => exact ⟨[], rfl, rfl, by simp⟩
  | @cons i g rows factors relates _ ih =>
      obtain ⟨kept, length, prod, quality⟩ := ih (fun x hx => read x (List.mem_cons_of_mem _ hx))
      have first := read i List.mem_cons_self
      by_cases chosen : selected i
      · rw [ite_eq_left chosen] at first
        refine ⟨g :: kept, by simp [chosen, length], by simp [prod], ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · rwa [first] at relates
        · exact quality x hx
      · rw [ite_eq_right chosen] at first
        have unit : g = 1 := isConj_one_right.mp (first ▸ relates)
        exact ⟨kept, by simpa [chosen] using length, by simp [prod, unit], quality⟩

variable (L : Lettering q Γ) (colour : A ↪ Fin q) (dual : A → A)
variable (relations : List (List A)) (word : List A) (wire : (Fin 2 → Fin q) → Qbar)

/-- A nonzero closed network yields one conjugate of the designated word per
occurrence of its label. All relator and wire readings contribute the identity. -/
theorem conjugateProduct_of_closure {c : Code}
    (network : c.IsNetwork (palette L colour dual relations word wire))
    (nonzero : holant (palette L colour dual relations word wire) c ≠ 0)
    (offDual : ∀ a b, b ≠ dual a → wireOnLetters L colour wire a b = 0) :
    ConjugateProduct (List.replicate (c.switchCount 0) (wordValue dual (relators relations) word)) 1 := by
  classical
  let p := palette L colour dual relations word wire
  let enumerated := word :: (relations ++ relations.map (inverseWord dual))
  obtain ⟨closed, well, plane⟩ := network
  change c.WellFormed p at well
  obtain ⟨assign, support⟩ := c.exists_supported_of_holant_ne_zero L p well closed nonzero
  have portWord (r : Row c.edgeCount) (mem : r ∈ c.left) : ∃ w,
      r.ports.map assign = w.map colour ∧
        if r.label = 0 then w = word else w ∈ orientedRelators dual (relators relations) := by
    obtain ⟨bound, arity⟩ := well.1 r mem
    have listed : p.left = enumerated.map (wordTile L colour) := rfl
    let i : Fin enumerated.length := ⟨r.label, by simpa only [listed, List.length_map] using bound⟩
    let w := enumerated.get i
    have tile : r.listedTensor p.left = wordTile L colour w := by
      rw [r.listedTensor_eq _ bound arity]
      have here : ∀ (j : Fin p.left.length), j.val = i.val → p.left.get j = wordTile L colour w := by
        intro j same
        have get : p.left[j.val] = (enumerated.map (wordTile L colour))[j.val]'(listed ▸ j.isLt) := by
          simp only [listed]
        rw [List.get_eq_getElem, get, List.getElem_map]
        exact congrArg (wordTile L colour) (congrArg enumerated.get (Fin.ext same))
      exact here _ rfl
    have classified (j : Fin enumerated.length) : if j.val = 0 then enumerated.get j = word
        else enumerated.get j ∈ orientedRelators dual (relators relations) := by
      refine Fin.cases ?_ (fun n => ?_) j
      · rfl
      · rw [ite_eq_right (show n.succ.val ≠ 0 by simp), orientedRelators_iff_mem]
        exact List.get_mem (relations ++ relations.map (inverseWord dual)) n
    exact ⟨w, ports_read_tile L colour r assign tile (support.1 r mem), classified i⟩
  have active (e : Fin c.edgeCount) : ∃ a, colour a = assign e := by
    obtain ⟨⟨i, j⟩, rfl⟩ := (c.leftPortEquiv p well closed).surjective e
    let r := c.left.get i
    obtain ⟨w, letters, _⟩ := portWord r (List.get_mem _ i)
    have mem : assign (r.ports.get j) ∈ w.map colour := by
      rw [← letters]
      exact List.mem_map_of_mem (List.get_mem _ j)
    obtain ⟨a, _, same⟩ := List.mem_map.mp mem
    exact ⟨a, same⟩
  let deg := degree colour dual relations
  let L' : Lettering q (WordGroup dual relations) := ⟨L.letter, L.independent, deg⟩
  let label := c.degreeLabel L' assign
  let allRows := (c.left.map fun r => (r, false)) ++ (c.right.map fun r => (r, true))
  let read (v : Row c.edgeCount × Bool) := vertexReading label (v.1.ports.map (Code.tagDart v.2))
  let selected (v : Row c.edgeCount × Bool) := !v.2 && decide (v.1.label = 0)
  have leftRead (r : Row c.edgeCount) (mem : r ∈ c.left) :
      read (r, false) = if r.label = 0 then wordValue dual (relators relations) word else 1 := by
    obtain ⟨w, letters, loc⟩ := portWord r mem
    have h : read (r, false) = wordValue dual (relators relations) w := by
      simp only [read, vertexReading, List.map_map, Function.comp_def, label, Code.degreeLabel,
        L', Code.tagDart, Bool.false_eq_true, ite_false]
      change (r.ports.map (deg ∘ assign)).prod = _
      rw [← List.map_map, letters, List.map_map, wordValue_eq_prod]
      congr 1
      exact List.map_congr_left (fun a _ => degree_colour colour dual relations a)
    rw [h]
    by_cases which : r.label = 0
    · rw [ite_eq_left which] at loc ⊢
      exact congrArg (wordValue dual (relators relations)) loc
    · rw [ite_eq_right which] at loc ⊢
      exact background_reads_one dual relations loc
  have rightRead (r : Row c.edgeCount) (mem : r ∈ c.right) : read (r, true) = 1 := by
    have tensor := structuralTensor_eq_wire L colour dual relations word wire r (well.2.1 r mem)
    have width : r.ports.length = 2 := congrArg Signature.arity tensor
    obtain ⟨a, ha⟩ := active (r.ports.get ((0 : Fin 2).cast width.symm))
    obtain ⟨b, hb⟩ := active (r.ports.get ((1 : Fin 2).cast width.symm))
    have paired : b = dual a := by
      have hn := support.2 r mem
      have hf : c.structuralFactor L p r assign = wireOnLetters L colour wire a b := by
        refine (onLetters_cast tensor _).trans ?_
        apply congrArg (⟨2, wire⟩ : Signature Qbar q).onLetters
        funext i
        fin_cases i
        · exact congrArg L.letter ha.symm
        · exact congrArg L.letter hb.symm
      by_contra different
      exact hn (hf.trans (offDual a b different))
    simp only [read, vertexReading, List.map_map, Function.comp_def, label, Code.degreeLabel,
      L', Code.tagDart, ite_true]
    rw [← List.ofFn_get r.ports, List.map_ofFn, List.ofFn_congr width]
    simp only [List.ofFn_succ, List.ofFn_zero, Function.comp_apply, List.prod_cons, List.prod_nil, mul_one]
    change (deg (assign (r.ports.get ((0 : Fin 2).cast width.symm))))⁻¹ *
      (deg (assign (r.ports.get ((1 : Fin 2).cast width.symm))))⁻¹ = 1
    simp only [← ha, ← hb, deg, degree_colour, paired, generator_dual, inv_inv, inv_mul_cancel]
  have readings : c.vertexReadings label = allRows.map read := by
    simp only [Code.vertexReadings, Code.vertexDartRows, allRows, List.map_append, List.map_map]
    rfl
  have product := c.pictures_closed well plane closed label (c.degreeLabel_flip L' assign)
  rw [readings] at product
  obtain ⟨rowsInOrder, order, factors, conjugates, identity⟩ := product.ordered read allRows
  have readLaw (row : Row c.edgeCount × Bool) (mem : row ∈ rowsInOrder) :
      read row = if selected row then wordValue dual (relators relations) word else 1 := by
    rcases List.mem_append.mp (order.mem_iff.mp mem) with left | right
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp left
      simpa only [selected, Bool.not_false, Bool.true_and, decide_eq_true_eq] using leftRead r hr
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp right
      simpa only [selected, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false] using rightRead r hr
  obtain ⟨kept, copies, prod, kind⟩ := keep_conjugates selected read _ conjugates readLaw
  rw [order.countP_eq] at copies
  have count : kept.length = c.switchCount 0 := by
    simpa [allRows, selected, Code.switchCount, Function.comp_def] using copies
  refine ⟨kept, ?_, prod.trans identity⟩
  rw [List.map_replicate]
  apply List.Perm.of_eq
  refine List.eq_replicate_iff.mpr ⟨by simpa using count, ?_⟩
  intro u hu
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hu
  exact (ConjClasses.mk_eq_mk_iff_isConj.mpr (kind g hg)).symm

/-- Lemma 9.16. A tile closes up exactly when some positive number of conjugates
of its word multiply to one in the alphabet's presented group. -/
theorem closes_up_iff (involutive : Function.Involutive dual)
    (pair : ∀ a, wireOnLetters L colour wire a (dual a) ≠ 0)
    (offDual : ∀ a b, b ≠ dual a → wireOnLetters L colour wire a b = 0) :
    (∃ c : Code, c.IsNetwork (palette L colour dual relations word wire) ∧ c.Contains 0 ∧
      holant (palette L colour dual relations word wire) c ≠ 0) ↔
    ∃ k, 0 < k ∧ ConjugateProduct (List.replicate k (wordValue dual (relators relations) word)) 1 := by
  constructor
  · rintro ⟨c, net, present, nonzero⟩
    exact ⟨c.switchCount 0, (c.switchCount_pos_iff 0).mpr present,
      conjugateProduct_of_closure L colour dual relations word wire net nonzero offDual⟩
  · rintro ⟨k, positive, conjugates⟩
    obtain ⟨picture⟩ := numbered_picture_of_conjugateProduct dual involutive (relators relations) word positive conjugates
    exact exists_closure_of_picture L colour dual relations word wire picture pair

end Undec.Network.ClosingUp
