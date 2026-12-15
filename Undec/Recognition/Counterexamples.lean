module

public import Undec.Recognition.RawValue

/-! Computable witness tests for vanishing and indistinguishability. -/

@[expose] public section

namespace Undec.Recognition

open RawClosed (rules WellFormed Plane value)

private theorem computable_of_primrec {A : Type*} [Primcodable A] {test : A → Prop}
    (h : PrimrecPred test) : ComputablePred test := by
  obtain ⟨inst, h⟩ := h
  exact ⟨inst, h.to_comp⟩

private def contains (raw : RawClosed) (label : ℕ) : Prop :=
  ∃ row ∈ raw.2.1, row.1 = label

private theorem contains_primrec : PrimrecRel contains := by
  open Primrec in
  have label : PrimrecRel fun (r : RawRow) (k : ℕ) => r.1 = k :=
    Primrec.eq.comp (fst.comp fst) snd
  exact label.exists_mem_list.comp (fst.comp (snd.comp fst)) snd

private theorem contains_rawClosed (c : Code) (label : ℕ) :
    contains (rawClosed c) label ↔ c.Contains label := by
  simp [contains, Code.Contains, rawClosed, rawRow]

private theorem network_iff (s : Setting) (code : SetCode) (raw : RawClosed) :
    raw.WellFormed (rules s code) ∧ raw.Plane ↔
      raw.InRange ∧ raw.toCode.IsNetwork (s.palette code) := by
  constructor
  · rintro ⟨wf, plane⟩
    have valid := (raw.wellFormed_iff_toCode s code wf.1).mp wf
    exact ⟨wf.1, rfl, valid, (raw.plane_iff_toCode wf.1 valid).mp plane⟩
  · rintro ⟨inRange, _, valid, plane⟩
    exact ⟨(raw.wellFormed_iff_toCode s code inRange).mpr valid,
      (raw.plane_iff_toCode inRange valid).mpr plane⟩

private theorem value_exact {K : Type} [CommSemiring K] (s : Setting) (entries : List K)
    (embed : K →+* Qbar) (hentries : entries.map embed = s.entries)
    (code : SetCode) (raw : RawClosed) (hr : raw.InRange)
    (hw : raw.toCode.WellFormed (s.palette code)) :
    holant (s.palette code) raw.toCode = embed (raw.value s entries code) := by
  have heq := s.map_paletteWithEntries entries embed hentries code
  rw [← heq, holant_map]
  have valid : raw.toCode.WellFormed (s.paletteWithEntries entries code) :=
    (Code.wellFormed_map_iff _ _ _).mp (heq.symm ▸ hw)
  rw [← RawClosed.value_rawClosed s entries code raw.toCode valid, raw.rawClosed_toCode hr]

private def checkVanishing {K : Type} [CommSemiring K] (s : Setting) (entries : List K)
    (target : SetCode × ℕ) (raw : RawClosed) : Prop :=
  raw.WellFormed (rules s target.1) ∧ raw.Plane ∧ contains raw target.2 ∧
    raw.value s entries target.1 ≠ 0

private theorem checkVanishing_iff {K : Type} [CommSemiring K] (s : Setting) (entries : List K)
    (embed : K →+* Qbar) (hinj : Function.Injective embed) (hentries : entries.map embed = s.entries)
    (target : SetCode × ℕ) (raw : RawClosed) :
    checkVanishing s entries target raw ↔ VanishingWitness s target raw := by
  constructor
  · rintro ⟨wf, plane, has, nz⟩
    obtain ⟨range, network⟩ := (network_iff s target.1 raw).mp ⟨wf, plane⟩
    have encoding := raw.rawClosed_toCode range
    refine ⟨raw.toCode, encoding, network, ?_, ?_⟩
    · exact (contains_rawClosed raw.toCode target.2).mp (encoding.symm ▸ has)
    · rw [value_exact s entries embed hentries target.1 raw range network.2.1, ← embed.map_zero]
      exact fun h => nz (hinj h)
  · rintro ⟨c, rfl, hnetwork, has, nz⟩
    have range := RawClosed.inRange_rawClosed c
    have reconstructed := RawClosed.toCode_rawClosed c hnetwork.1
    have hnet : (rawClosed c).toCode.IsNetwork (s.palette target.1) := reconstructed.symm ▸ hnetwork
    obtain ⟨wf, plane⟩ := (network_iff s target.1 _).mpr ⟨range, hnet⟩
    refine ⟨wf, plane, (contains_rawClosed c target.2).mpr has, fun hz => nz ?_⟩
    rw [← reconstructed, value_exact s entries embed hentries target.1 _ range hnet.2.1, hz,
      map_zero]

theorem vanishingWitness_computable {K : Type} [CommSemiring K] [Primcodable K]
    (s : Setting) (entries : List K) (embed : K →+* Qbar) (hinj : Function.Injective embed)
    (hentries : entries.map embed = s.entries)
    (add : Primrec₂ ((· + ·) : K → K → K)) (mul : Primrec₂ ((· * ·) : K → K → K)) :
    ComputablePred fun x : (SetCode × ℕ) × RawClosed => VanishingWitness s x.1 x.2 := by
  open Primrec in
  let T := (SetCode × ℕ) × RawClosed
  have data : Primrec (fun x : T => x.1.1) := fst.comp fst
  have wf := RawClosed.wellFormed_primrec.comp snd ((RawClosed.rules_primrec s).comp data)
  have plane : PrimrecPred fun x : T => x.2.Plane := RawClosed.plane_primrec.comp snd
  have selected : PrimrecPred fun x : T => contains x.2 x.1.2 :=
    contains_primrec.comp snd (snd.comp fst)
  have nonzero := (Primrec.eq.comp ((RawClosed.value_primrec s entries add mul).comp data snd)
    (const 0)).not
  exact (computable_of_primrec (wf.and (plane.and (selected.and nonzero)))).of_eq
    fun x => checkVanishing_iff s entries embed hinj hentries x.1 x.2

private def DifferingWitness (s : Setting) (code : SetCode × SetCode) (raw : RawClosed) : Prop :=
  rules s code.1 = rules s code.2 ∧ ∃ c : Code, rawClosed c = raw ∧ c.IsNetwork (s.palette code.1) ∧
    holant (s.palette code.1) c ≠ holant (s.palette code.2) c

private def checkDifferent {K : Type} [CommSemiring K] (s : Setting) (entries : List K)
    (code : SetCode × SetCode) (raw : RawClosed) : Prop :=
  rules s code.1 = rules s code.2 ∧
    (raw.WellFormed (rules s code.1) ∧ raw.Plane) ∧
    raw.value s entries code.1 ≠ raw.value s entries code.2

private theorem checkDifferent_iff {K : Type} [CommSemiring K] (s : Setting) (entries : List K)
    (embed : K →+* Qbar) (hinj : Function.Injective embed) (hentries : entries.map embed = s.entries)
    (code : SetCode × SetCode) (raw : RawClosed) :
    checkDifferent s entries code raw ↔ DifferingWitness s code raw := by
  constructor
  · rintro ⟨same, ⟨wf, plane⟩, diff⟩
    obtain ⟨range, network⟩ := (network_iff s code.1 raw).mp ⟨wf, plane⟩
    have other := (raw.wellFormed_iff_toCode s code.2 range).mp (same ▸ wf)
    refine ⟨same, raw.toCode, raw.rawClosed_toCode range, network, ?_⟩
    rw [value_exact s entries embed hentries code.1 raw range network.2.1,
      value_exact s entries embed hentries code.2 raw range other]
    exact fun heq => diff (hinj heq)
  · rintro ⟨same, c, rfl, hnet, diff⟩
    have range := RawClosed.inRange_rawClosed c
    have reconstructed := RawClosed.toCode_rawClosed c hnet.1
    have network : (rawClosed c).toCode.IsNetwork (s.palette code.1) := reconstructed.symm ▸ hnet
    have checked := (network_iff s code.1 _).mpr ⟨range, network⟩
    have other := ((rawClosed c).wellFormed_iff_toCode s code.2 range).mp (same ▸ checked.1)
    refine ⟨same, checked, fun heq => diff ?_⟩
    rw [← reconstructed, value_exact s entries embed hentries code.1 _ range network.2.1,
      value_exact s entries embed hentries code.2 _ range other, heq]

private theorem differingWitness_computable {K : Type} [CommSemiring K] [Primcodable K]
    (s : Setting) (entries : List K) (embed : K →+* Qbar) (hinj : Function.Injective embed)
    (hentries : entries.map embed = s.entries)
    (add : Primrec₂ ((· + ·) : K → K → K)) (mul : Primrec₂ ((· * ·) : K → K → K)) :
    ComputablePred fun x : (SetCode × SetCode) × RawClosed => DifferingWitness s x.1 x.2 := by
  open Primrec in
  let T := (SetCode × SetCode) × RawClosed
  have first : Primrec (fun x : T => x.1.1) := fst.comp fst
  have second : Primrec (fun x : T => x.1.2) := snd.comp fst
  have rules₁ := (RawClosed.rules_primrec s).comp first
  have rules₂ := (RawClosed.rules_primrec s).comp second
  have same := Primrec.eq.comp rules₁ rules₂
  have wf := RawClosed.wellFormed_primrec.comp snd rules₁
  have plane : PrimrecPred fun x : T => x.2.Plane := RawClosed.plane_primrec.comp snd
  have values := RawClosed.value_primrec s entries add mul
  have diff := (Primrec.eq.comp (values.comp first snd) (values.comp second snd)).not
  exact (computable_of_primrec (same.and ((wf.and plane).and diff))).of_eq
    fun x => checkDifferent_iff s entries embed hinj hentries x.1 x.2

theorem vanishingComplement_re (s : Setting)
    (test : ComputablePred fun x : (SetCode × ℕ) × RawClosed => VanishingWitness s x.1 x.2) :
    REPred fun x : SetCode × ℕ => ¬(x.2 < x.1.1.length ∧ (s.palette x.1).Vanishes x.2) := by
  classical
  have invalid : PrimrecPred fun x : SetCode × ℕ => ¬ x.2 < x.1.1.length :=
    (Primrec.nat_lt.comp Primrec.snd
      (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst))).not
  refine ((computable_of_primrec invalid).to_re.or test.to_re.exists).of_eq fun target => ?_
  constructor
  · rintro (outside | ⟨raw, c, _, network, contains, nonzero⟩) ⟨index, vanishes⟩
    · exact outside index
    · exact nonzero (vanishes c network contains)
  · intro absent
    by_cases index : target.2 < target.1.1.length
    · have fail : ¬ (s.palette target.1).Vanishes target.2 := fun h => absent ⟨index, h⟩
      unfold Palette.Vanishes at fail
      push Not at fail
      obtain ⟨c, network, contains, nonzero⟩ := fail
      exact Or.inr ⟨rawClosed c, c, rfl, network, contains, nonzero⟩
    · exact Or.inl index

private theorem indistinguishableComplement_re (s : Setting)
    (test : ComputablePred fun x : (SetCode × SetCode) × RawClosed => DifferingWitness s x.1 x.2) :
    REPred fun cc : SetCode × SetCode => ¬(s.palette cc.1).Indistinguishable (s.palette cc.2) := by
  classical
  have invalid : PrimrecPred fun x : SetCode × SetCode => rules s x.1 ≠ rules s x.2 :=
    (Primrec.eq.comp ((RawClosed.rules_primrec s).comp Primrec.fst)
      ((RawClosed.rules_primrec s).comp Primrec.snd)).not
  refine ((computable_of_primrec invalid).to_re.or test.to_re.exists).of_eq fun cc => ?_
  have shapes : rules s cc.1 = rules s cc.2 ↔
      (s.palette cc.1).left.map Signature.arity = (s.palette cc.2).left.map Signature.arity ∧
        (s.palette cc.1).right.map Signature.arity = (s.palette cc.2).right.map Signature.arity ∧
          (s.palette cc.1).equalities = (s.palette cc.2).equalities := by
    simp only [RawClosed.rules_eq, Prod.mk.injEq]
  constructor
  · rintro (mismatch | ⟨raw, _, c, _, network, diff⟩) ⟨left, right, mode, same⟩
    · exact mismatch (shapes.mpr ⟨left, right, mode⟩)
    · exact diff (same c network)
  · intro absent
    by_cases same : rules s cc.1 = rules s cc.2
    · obtain ⟨left, right, mode⟩ := shapes.mp same
      have fail : ¬∀ c : Code, c.IsNetwork (s.palette cc.1) →
          holant (s.palette cc.1) c = holant (s.palette cc.2) c :=
        fun h => absent ⟨left, right, mode, h⟩
      push Not at fail
      obtain ⟨c, network, diff⟩ := fail
      exact Or.inr ⟨rawClosed c, same, c, rfl, network, diff⟩
    · exact Or.inl same

/-- Recognition tests needed by the last two parts of Theorem B. -/
structure CounterexampleTests (s : Setting) : Prop where
  vanishing : REPred fun x : SetCode × ℕ => ¬(x.2 < x.1.1.length ∧ (s.palette x.1).Vanishes x.2)
  indistinguishability : REPred fun cc : SetCode × SetCode =>
    ¬(s.palette cc.1).Indistinguishable (s.palette cc.2)
  witness : ComputablePred fun x : (SetCode × ℕ) × RawClosed => VanishingWitness s x.1 x.2

theorem CounterexampleTests.noBound {s : Setting} (tests : CounterexampleTests s) :
    NoComputableBoundStatement s :=
  noComputableBound_of_witnessTest s tests.witness

theorem counterexampleTests {K : Type} [CommSemiring K] [Primcodable K]
    (s : Setting) (entries : List K) (embed : K →+* Qbar) (hinj : Function.Injective embed)
    (hentries : entries.map embed = s.entries)
    (add : Primrec₂ ((· + ·) : K → K → K)) (mul : Primrec₂ ((· * ·) : K → K → K)) :
    CounterexampleTests s := by
  have vanishing := vanishingWitness_computable s entries embed hinj hentries add mul
  have different := differingWitness_computable s entries embed hinj hentries add mul
  exact ⟨vanishingComplement_re s vanishing, indistinguishableComplement_re s different, vanishing⟩

theorem bipartite_counterexampleTests : CounterexampleTests bipartiteSetting :=
  counterexampleTests bipartiteSetting [0, 1] (Nat.castRingHom Qbar) Nat.cast_injective
    (by simp [bipartiteSetting]) Primrec.nat_add Primrec.nat_mul

theorem holant_counterexampleTests : CounterexampleTests holantSetting :=
  counterexampleTests holantSetting [0, 1] (Nat.castRingHom Qbar) Nat.cast_injective
    (by simp [holantSetting]) Primrec.nat_add Primrec.nat_mul

theorem csp_counterexampleTests (ω : Qbar) (hω : IsPrimitiveRoot ω 3) :
    CounterexampleTests (cspSetting ω) :=
  counterexampleTests (cspSetting ω) Eisenstein.entries (Eisenstein.embed ω hω)
    (Eisenstein.embed_injective ω hω) (Eisenstein.map_entries ω hω)
    Eisenstein.add_primrec Eisenstein.mul_primrec

/-- Assemble all four claims of Theorem B once the positive and negative
family cases, word-problem completeness, and costed hardness are supplied. -/
theorem undecidability_of_family {s : Setting} {n : ℕ} {relators : List (Word n)}
    {background : SetCode} {switch : Word n → TensorCode}
    (tests : CounterexampleTests s) (family : IsSwitchFamily s relators background switch)
    (complete : Sigma01Complete (IsTrivialWord relators)) (zero : s.entries.getD 0 0 = 0)
    (hard : ∀ w, IsTrivialWord relators w → ∃ P : Presentation s.domain,
      P.denotation = s.family background (switch w) ∧ TruthTableHard P) :
    UndecidabilityStatement s :=
  ⟨family.tractabilityUndecidable hard, family.finiteTypeUndecidable,
    family.vanishingComplete complete zero tests.vanishing tests.indistinguishability, tests.noBound⟩

end Undec.Recognition
