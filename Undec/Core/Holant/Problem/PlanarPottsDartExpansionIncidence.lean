module

public import Undec.Core.Holant.Problem.PlanarPottsDartExpansionCode

/-!
# Local validity of the fixed-palette dart expansion

The left dart rows use `EQ₃`; right rotation rows use `EQ₂` and
right paired-edge rows use the binary Potts interaction. These
facts are the local part of the eventual `RawCode.WellFormed` proof.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts

open Undec.Core.Holant.Statement

theorem dartLeftRow_valid {K : Type} [CommSemiring K]
    (weight : K) (input : PlanarPottsInput)
    (dart : Fin input.val.dartCount) :
    (dartLeftRow input dart).Valid (fixedPalette weight).left := by
  refine ⟨by simp [dartLeftRow, fixedPalette], ?_⟩
  simp [dartLeftRow, fixedPalette, equalitySignature]

theorem rotationIdentityRow_valid {K : Type} [CommSemiring K]
    (weight : K) (code : Source.MapCode)
    (dart : Fin code.dartCount) :
    (rotationIdentityRow code dart).Valid (fixedPalette weight).right := by
  refine ⟨by simp [rotationIdentityRow, fixedPalette], ?_⟩
  simp [rotationIdentityRow, fixedPalette, equalitySignature]

theorem pairedInteractionRow_valid {K : Type} [CommSemiring K]
    (weight : K) (code : Source.MapCode)
    (representative : Fin code.dartCount) :
    (pairedInteractionRow code representative).Valid
      (fixedPalette weight).right := by
  refine ⟨by simp [pairedInteractionRow, fixedPalette], ?_⟩
  simp [pairedInteractionRow, fixedPalette, interactionSignature]

theorem dartExpansionCode_left_valid
    {K : Type} [CommSemiring K]
    (weight : K) (input : PlanarPottsInput) :
    ∀ row ∈ (dartExpansionCode input).left,
      row.Valid (fixedPalette weight).left := by
  intro row hrow
  change row ∈ List.ofFn (dartLeftRow input) at hrow
  obtain ⟨dart, rfl⟩ := List.mem_ofFn.mp hrow
  exact dartLeftRow_valid weight input dart

theorem dartExpansionCode_right_valid
    {K : Type} [CommSemiring K]
    (weight : K) (input : PlanarPottsInput) :
    ∀ row ∈ (dartExpansionCode input).right,
      row.Valid (fixedPalette weight).right := by
  intro row hrow
  change row ∈ List.ofFn (rotationIdentityRow input.val) ++
      (edgeRepresentatives input.val).map
        (pairedInteractionRow input.val) at hrow
  rcases List.mem_append.mp hrow with hidentity | hinteraction
  · obtain ⟨dart, rfl⟩ := List.mem_ofFn.mp hidentity
    exact rotationIdentityRow_valid weight input.val dart
  · obtain ⟨representative, _, rfl⟩ :=
      List.mem_map.mp hinteraction
    exact pairedInteractionRow_valid weight input.val representative

/-- Distinct darts have disjoint triples of incidence labels, even
though the incoming rotation port is indexed by the inverse rotation. -/
theorem dartLeftRow_ports_disjoint_of_ne
    (input : PlanarPottsInput)
    {first second : Fin input.val.dartCount}
    (hne : first ≠ second) :
    (dartLeftRow input first).ports.Disjoint
      (dartLeftRow input second).ports := by
  let rotation :=
    input.val.rotationPermutation input.property.1
  have hval : first.val ≠ second.val := by
    intro heq
    exact hne (Fin.ext heq)
  have hprev :
      ((input.val.rotationPermutation input.property.1).symm first).val ≠
        ((input.val.rotationPermutation input.property.1).symm second).val := by
    intro heq
    apply hne
    exact rotation.symm.injective (Fin.ext heq)
  rw [List.disjoint_left]
  intro edge hfirst hsecond
  simp only [dartLeftRow, List.mem_cons, List.not_mem_nil,
    or_false] at hfirst hsecond
  rcases hfirst with hfirst | hfirst | hfirst <;>
    rcases hsecond with hsecond | hsecond | hsecond
  all_goals
    have heq := congrArg Fin.val (hfirst.symm.trans hsecond)
    dsimp [tailEdge, headEdge, interactionEdge] at heq
    omega

theorem dartExpansionCode_leftPorts_nodup
    (input : PlanarPottsInput) :
    (sidePorts (dartExpansionCode input).left).Nodup := by
  change (List.ofFn (dartLeftRow input) |>.flatMap Row.ports).Nodup
  rw [List.ofFn_eq_map, List.flatMap_map, List.nodup_flatMap]
  constructor
  · intro dart _
    have hdart := dart.isLt
    have hprevious :=
      ((input.val.rotationPermutation input.property.1).symm dart).isLt
    simp [dartLeftRow, tailEdge, headEdge, interactionEdge];
      omega
  · exact (List.nodup_finRange input.val.dartCount).pairwise_of_forall_ne
      (fun first _ second _ hne =>
        dartLeftRow_ports_disjoint_of_ne input hne)

/-- The three numeric edge blocks exhaust all incidence labels. -/
theorem edge_eq_tail_or_head_or_interaction
    (n : ℕ) (edge : Fin (3 * n)) :
    (∃ dart : Fin n, edge = tailEdge n dart) ∨
      (∃ dart : Fin n, edge = headEdge n dart) ∨
        (∃ dart : Fin n, edge = interactionEdge n dart) := by
  by_cases htail : edge.val < n
  · exact Or.inl ⟨⟨edge.val, htail⟩, Fin.ext rfl⟩
  · by_cases hhead : edge.val < 2 * n
    · right; left
      let dart : Fin n := ⟨edge.val - n, by omega⟩
      refine ⟨dart, Fin.ext ?_⟩
      dsimp [headEdge, dart]
      omega
    · right; right
      let dart : Fin n := ⟨edge.val - 2 * n, by omega⟩
      refine ⟨dart, Fin.ext ?_⟩
      dsimp [interactionEdge, dart]
      omega

private theorem dartLeftRow_mem
    (input : PlanarPottsInput)
    (dart : Fin input.val.dartCount) :
    dartLeftRow input dart ∈ (dartExpansionCode input).left := by
  change dartLeftRow input dart ∈ List.ofFn (dartLeftRow input)
  exact List.mem_ofFn.mpr ⟨dart, rfl⟩

theorem tailEdge_mem_dartExpansionLeft
    (input : PlanarPottsInput)
    (dart : Fin input.val.dartCount) :
    tailEdge _ dart ∈ sidePorts (dartExpansionCode input).left := by
  change tailEdge _ dart ∈
    (List.ofFn (dartLeftRow input)).flatMap Row.ports
  rw [List.mem_flatMap]
  exact ⟨dartLeftRow input dart,
    dartLeftRow_mem input dart, by simp [dartLeftRow]⟩

theorem interactionEdge_mem_dartExpansionLeft
    (input : PlanarPottsInput)
    (dart : Fin input.val.dartCount) :
    interactionEdge _ dart ∈ sidePorts (dartExpansionCode input).left := by
  change interactionEdge _ dart ∈
    (List.ofFn (dartLeftRow input)).flatMap Row.ports
  rw [List.mem_flatMap]
  exact ⟨dartLeftRow input dart,
    dartLeftRow_mem input dart, by simp [dartLeftRow]⟩

theorem headEdge_mem_dartExpansionLeft
    (input : PlanarPottsInput)
    (dart : Fin input.val.dartCount) :
    headEdge _ dart ∈ sidePorts (dartExpansionCode input).left := by
  let rotation := input.val.rotationPermutation input.property.1
  change headEdge _ dart ∈
    (List.ofFn (dartLeftRow input)).flatMap Row.ports
  rw [List.mem_flatMap]
  refine ⟨dartLeftRow input (rotation dart),
    dartLeftRow_mem input (rotation dart), ?_⟩
  simp only [dartLeftRow, List.mem_cons, List.not_mem_nil,
    or_false]
  right
  right
  change headEdge _ dart =
    headEdge _ ((input.val.rotationPermutation input.property.1).symm
      ((input.val.rotationPermutation input.property.1) dart))
  rw [Equiv.symm_apply_apply]

/-- Every edge label occurs once among the left dart rows. -/
theorem dartExpansionCode_left_count_one
    (input : PlanarPottsInput) :
    ∀ edge : Fin (dartExpansionCode input).edgeCount,
      (sidePorts (dartExpansionCode input).left).count edge = 1 := by
  intro edge
  let edge' : Fin (3 * input.val.dartCount) := edge
  have hmem : edge' ∈ sidePorts (dartExpansionCode input).left := by
    rcases edge_eq_tail_or_head_or_interaction
        input.val.dartCount edge' with
      ⟨dart, htail⟩ | ⟨dart, hhead⟩ | ⟨dart, hinteraction⟩
    · rw [htail]
      exact tailEdge_mem_dartExpansionLeft input dart
    · rw [hhead]
      exact headEdge_mem_dartExpansionLeft input dart
    · rw [hinteraction]
      exact interactionEdge_mem_dartExpansionLeft input dart
  exact List.count_eq_one_of_mem
    (dartExpansionCode_leftPorts_nodup input) hmem

/-- The two darts in a selected paired edge are distinct. -/
theorem pairedInteractionRow_ports_nodup
    (input : PlanarPottsInput)
    (representative : Fin input.val.dartCount) :
    (pairedInteractionRow input.val representative).ports.Nodup := by
  have hfixed := input.property.1.2.2 representative
  have hval : representative.val ≠
      (input.val.pairing representative).val := by
    intro heq
    exact hfixed (Fin.ext heq.symm)
  simpa [pairedInteractionRow, interactionEdge,
    Fin.ext_iff] using hval

theorem rotationIdentityRow_ports_nodup
    (code : Source.MapCode)
    (dart : Fin code.dartCount) :
    (rotationIdentityRow code dart).ports.Nodup := by
  have hbound := dart.isLt
  simp [rotationIdentityRow, tailEdge, headEdge]; omega

/-- Different selected graph-edge pairs have no dart in common. -/
theorem pairedInteractionRow_ports_disjoint_of_ne
    (input : PlanarPottsInput)
    {first second : Fin input.val.dartCount}
    (hfirst : first ∈ edgeRepresentatives input.val)
    (hsecond : second ∈ edgeRepresentatives input.val)
    (hne : first ≠ second) :
    (pairedInteractionRow input.val first).ports.Disjoint
      (pairedInteractionRow input.val second).ports := by
  have hfirstLt :=
    (mem_edgeRepresentatives_iff input.val first).mp hfirst
  have hsecondLt :=
    (mem_edgeRepresentatives_iff input.val second).mp hsecond
  have hinvolutive := input.property.1.2.1
  rw [List.disjoint_left]
  intro edge hmemFirst hmemSecond
  simp only [pairedInteractionRow, List.mem_cons,
    List.not_mem_nil, or_false] at hmemFirst hmemSecond
  rcases hmemFirst with hmemFirst | hmemFirst <;>
    rcases hmemSecond with hmemSecond | hmemSecond
  all_goals
    have heq := congrArg Fin.val (hmemFirst.symm.trans hmemSecond)
    dsimp [interactionEdge] at heq
    have hfirstBound := first.isLt
    have hsecondBound := second.isLt
    have hfirstPairBound := (input.val.pairing first).isLt
    have hsecondPairBound := (input.val.pairing second).isLt
    try omega
  · have hpair : first = input.val.pairing second :=
      Fin.ext (by omega)
    have hother : input.val.pairing first = second := by
      rw [hpair, hinvolutive second]
    omega
  · have hpair : input.val.pairing first = second :=
      Fin.ext (by omega)
    have hother : input.val.pairing second = first := by
      rw [← hpair, hinvolutive first]
    omega
  · have hpair : input.val.pairing first =
        input.val.pairing second := Fin.ext (by omega)
    exact hne (input.property.1.2.1.injective hpair)

theorem rotationIdentityRow_ports_disjoint_of_ne
    (code : Source.MapCode)
    {first second : Fin code.dartCount}
    (hne : first ≠ second) :
    (rotationIdentityRow code first).ports.Disjoint
      (rotationIdentityRow code second).ports := by
  have hval : first.val ≠ second.val :=
    fun heq => hne (Fin.ext heq)
  rw [List.disjoint_left]
  intro edge hfirst hsecond
  simp only [rotationIdentityRow, List.mem_cons,
    List.not_mem_nil, or_false] at hfirst hsecond
  rcases hfirst with hfirst | hfirst <;>
    rcases hsecond with hsecond | hsecond
  all_goals
    have heq := congrArg Fin.val (hfirst.symm.trans hsecond)
    dsimp [tailEdge, headEdge] at heq
    have hfirstBound := first.isLt
    have hsecondBound := second.isLt
    omega

theorem dartExpansionCode_rotationPorts_nodup
    (input : PlanarPottsInput) :
    (sidePorts (List.ofFn
      (rotationIdentityRow input.val))).Nodup := by
  change ((List.ofFn (rotationIdentityRow input.val)).flatMap
    Row.ports).Nodup
  rw [List.ofFn_eq_map, List.flatMap_map, List.nodup_flatMap]
  constructor
  · intro dart _
    exact rotationIdentityRow_ports_nodup input.val dart
  · exact (List.nodup_finRange input.val.dartCount).pairwise_of_forall_ne
      (fun first _ second _ hne =>
        rotationIdentityRow_ports_disjoint_of_ne input.val hne)

theorem dartExpansionCode_interactionPorts_nodup
    (input : PlanarPottsInput) :
    (sidePorts ((edgeRepresentatives input.val).map
      (pairedInteractionRow input.val))).Nodup := by
  unfold sidePorts
  rw [List.flatMap_map, List.nodup_flatMap]
  constructor
  · intro representative _
    exact pairedInteractionRow_ports_nodup input representative
  · exact (edgeRepresentatives_nodup input.val).pairwise_of_forall_ne
      (fun first hfirst second hsecond hne =>
        pairedInteractionRow_ports_disjoint_of_ne input
          hfirst hsecond hne)

theorem dartExpansionCode_rotationInteractionPorts_disjoint
    (input : PlanarPottsInput) :
    (sidePorts (List.ofFn (rotationIdentityRow input.val))).Disjoint
      (sidePorts ((edgeRepresentatives input.val).map
        (pairedInteractionRow input.val))) := by
  rw [List.disjoint_left]
  intro edge hrotation hinteraction
  have hlt : edge.val < 2 * input.val.dartCount := by
    rw [sidePorts, List.mem_flatMap] at hrotation
    obtain ⟨row, hrow, hedge⟩ := hrotation
    obtain ⟨dart, rfl⟩ := List.mem_ofFn.mp hrow
    simp only [rotationIdentityRow, List.mem_cons,
      List.not_mem_nil, or_false] at hedge
    rcases hedge with htail | hhead
    · rw [htail]
      dsimp [tailEdge]
      omega
    · rw [hhead]
      dsimp [headEdge]
      omega
  have hge : 2 * input.val.dartCount ≤ edge.val := by
    rw [sidePorts, List.mem_flatMap] at hinteraction
    obtain ⟨row, hrow, hedge⟩ := hinteraction
    obtain ⟨representative, _, rfl⟩ := List.mem_map.mp hrow
    simp only [pairedInteractionRow, List.mem_cons,
      List.not_mem_nil, or_false] at hedge
    rcases hedge with hfirst | hsecond
    · rw [hfirst]
      dsimp [interactionEdge]
      omega
    · rw [hsecond]
      dsimp [interactionEdge]
      omega
  omega

theorem dartExpansionCode_rightPorts_nodup
    (input : PlanarPottsInput) :
    (sidePorts (dartExpansionCode input).right).Nodup := by
  change (sidePorts (List.ofFn (rotationIdentityRow input.val) ++
    (edgeRepresentatives input.val).map
      (pairedInteractionRow input.val))).Nodup
  rw [sidePorts, List.flatMap_append, List.nodup_append']
  exact ⟨dartExpansionCode_rotationPorts_nodup input,
    dartExpansionCode_interactionPorts_nodup input,
    dartExpansionCode_rotationInteractionPorts_disjoint input⟩

/-- Exactly one member of each fixed-point-free paired-dart orbit is
the selected smaller representative. -/
theorem dart_or_pair_mem_edgeRepresentatives
    (input : PlanarPottsInput)
    (dart : Fin input.val.dartCount) :
    dart ∈ edgeRepresentatives input.val ∨
      input.val.pairing dart ∈ edgeRepresentatives input.val := by
  by_cases hlt : dart < input.val.pairing dart
  · exact Or.inl ((mem_edgeRepresentatives_iff input.val dart).mpr hlt)
  · right
    have hne := input.property.1.2.2 dart
    have hneval : (input.val.pairing dart).val ≠ dart.val := by
      intro heq
      exact hne (Fin.ext heq)
    have hpairlt : input.val.pairing dart < dart := by
      apply Fin.lt_def.mpr
      have hnot : ¬dart.val < (input.val.pairing dart).val :=
        hlt ∘ Fin.lt_def.mpr
      omega
    exact (mem_edgeRepresentatives_iff input.val _).mpr
      (by rw [input.property.1.2.1 dart]; exact hpairlt)

private theorem rotationIdentityRow_mem_right
    (input : PlanarPottsInput)
    (dart : Fin input.val.dartCount) :
    rotationIdentityRow input.val dart ∈
      (dartExpansionCode input).right := by
  change rotationIdentityRow input.val dart ∈
    List.ofFn (rotationIdentityRow input.val) ++
      (edgeRepresentatives input.val).map
        (pairedInteractionRow input.val)
  exact List.mem_append.mpr
    (Or.inl (List.mem_ofFn.mpr ⟨dart, rfl⟩))

private theorem pairedInteractionRow_mem_right
    (input : PlanarPottsInput)
    (representative : Fin input.val.dartCount)
    (hmem : representative ∈ edgeRepresentatives input.val) :
    pairedInteractionRow input.val representative ∈
      (dartExpansionCode input).right := by
  change pairedInteractionRow input.val representative ∈
    List.ofFn (rotationIdentityRow input.val) ++
      (edgeRepresentatives input.val).map
        (pairedInteractionRow input.val)
  exact List.mem_append.mpr
    (Or.inr (List.mem_map.mpr ⟨representative, hmem, rfl⟩))

theorem tailEdge_mem_dartExpansionRight
    (input : PlanarPottsInput)
    (dart : Fin input.val.dartCount) :
    tailEdge _ dart ∈ sidePorts (dartExpansionCode input).right := by
  change tailEdge _ dart ∈
    (List.ofFn (rotationIdentityRow input.val) ++
      (edgeRepresentatives input.val).map
        (pairedInteractionRow input.val)).flatMap Row.ports
  rw [List.mem_flatMap]
  exact ⟨rotationIdentityRow input.val dart,
    rotationIdentityRow_mem_right input dart,
    by simp [rotationIdentityRow]⟩

theorem headEdge_mem_dartExpansionRight
    (input : PlanarPottsInput)
    (dart : Fin input.val.dartCount) :
    headEdge _ dart ∈ sidePorts (dartExpansionCode input).right := by
  change headEdge _ dart ∈
    (List.ofFn (rotationIdentityRow input.val) ++
      (edgeRepresentatives input.val).map
        (pairedInteractionRow input.val)).flatMap Row.ports
  rw [List.mem_flatMap]
  exact ⟨rotationIdentityRow input.val dart,
    rotationIdentityRow_mem_right input dart,
    by simp [rotationIdentityRow]⟩

theorem interactionEdge_mem_dartExpansionRight
    (input : PlanarPottsInput)
    (dart : Fin input.val.dartCount) :
    interactionEdge _ dart ∈
      sidePorts (dartExpansionCode input).right := by
  change interactionEdge _ dart ∈
    (List.ofFn (rotationIdentityRow input.val) ++
      (edgeRepresentatives input.val).map
        (pairedInteractionRow input.val)).flatMap Row.ports
  rw [List.mem_flatMap]
  rcases dart_or_pair_mem_edgeRepresentatives input dart with
    hrepresentative | hpaired
  · exact ⟨pairedInteractionRow input.val dart,
      pairedInteractionRow_mem_right input dart hrepresentative,
      by simp [pairedInteractionRow]⟩
  · refine ⟨pairedInteractionRow input.val (input.val.pairing dart),
      pairedInteractionRow_mem_right input _ hpaired, ?_⟩
    simp [pairedInteractionRow, input.property.1.2.1 dart]

theorem dartExpansionCode_right_count_one
    (input : PlanarPottsInput) :
    ∀ edge : Fin (dartExpansionCode input).edgeCount,
      (sidePorts (dartExpansionCode input).right).count edge = 1 := by
  intro edge
  let edge' : Fin (3 * input.val.dartCount) := edge
  have hmem : edge' ∈ sidePorts (dartExpansionCode input).right := by
    rcases edge_eq_tail_or_head_or_interaction
        input.val.dartCount edge' with
      ⟨dart, htail⟩ | ⟨dart, hhead⟩ | ⟨dart, hinteraction⟩
    · rw [htail]
      exact tailEdge_mem_dartExpansionRight input dart
    · rw [hhead]
      exact headEdge_mem_dartExpansionRight input dart
    · rw [hinteraction]
      exact interactionEdge_mem_dartExpansionRight input dart
  exact List.count_eq_one_of_mem
    (dartExpansionCode_rightPorts_nodup input) hmem

theorem dartExpansionCode_wellFormed
    {K : Type} [CommSemiring K]
    (weight : K) (input : PlanarPottsInput) :
    (dartExpansionCode input).WellFormed
      (fixedPalette weight) := by
  exact ⟨dartExpansionCode_left_valid weight input,
    dartExpansionCode_right_valid weight input,
    dartExpansionCode_left_count_one input,
    dartExpansionCode_right_count_one input⟩

theorem dartExpansionCode_left_nonempty
    (input : PlanarPottsInput) :
    ∀ row : Fin (dartExpansionCode input).left.length,
      0 < ((dartExpansionCode input).left.get row).ports.length := by
  intro row
  have hmem := List.get_mem (dartExpansionCode input).left row
  change (dartExpansionCode input).left.get row ∈
    List.ofFn (dartLeftRow input) at hmem
  obtain ⟨dart, hrow⟩ := List.mem_ofFn.mp hmem
  rw [← hrow]
  change 0 < 3
  omega

end Undec.Core.Holant.Problem.Potts
