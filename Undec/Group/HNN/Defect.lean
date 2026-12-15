module

public import Undec.Group.HNN.CountComposition
public import Undec.Group.Homogenization

/-! Defects one and two for the pair and window counts in Section 7.1. -/

@[expose] public section

namespace Undec.HNN

variable {G : Type*} [Group G] {A B : Subgroup G}

/-- The two counts lose at most one and two, respectively, at a multiplication junction. -/
theorem count_defect_bounds (φ : A ≃* B) (g h : HNNExtension G A B φ) :
    |pairCount φ (g * h) - pairCount φ g - pairCount φ h| ≤ 1 ∧
      |windowCount φ (g * h) - windowCount φ g - windowCount φ h| ≤ 2 := by
  let left := reducedRepresentative φ g
  let right := reducedRepresentative φ h
  have hleft : left.prod φ = g := prod_reducedRepresentative φ g
  have hright : right.prod φ = h := prod_reducedRepresentative φ h
  obtain ⟨d⟩ := exists_productDecomposition φ left.toList right.toList right.head
    left.chain right.chain
  let product := d.word left.head
  have hprod : product.prod φ = g * h := by
    exact (d.word_prod left.head).trans
      (congrArg₂ (· * ·)
        ((prod_eq_head_mul_syllableProduct φ left).symm.trans hleft)
        ((prod_eq_head_mul_syllableProduct φ right).symm.trans hright))
  have hmiddleClasses := d.middle_classes left.chain right.chain
  have hmiddleLast := d.lastSign_rightMiddle left.chain right.chain
  have hmiddleLastPair :
      (pairClasses A B d.rightMiddle).getLast? =
        ((pairClasses A B d.leftMiddle).head?).map invertPairClass := by
    rw [hmiddleClasses, List.getLast?_reverse, List.head?_map]
  let leftEnd := appendCoefficient d.leftHead d.coefficient
  let headSign := lastSign d.leftHead
  let middleSign := firstSign d.leftMiddle
  let tailSign := firstSign d.rightTail
  let hm := hasTrivialPair (junctionClass A B d.leftHead d.leftMiddle)
  let mt := hasTrivialPair (junctionClass A B d.rightMiddle d.rightTail)
  let ht := hasTrivialPair (junctionClass A B leftEnd d.rightTail)
  constructor
  · have leftPairs : pairCount φ g = pairTotal (pairClasses A B left.toList) := by
      simpa only [hleft] using pairCount_prod φ left
    have rightPairs : pairCount φ h = pairTotal (pairClasses A B right.toList) := by
      simpa only [hright] using pairCount_prod φ right
    have prodPairs : pairCount φ (g * h) = pairTotal (pairClasses A B (leftEnd ++ d.rightTail)) := by
      rw [← hprod, pairCount_prod]
      rfl
    have pairLeft := pairTotal_pairClasses_append A B d.leftHead d.leftMiddle
    have pairRight := pairTotal_pairClasses_append A B d.rightMiddle d.rightTail
    have pairProd := pairTotal_pairClasses_append A B leftEnd d.rightTail
    rw [← d.left_split] at pairLeft
    rw [← d.right_split] at pairRight
    have pairMiddle :
        pairTotal (pairClasses A B d.rightMiddle) =
          -pairTotal (pairClasses A B d.leftMiddle) := by
      rw [hmiddleClasses, pairTotal_reverse_map_invert]
    have hformula :
        pairCount φ (g * h) - pairCount φ g - pairCount φ h =
          pairJunctionDifference headSign middleSign hm mt ht := by
      rw [prodPairs, leftPairs, rightPairs, pairProd, pairLeft, pairRight, pairMiddle,
        hmiddleLast, exponentValue_map_neg]
      simp only [leftEnd, pairClasses_appendCoefficient, lastSign_appendCoefficient]
      simp only [pairJunctionDifference, headSign, middleSign, hm, mt, ht, leftEnd]
      ring
    have hhm : hm → matchingJunction headSign middleSign :=
      matchingJunction_of_hasTrivialPair A B d.leftHead d.leftMiddle
    have hmt : mt → matchingJunction (middleSign.map Neg.neg) tailSign := by
      have hm := matchingJunction_of_hasTrivialPair A B d.rightMiddle d.rightTail
      rwa [hmiddleLast] at hm
    have hht : ht → matchingJunction headSign tailSign := by
      simpa only [leftEnd, ht, headSign, tailSign, lastSign_appendCoefficient] using
        matchingJunction_of_hasTrivialPair A B leftEnd d.rightTail
    rw [hformula]
    exact abs_pairJunctionDifference_le headSign middleSign tailSign hm mt ht hhm hmt hht
  · have leftWindows : windowCount φ g = windowTotal (pairClasses A B left.toList) := by
      simpa only [hleft] using windowCount_prod φ left
    have rightWindows : windowCount φ h = windowTotal (pairClasses A B right.toList) := by
      simpa only [hright] using windowCount_prod φ right
    have prodWindows :
        windowCount φ (g * h) = windowTotal (pairClasses A B (leftEnd ++ d.rightTail)) := by
      rw [← hprod, windowCount_prod]
      rfl
    have winLeft := windowTotal_pairClasses_append A B d.leftHead d.leftMiddle
    have winRight := windowTotal_pairClasses_append A B d.rightMiddle d.rightTail
    have winProd := windowTotal_pairClasses_append A B leftEnd d.rightTail
    rw [← d.left_split] at winLeft
    rw [← d.right_split] at winRight
    have winMiddle :
        windowTotal (pairClasses A B d.rightMiddle) =
          -windowTotal (pairClasses A B d.leftMiddle) := by
      rw [hmiddleClasses, windowTotal_reverse_map_invert]
    let headTurn := hasTurn ((pairClasses A B d.leftHead).getLast?)
    let middleTurn := hasTurn ((pairClasses A B d.leftMiddle).head?)
    let tailTurn := hasTurn ((pairClasses A B d.rightTail).head?)
    let headPair := hasTrivialPair ((pairClasses A B d.leftHead).getLast?)
    let middlePair := hasTrivialPair ((pairClasses A B d.leftMiddle).head?)
    let tailPair := hasTrivialPair ((pairClasses A B d.rightTail).head?)
    have hformula :
        windowCount φ (g * h) - windowCount φ g - windowCount φ h =
          neighboringTurnDifference hm mt ht headTurn middleTurn tailTurn +
            junctionTurnDifference headSign middleSign tailSign headPair middlePair tailPair := by
      rw [prodWindows, leftWindows, rightWindows, winProd, winLeft, winRight, winMiddle,
        hmiddleLast, hmiddleLastPair]
      simp only [leftEnd, pairClasses_appendCoefficient, lastSign_appendCoefficient,
        hasTrivialPair_map_invert, hasTurn_map_invert]
      simp only [neighboringTurnDifference, junctionTurnDifference, hm, mt, ht, leftEnd,
        headSign, middleSign, tailSign, headTurn, middleTurn, tailTurn, headPair, middlePair, tailPair]
      ring
    rw [hformula]
    exact abs_windowJunctionDifference_le headSign middleSign tailSign hm mt ht headTurn middleTurn
      tailTurn headPair middlePair tailPair

/-- The pair count, as a real-valued quasimorphism with defect bound one. -/
noncomputable def pairQuasimorphism (φ : A ≃* B) : Quasimorphism (HNNExtension G A B φ) where
  toFun g := (pairCount φ g : ℝ)
  defectBound := 1
  defectBound_nonneg := zero_le_one
  defect_le g h := by exact_mod_cast (count_defect_bounds φ g h).1

/-- The window count, as a real-valued quasimorphism with defect bound two. -/
noncomputable def windowQuasimorphism (φ : A ≃* B) : Quasimorphism (HNNExtension G A B φ) where
  toFun g := (windowCount φ g : ℝ)
  defectBound := 2
  defectBound_nonneg := by norm_num
  defect_le g h := by exact_mod_cast (count_defect_bounds φ g h).2

theorem pairQuasimorphism_antisymmetric (φ : A ≃* B) :
    Quasimorphism.Antisymmetric (pairQuasimorphism φ) := by
  intro g
  change (pairCount φ g⁻¹ : ℝ) = -(pairCount φ g : ℝ)
  exact_mod_cast pairCount_inv φ g

theorem windowQuasimorphism_antisymmetric (φ : A ≃* B) :
    Quasimorphism.Antisymmetric (windowQuasimorphism φ) := by
  intro g
  change (windowCount φ g⁻¹ : ℝ) = -(windowCount φ g : ℝ)
  exact_mod_cast windowCount_inv φ g

end Undec.HNN
