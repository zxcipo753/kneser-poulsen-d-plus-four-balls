import WallPair

/-! An orientation for all labeled pairs: choose the orthogonal frame only
once per unordered pair, then use its negative for the reverse orientation. -/
noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace ENNReal
namespace WallSlicing

theorem opposite_opposite {m} (R : E m ≃ₗᵢ[ℝ] E m) : opposite (opposite R) = R := by
  apply LinearIsometryEquiv.ext
  intro x
  change -(-R x) = R x
  exact neg_neg _

def chosenFrame {m} (n : E (m+1)) : E (m+1) ≃ₗᵢ[ℝ] E (m+1) := Classical.choose (align_first n)

theorem chosenFrame_spec {m} (n : E (m+1)) : chosenFrame n n = EuclideanSpace.single 0 ‖n‖ :=
  Classical.choose_spec (align_first n)

def directedFrame {m} {ι : Type*} [LinearOrder ι] (p : ι → E (m+1)) (i j : ι) :
    E (m+1) ≃ₗᵢ[ℝ] E (m+1) :=
  if i < j then chosenFrame (p j-p i) else opposite (chosenFrame (p i-p j))

theorem directedFrame_aligned {m} {ι : Type*} [LinearOrder ι] (p : ι → E (m+1)) (i j : ι) :
    directedFrame p i j (p j-p i) = EuclideanSpace.single 0 ‖p j-p i‖ := by
  by_cases h : i < j
  · simpa only [directedFrame,if_pos h] using chosenFrame_spec (p j-p i)
  · simpa only [directedFrame,if_neg h] using
      opposite_aligned (p j) (p i) (chosenFrame (p i-p j)) (chosenFrame_spec _)

theorem directedFrame_swap {m} {ι : Type*} [LinearOrder ι] (p : ι → E (m+1)) {i j : ι}
    (hij : i ≠ j) : directedFrame p j i = opposite (directedFrame p i j) := by
  rcases lt_or_gt_of_ne hij with h|h
  · simp [directedFrame,h,asymm h]
  · simp [directedFrame,h,asymm h,opposite_opposite]

#print axioms directedFrame_aligned
#print axioms directedFrame_swap
end WallSlicing
