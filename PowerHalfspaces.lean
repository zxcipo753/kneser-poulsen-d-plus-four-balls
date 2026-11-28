import WallMotion

noncomputable section
open Set MeasureTheory
open scoped RealInnerProductSpace
open WallSlicing PowerCells
namespace PowerHalfspaces

theorem norm_cut {m} (a b z : WallSlicing.E (m+1)) (r rv : ℝ) (hb : b ≠ a) :
    ⟪unitNormal a b,z⟫ ≤ intercept a b r rv ↔
      2*⟪z,b-a⟫ ≤ ‖b-a‖^2+r^2-rv^2 := by
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hb)
  rw [unitNormal,real_inner_smul_left,real_inner_comm (b-a) z,intercept,le_div_iff₀ (by positivity)]
  have hh (v : ℝ) : ‖b-a‖⁻¹ * v * (2 * ‖b-a‖) = 2*v := by
    field_simp; ring
  rw [hh]

theorem norm_far {m} (a b z : WallSlicing.E (m+1)) (r rv : ℝ) (hb : b ≠ a) :
    intercept a b r rv ≤ ⟪unitNormal a b,z⟫ ↔
      ‖b-a‖^2+r^2-rv^2 ≤ 2*⟪z,b-a⟫ := by
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hb)
  rw [unitNormal,real_inner_smul_left,real_inner_comm (b-a) z,intercept,div_le_iff₀ (by positivity)]
  have hh (v : ℝ) : ‖b-a‖⁻¹ * v * (2 * ‖b-a‖) = 2*v := by
    field_simp; ring
  rw [hh]

theorem cut_iff {m} (a b z : WallSlicing.E (m+1)) (r rv : ℝ) (hb : b ≠ a) :
    ⟪unitNormal a b,z⟫ ≤ intercept a b r rv ↔ power a r (z+a) ≤ power b rv (z+a) :=
  (norm_cut a b z r rv hb).trans (centered_near a b z r rv).symm

theorem farCut_iff {m} (a b z : WallSlicing.E (m+1)) (r rv : ℝ) (hb : b ≠ a) :
    intercept a b r rv ≤ ⟪unitNormal a b,z⟫ ↔ power b rv (z+a) ≤ power a r (z+a) :=
  (norm_far a b z r rv hb).trans (centered_far a b z r rv).symm

theorem wall_mem {m n : ℕ} (p : Fin n → WallSlicing.E (m+1)) (r : Fin n → ℝ)
    (i j : Fin n) (inj : Function.Injective p) (hji : j ≠ i)
    (O : WallSlicing.E (m+1) ≃ₗᵢ[ℝ] WallSlicing.E (m+1))
    (hO : O (p j-p i) = EuclideanSpace.single 0 ‖p j-p i‖)
    (far : Bool) (s : ℝ) (z : WallSlicing.E m) :
    let H := intercept (p i) (p j) (r i) (r j)
    let x := O.symm (joinCoords H z)
    z ∈ cutSlice (p i) (r i) p r O H far s ↔
      ‖x‖^2 ≤ r i^2+s ∧ ∀ k, k ≠ i → k ≠ j →
        if far then intercept (p i) (p k) (r i) (r k) ≤ ⟪unitNormal (p i) (p k),x⟫
        else ⟪unitNormal (p i) (p k),x⟫ ≤ intercept (p i) (p k) (r i) (r k) := by
  dsimp only
  let H := intercept (p i) (p j) (r i) (r j)
  let x := O.symm (joinCoords H z)
  have he : chart (p i) O H z = x+p i := rfl
  have ht : power (p j) (r j) (x+p i) = power (p i) (r i) (x+p i) := by
    have h : chart (p i) O H z ∈ range (chart (p i) O H) := ⟨z,rfl⟩
    rwa [range_chart _ _ _ _ (inj.ne hji) O hO,Set.mem_setOf_eq,he] at h
  have hball : power (p i) (r i) (x+p i) ≤ s ↔ ‖x‖^2 ≤ r i^2+s := by
    simp only [power,dist_eq_norm,add_sub_cancel_right]
    constructor <;> intro hh <;> linarith
  change z ∈ cutSlice (p i) (r i) p r O H far s ↔ ‖x‖^2 ≤ r i^2 + s ∧ _
  unfold cutSlice
  simp only [Set.mem_setOf_eq, he,hball]
  apply and_congr_right
  intro _
  constructor
  · intro h k hk _
    cases far
    · exact (cut_iff _ _ _ _ _ (inj.ne hk)).mpr (h k)
    · exact (farCut_iff _ _ _ _ _ (inj.ne hk)).mpr (h k)
  · intro h k
    by_cases hi : k=i
    · subst k; cases far <;> simp
    by_cases hj : k=j
    · subst k; cases far <;> simp [ht]
    cases far
    · exact (cut_iff _ _ _ _ _ (inj.ne hi)).mp (h k hi hj)
    · exact (farCut_iff _ _ _ _ _ (inj.ne hi)).mp (h k hi hj)

#print axioms wall_mem
end PowerHalfspaces
