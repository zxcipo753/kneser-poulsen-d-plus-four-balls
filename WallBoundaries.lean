import WallPower
import Mathlib.LinearAlgebra.AffineSpace.Independent

/-! On the radical hyperplane, a third comparison in an affinely independent
configuration and the boundary of the clipping sphere each have zero induced
Lebesgue measure. -/
noncomputable section
open MeasureTheory Set Metric
open scoped InnerProductSpace ENNReal
namespace WallSlicing

theorem projected_ne_zero {m} (u v : E (m+1)) (hu : u ≠ 0)
    (hn : ∀ c : ℝ, c • u ≠ v) (R : E (m+1) ≃ₗᵢ[ℝ] E (m+1))
    (hR : R u = EuclideanSpace.single 0 ‖u‖) : tail (R v) ≠ 0 := by
  intro hz
  let c := (R v) 0 / ‖u‖
  apply hn c
  apply R.injective
  rw [map_smul,hR]
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change c * EuclideanSpace.single 0 ‖u‖ 0 = (R v) 0
    simp [c,EuclideanSpace.single_apply, norm_ne_zero_iff.mpr hu]
  · have h := congrArg (fun w : E m => w j) hz
    change (R v) j.succ = 0 at h
    change c * EuclideanSpace.single 0 ‖u‖ j.succ = (R v) j.succ
    simp [h, EuclideanSpace.single_apply]

theorem affine_projected_ne_zero {m} {ι : Type*} (p : ι → E (m+1))
    (hInd : AffineIndependent ℝ p) (i j k : ι) (hji : j ≠ i) (hki : k ≠ i) (hjk : j ≠ k)
    (R : E (m+1) ≃ₗᵢ[ℝ] E (m+1)) (hR : R (p j - p i) = EuclideanSpace.single 0 ‖p j-p i‖) :
    tail (R (p k-p i)) ≠ 0 := by
  classical
  let T := {x : ι // x ≠ i}
  let v := fun t : T => p t.val - p i
  let j' : T := ⟨j,hji⟩
  let k' : T := ⟨k,hki⟩
  have hv : LinearIndependent ℝ v := (affineIndependent_iff_linearIndependent_vsub ℝ p i).mp hInd
  have h0 := hv.ne_zero j'
  have hjk' : j' ≠ k' := fun e => hjk (congrArg Subtype.val e)
  have hpair : LinearIndepOn ℝ v {j', k'} := hv.comp _ Subtype.val_injective
  exact projected_ne_zero _ _ h0 ((linearIndepOn_pair_iff v hjk' h0).mp hpair) R hR

theorem chart_tie_null {m} (a p : E (m+1)) (r rp h : ℝ)
    (R : E (m+1) ≃ₗᵢ[ℝ] E (m+1)) (hn : tail (R (p-a)) ≠ 0) :
    volume {z : E m | PowerCells.power p rp (chart a R h z) =
        PowerCells.power a r (chart a R h z)} = 0 := by
  refine measure_mono_null ?_ (PowerCells.null_level hn
    ((‖p-a‖^2+r^2-rp^2)/2 - R (p-a) 0*h))
  intro z hz
  have he := diff_power a p R r rp h z
  rw [show PowerCells.power p rp (chart a R h z) = _ from hz, sub_self] at he
  change inner z (tail (R (p-a))) = _
  rw [real_inner_comm]
  linarith

theorem chart_sphere_null {m} [Nonempty (Fin m)] (a : E (m+1)) (r h s : ℝ)
    (R : E (m+1) ≃ₗᵢ[ℝ] E (m+1)) :
    volume {z : E m | PowerCells.power a r (chart a R h z) = s} = 0 := by
  apply measure_mono_null _ (Measure.addHaar_sphere volume (0 : E m) (Real.sqrt (s+r^2-h^2)))
  intro z hz
  have hs : ‖z‖^2 = s+r^2-h^2 := by
    change PowerCells.power a r (chart a R h z) = s at hz
    simp only [PowerCells.power,chart,dist_eq_norm,add_sub_cancel_right,R.symm.norm_map,
      norm_sq_head_tail,head_join,tail_join] at hz
    linarith
  rw [mem_sphere,dist_zero_right,← hs,Real.sqrt_sq (norm_nonneg _)]

#print axioms affine_projected_ne_zero
#print axioms chart_tie_null
#print axioms chart_sphere_null
end WallSlicing
