import WallPair
import VariationStrip
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Unit normals and both offsets along moving pairs of noncoincident sites.
All derivatives here are of actual center paths, distances and normalized
power offsets. The farthest-site cell uses the opposite sign throughout. -/
noncomputable section
open MeasureTheory Set Metric Filter Topology
open scoped InnerProductSpace ENNReal
namespace WallSlicing

def unitNormal {m} (a v : E (m+1)) := ‖v-a‖⁻¹ • (v-a)

theorem unitNormal_swap {m} (a v : E (m+1)) : unitNormal v a = -unitNormal a v := by
  simp only [unitNormal, ← neg_sub v a, norm_neg, smul_neg]

theorem signedNormal {m} (a v : E (m+1)) (hv : v ≠ a) :
    ‖unitNormal a v‖ = 1 := norm_smul_inv_norm (sub_ne_zero.mpr hv)

theorem normal_aligned {m} (a v : E (m+1)) (hv : v ≠ a) (R : E (m+1) ≃ₗᵢ[ℝ] E (m+1))
    (hR : R (v-a) = EuclideanSpace.single 0 ‖v-a‖) :
    R (unitNormal a v) = EuclideanSpace.single 0 1 := by
  rw [unitNormal, map_smul,hR]
  ext i
  by_cases h : i = 0
  · subst i
    simp [EuclideanSpace.single_apply,norm_ne_zero_iff.mpr (sub_ne_zero.mpr hv)]
  · simp [EuclideanSpace.single_apply,h]

theorem intercept_differentiable {m} {a v : ℝ → E (m+1)} {t : ℝ} (r rv : ℝ)
    (ha : DifferentiableAt ℝ a t) (hv : DifferentiableAt ℝ v t) (hne : v t ≠ a t) :
    DifferentiableAt ℝ (fun u => intercept (a u) (v u) r rv) t := by
  have hn := (hv.sub ha).norm ℝ (sub_ne_zero.mpr hne)
  exact (((hn.pow 2).add_const _).sub_const _).div (hn.const_mul _) (by
    exact mul_ne_zero (by norm_num) (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)))

/-- The derivatives of the two oriented offsets sum to the derivative
of the Euclidean center distance. -/
theorem intercept_deriv_sum {m} {a v : ℝ → E (m+1)} {t : ℝ} (r rv : ℝ)
    (ha : DifferentiableAt ℝ a t) (hv : DifferentiableAt ℝ v t) (hne : v t ≠ a t) :
    deriv (fun u => intercept (a u) (v u) r rv) t +
      deriv (fun u => intercept (v u) (a u) rv r) t = deriv (fun u => ‖v u-a u‖) t := by
  have hf := (intercept_differentiable r rv ha hv hne).hasDerivAt
  have hg := (intercept_differentiable rv r hv ha hne.symm).hasDerivAt
  have he : ∀ᶠ u in 𝓝 t, v u ≠ a u := ((hv.sub ha).continuousAt.eventually_ne (sub_ne_zero.mpr hne)).mono
    (fun _ h => sub_ne_zero.mp h)
  symm
  apply HasDerivAt.deriv
  apply (hf.add hg).congr_of_eventuallyEq
  filter_upwards [he] with u hu
  rw [intercept_swap _ _ _ _ hu]
  ring

theorem normal_differentiable {m} {a v : ℝ → E (m+1)} {t : ℝ}
    (ha : DifferentiableAt ℝ a t) (hv : DifferentiableAt ℝ v t) (hne : v t ≠ a t) :
    DifferentiableAt ℝ (fun u => unitNormal (a u) (v u)) t := by
  have h := hv.sub ha
  exact ((h.norm ℝ (sub_ne_zero.mpr hne)).inv (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))).smul h

theorem normal_deriv_perp {m} {a v : ℝ → E (m+1)} {t : ℝ}
    (ha : DifferentiableAt ℝ a t) (hv : DifferentiableAt ℝ v t) (hne : v t ≠ a t) :
    (inner (deriv (fun u => unitNormal (a u) (v u)) t) (v t-a t) : ℝ) = 0 := by
  have he : ∀ᶠ u in 𝓝 t, v u ≠ a u := ((hv.sub ha).continuousAt.eventually_ne (sub_ne_zero.mpr hne)).mono
    (fun _ h => sub_ne_zero.mp h)
  have h := KPVariation.normal_velocity_orthogonal
    (normal_differentiable ha hv hne).hasDerivAt (he.mono (fun _ h => signedNormal _ _ h))
  rw [unitNormal,real_inner_smul_right] at h
  exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)))

theorem normal_deriv_swap {m} {a v : ℝ → E (m+1)} {t : ℝ}
    (ha : DifferentiableAt ℝ a t) (hv : DifferentiableAt ℝ v t) (hne : v t ≠ a t) :
    deriv (fun u => unitNormal (v u) (a u)) t = -deriv (fun u => unitNormal (a u) (v u)) t := by
  have h := (normal_differentiable ha hv hne).hasDerivAt.neg
  apply HasDerivAt.deriv
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun u => unitNormal_swap (a u) (v u))

/-- The near/far sign of the paired first variation for actual center paths,
expressed using only the data at one time and their ordinary derivatives. -/
theorem moving_paired_flux {m k} {a v : ℝ → E (m+1)} {t : ℝ} (r rv : ℝ)
    (ha : DifferentiableAt ℝ a t) (hv : DifferentiableAt ℝ v t) (hne : v t ≠ a t)
    (p : Fin k → E (m+1)) (rp : Fin k → ℝ) (R : E (m+1) ≃ₗᵢ[ℝ] E (m+1))
    (hR : R (v t-a t) = EuclideanSpace.single 0 ‖v t-a t‖) (far : Bool) (s : ℝ) :
    let ε : ℝ := if far then -1 else 1
    let J := fun t => intercept (a t) (v t) r rv
    let K := fun t => intercept (v t) (a t) rv r
    let n := fun t => unitNormal (a t) (v t)
    let n' := fun t => unitNormal (v t) (a t)
    let A := cutSlice (a t) r p rp R (J t) far s
    let B := cutSlice (v t) rv p rp (opposite R) (K t) far s
    (∫ z in A, ε*deriv J t - inner (ε • deriv n t) (chart (a t) R (J t) z-a t)) +
      (∫ z in B, ε*deriv K t - inner (ε • deriv n' t) (chart (v t) (opposite R) (K t) z-v t)) =
      ε * deriv (fun u => ‖v u-a u‖) t * volume.real A := by
  dsimp only
  let ε : ℝ := if far then -1 else 1
  have h := paired_flux (a t) (v t) r rv hne p rp R hR far s
    (ε • deriv (fun u => unitNormal (a u) (v u)) t)
    (by rw [real_inner_smul_left,normal_deriv_perp ha hv hne,mul_zero])
    (ε*deriv (fun u => intercept (a u) (v u) r rv) t) (ε*deriv (fun u => intercept (v u) (a u) rv r) t)
  rw [← mul_add,intercept_deriv_sum r rv ha hv hne] at h
  simpa only [normal_deriv_swap ha hv hne,smul_neg] using h

#print axioms intercept_deriv_sum
#print axioms normal_deriv_perp
#print axioms moving_paired_flux
end WallSlicing
