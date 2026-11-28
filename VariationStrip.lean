import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-! First variation on a fixed normal line. The integrand in a telescoping
product is allowed to depend on the displacement parameter. Its values off
the moving strip need not stabilize. -/
open Set Filter MeasureTheory Topology
open scoped RealInnerProductSpace
noncomputable section

namespace KPVariation

/-- On a normal line disjoint from the lower-dimensional corners and the rim,
the other cuts are constant on the entire sufficiently short swept strip. -/
theorem eventually_on_strip {g : ℝ → ℝ} {t₀ : ℝ} (hg : ContinuousAt g t₀)
    {P : ℝ × ℝ → Prop} (hP : ∀ᶠ p in 𝓝 (t₀, g t₀), P p) :
    ∀ᶠ t in 𝓝 t₀, ∀ u ∈ uIcc (g t₀) (g t), P (t,u) := by
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hP
  have hshrink := (tendsto_const_nhds.uIcc hg :
    Tendsto (fun t => uIcc (g t₀) (g t)) (𝓝 t₀) (𝓝 (g t₀)).smallSets)
  filter_upwards [hU, hshrink (eventually_smallSets_subset.mpr hV)] with t ht ht' u hu
  exact hUV ⟨ht, ht' hu⟩

/-- Differentiation of an oriented strip at a point of local constancy. -/
theorem strip_hasDerivAt {g : ℝ → ℝ} {v t₀ c : ℝ} {f : ℝ → ℝ → ℝ}
    (hg : HasDerivAt g v t₀)
    (hf : ∀ᶠ p : ℝ × ℝ in 𝓝 (t₀, g t₀), f p.1 p.2 = c) :
    HasDerivAt (fun t => ∫ u in g t₀..g t, f t u) (v*c) t₀ := by
  have hlin := (hg.sub_const (g t₀)).mul_const c
  apply hlin.congr_of_eventuallyEq
  filter_upwards [eventually_on_strip hg.continuousAt hf] with t ht
  rw [intervalIntegral.integral_congr (f := f t) (g := fun _ => c) ht]
  simp [smul_eq_mul]

/-- Fubini form of the moving-cut derivative. Measurability is required only
near the selected time. The assumed domination concerns the threshold speed,
and the cross-section weight may have jumps on a null set. -/
theorem integral_strip_hasDerivAt {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {g : ℝ → X → ℝ} {f : ℝ → X → ℝ → ℝ} {v c b : X → ℝ} {t₀ : ℝ}
    (hg : ∀ᵐ y ∂μ, HasDerivAt (fun t => g t y) (v y) t₀)
    (hc : ∀ᵐ y ∂μ, ∀ᶠ p : ℝ × ℝ in 𝓝 (t₀, g t₀ y), f p.1 y p.2 = c y)
    (hm : ∀ᶠ t in 𝓝[≠] t₀, AEStronglyMeasurable
      (fun y => ∫ u in g t₀ y..g t y, f t y u) μ)
    (hunit : ∀ᶠ t in 𝓝[≠] t₀, ∀ᵐ y ∂μ, ∀ u ∈ uIoc (g t₀ y) (g t y), ‖f t y u‖ ≤ 1)
    (hbound : ∀ᶠ t in 𝓝[≠] t₀, ∀ᵐ y ∂μ, |(g t y - g t₀ y)/(t-t₀)| ≤ b y)
    (hb : Integrable b μ) :
    HasDerivAt (fun t => ∫ y, ∫ u in g t₀ y..g t y, f t y u ∂volume ∂μ)
      (∫ y, v y * c y ∂μ) t₀ := by
  let Q := fun t y => (∫ u in g t₀ y..g t y, f t y u) / (t-t₀)
  have hlim : Tendsto (fun t => ∫ y, Q t y ∂μ) (𝓝[≠] t₀) (𝓝 (∫ y, v y * c y ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence b
    · filter_upwards [hm] with t ht
      simpa [Q, div_eq_mul_inv] using ht.mul (aestronglyMeasurable_const (b := (t-t₀)⁻¹))
    · filter_upwards [hunit,hbound] with t ht hb'
      filter_upwards [ht,hb'] with y hy hy'
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const hy
      simp only [one_mul, Real.norm_eq_abs] at hle
      change |(∫ u in g t₀ y..g t y, f t y u) / (t-t₀)| ≤ b y
      rw [abs_div] at *
      exact (div_le_div_of_nonneg_right hle (abs_nonneg _)).trans hy'
    · exact hb
    · filter_upwards [hg,hc] with y hy hy'
      have h := hasDerivAt_iff_tendsto_slope.mp (strip_hasDerivAt (f := fun t u => f t y u) hy hy')
      apply h.congr
      intro t
      simp [Q, slope_def_field]
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply hlim.congr
  intro t
  simp [Q, slope_def_field, integral_div]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A unit normal has tangential velocity. -/
theorem normal_velocity_orthogonal {n : ℝ → E} {w : E} {t₀ : ℝ}
    (hn : HasDerivAt n w t₀) (hunit : ∀ᶠ t in 𝓝 t₀, ‖n t‖ = 1) :
    ⟪w,n t₀⟫ = 0 := by
  have h := HasDerivAt.inner ℝ hn hn
  have hc : HasDerivAt (fun t => ⟪n t,n t⟫) 0 t₀ := by
    apply (hasDerivAt_const t₀ (1:ℝ)).congr_of_eventuallyEq
    filter_upwards [hunit] with t ht
    simp [real_inner_self_eq_norm_sq,ht]
  have he := h.unique hc
  linarith [real_inner_comm (n t₀) w]

/-- In fixed orthogonal coordinates based on the normal at the selected time,
a tilted cut becomes a scalar subgraph. -/
theorem halfspace_iff_subgraph {n e y : E} {a u : ℝ} (h : 0 < ⟪n,e⟫) :
    ⟪n,y + u • e⟫ ≤ a ↔ u ≤ (a-⟪n,y⟫) / ⟪n,e⟫ := by
  rw [le_div_iff₀ h, inner_add_right, real_inner_smul_right]
  constructor <;> intro hu <;> linarith

/-- Derivative of the actual graph intercept for a rotating, translating
half-space; the denominator variation vanishes in the adapted coordinates. -/
theorem subgraph_intercept_derivative {n : ℝ → E} {h : ℝ → ℝ} {w y : E} {t₀ a : ℝ}
    (hn : HasDerivAt n w t₀) (hh : HasDerivAt h a t₀) (hunit : ∀ᶠ t in 𝓝 t₀, ‖n t‖ = 1) :
    HasDerivAt (fun t => (h t - ⟪n t,y⟫) / ⟪n t,n t₀⟫)
      (a - ⟪w,y⟫) t₀ := by
  have hs : ⟪n t₀,n t₀⟫ = 1 := by
    simp [real_inner_self_eq_norm_sq,hunit.self_of_nhds]
  have hnum := hh.sub (HasDerivAt.inner ℝ hn (hasDerivAt_const t₀ y))
  have hden := HasDerivAt.inner ℝ hn (hasDerivAt_const t₀ (n t₀))
  simpa [hs, normal_velocity_orthogonal hn hunit] using
    hnum.div hden (by rw [hs]; norm_num)

/-- A bounded cross-section admits an integrable constant dominating all
affine height slopes when the two coefficients are differentiable. -/
theorem uniform_affine_slope {a : ℝ → ℝ} {b : ℝ → E} {a' t₀ R : ℝ} {b' : E}
    (ha : HasDerivAt a a' t₀) (hb : HasDerivAt b b' t₀) :
    ∃ C : ℝ, ∀ᶠ t in 𝓝[≠] t₀, ∀ y : E, ‖y‖ ≤ R →
      |((a t + ⟪b t,y⟫) - (a t₀ + ⟪b t₀,y⟫))/(t-t₀)| ≤ C := by
  obtain ⟨A,hA,hAp⟩ := ha.isBigO_sub.exists_nonneg
  obtain ⟨B,hB,hBp⟩ := hb.isBigO_sub.exists_nonneg
  refine ⟨A+B*R, ?_⟩
  filter_upwards [hAp.bound.filter_mono nhdsWithin_le_nhds,
    hBp.bound.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t hat hbt ht y hy
  change t ≠ t₀ at ht
  have hpos : 0 < |t-t₀| := abs_pos.mpr (sub_ne_zero.mpr ht)
  rw [abs_div, div_le_iff₀ hpos]
  rw [show (a t + ⟪b t,y⟫) - (a t₀ + ⟪b t₀,y⟫) =
    (a t-a t₀) + ⟪b t-b t₀,y⟫ by rw [inner_sub_left]; ring]
  have hprod : ‖b t-b t₀‖ * ‖y‖ ≤ (B * |t-t₀|) * R :=
    mul_le_mul hbt hy (norm_nonneg _) (mul_nonneg hB hpos.le)
  calc
    _ ≤ |a t-a t₀| + |⟪b t-b t₀,y⟫| := abs_add_le _ _
    _ ≤ A*|t-t₀| + (B * |t-t₀|)*R :=
      add_le_add hat ((abs_real_inner_le_norm _ _).trans hprod)
    _ = _ := by ring

/-- The offsets of the two power cells add to the center distance. Upon
adding their normal speeds at the same wall point, the rotating-normal
terms cancel, independent of either radius. -/
theorem pair_normal_speed {n w y : E} {d v a b : ℝ}
    (hperp : ⟪w,n⟫ = 0) (hoffset : a+b=v) :
    (a-⟪w,y⟫) + (b-⟪-w,y-d • n⟫) = v := by
  simp only [inner_neg_left, inner_sub_right, real_inner_smul_right, hperp, mul_zero, sub_zero]
  linarith

end KPVariation
