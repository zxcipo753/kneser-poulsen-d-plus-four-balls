import VariationClipped
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Actual volume variation when a single face of a clipped Euclidean cell is
switched. The underlying measure is the full product Lebesgue measure. -/
open Set MeasureTheory Filter Topology Metric
open scoped RealInnerProductSpace
noncomputable section

namespace KPVariation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]

private theorem base_ball_mem {R : ℝ} {n : ι → E} {s b : ι → ℝ} {p : E × ℝ}
    (hp : p ∈ clipped R n s b) : p.1 ∈ closedBall 0 |R| := by
  rw [mem_closedBall, dist_zero_right]
  have h := hp.1
  nlinarith [sq_abs R, sq_nonneg p.2, norm_nonneg p.1, abs_nonneg R]

private theorem subgraph_real_volume {ν : Measure E} [IsFiniteMeasure ν]
    {R : ℝ} {n : ι → E} {s b : ι → ℝ} {g : E → ℝ} (hg : Measurable g) :
    (∫ p, (subgraph g).indicator ((clipped R n s b).indicator (1 : E × ℝ → ℝ)) p
      ∂(ν.prod volume)) =
      (ν.prod volume).real (subgraph g ∩ clipped R n s b) := by
  rw [← integral_indicator_one ((subgraph_measurable hg).inter (clipped_measurable ..))]
  apply integral_congr_ae
  apply ae_of_all
  intro p
  by_cases h : p ∈ subgraph g <;> by_cases k : p ∈ clipped R n s b <;>
    simp [h,k,Set.indicator_apply]

/-- A genuine Euclidean-volume theorem. The other planes may themselves move
with the switch. Only cuts at a common point of two boundaries are excluded
in the almost-everywhere transversality hypotheses. -/
theorem clipped_volume_switch {a : ℝ → ℝ} {k : ℝ → E} {a' t₀ R : ℝ} {k' : E}
    (n : ι → ℝ → E) (s b : ι → ℝ → ℝ)
    (ha : HasDerivAt a a' t₀) (hk : HasDerivAt k k' t₀)
    (hn : ∀ i, ContinuousAt (n i) t₀) (hs : ∀ i, ContinuousAt (s i) t₀)
    (hb : ∀ i, ContinuousAt (b i) t₀)
    (hrim : ∀ᵐ y ∂volume, ‖y‖^2+(a t₀+⟪k t₀,y⟫)^2 ≠ R^2)
    (hfaces : ∀ i, ∀ᵐ y ∂volume, ⟪n i t₀,y⟫+s i t₀*(a t₀+⟪k t₀,y⟫) ≠ b i t₀) :
    let C := fun t => clipped R (fun i => n i t) (fun i => s i t) (fun i => b i t)
    let G := fun t y => a t + ⟪k t,y⟫
    HasDerivAt (fun t =>
      (volume.prod volume).real (subgraph (G t) ∩ C t) -
      (volume.prod volume).real (subgraph (G t₀) ∩ C t))
      (∫ y, (a' + ⟪k',y⟫) * (C t₀).indicator (1 : E × ℝ → ℝ) (y,G t₀ y)) t₀ := by
  classical
  let K := closedBall (0:E) |R|
  let ν := (volume : Measure E).restrict K
  letI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne
  let C := fun t => clipped R (fun i => n i t) (fun i => s i t) (fun i => b i t)
  let G := fun t (y:E) => a t + ⟪k t,y⟫
  have hgm t : Measurable (G t) := (continuous_const.add (continuous_const.inner continuous_id)).measurable
  have hR : ∀ᵐ y ∂ν, ‖y‖ ≤ |R| := by
    apply (ae_restrict_iff' isClosed_closedBall.measurableSet).mpr
    exact ae_of_all _ (fun y hy => by simpa [K,mem_closedBall] using hy)
  have h := clipped_cut_hasDerivAt (R := R) (ν := ν) n s b ha hk hn hs hb hR
    (ae_restrict_of_ae hrim) (fun i => ae_restrict_of_ae (hfaces i))
  have hchange (t v : ℝ) :
      (∫ p, (subgraph (G v)).indicator ((C t).indicator (1 : E × ℝ → ℝ)) p ∂(ν.prod volume))
      = (volume.prod volume).real (subgraph (G v) ∩ C t) := by
    rw [subgraph_real_volume (hgm v)]
    change ((volume.restrict K).prod volume).real _ = _
    have hh : subgraph (G v) ∩ C t ⊆ K ×ˢ univ := fun p hp => ⟨base_ball_mem hp.2,trivial⟩
    rw [Measure.restrict_prod_eq_prod_univ, measureReal_def, Measure.restrict_apply
      ((subgraph_measurable (hgm v)).inter (clipped_measurable ..)),
      inter_eq_left.mpr hh]
    rfl
  have hd : (∫ y, (a' + ⟪k',y⟫) * (C t₀).indicator (1 : E × ℝ → ℝ) (y,G t₀ y) ∂ν) =
      ∫ y, (a' + ⟪k',y⟫) * (C t₀).indicator (1 : E × ℝ → ℝ) (y,G t₀ y) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    rw [indicator_of_not_mem (fun hp => hy (base_ball_mem hp)), mul_zero]
  change HasDerivAt (fun t => (volume.prod volume).real (subgraph (G t) ∩ C t) -
    (volume.prod volume).real (subgraph (G t₀) ∩ C t))
    (∫ y, (a' + ⟪k',y⟫) * (C t₀).indicator (1 : E × ℝ → ℝ) (y,G t₀ y)) t₀
  rw [← hd]
  apply h.congr_of_eventuallyEq
  apply Eventually.of_forall
  intro t
  change _ = ∫ p, ((subgraph (G t)).indicator ((C t).indicator 1) p -
    (subgraph (G t₀)).indicator ((C t).indicator 1) p) ∂(ν.prod volume)
  have hi : Integrable ((C t).indicator (1 : E × ℝ → ℝ)) (ν.prod volume) := clipped_integrable ..
  rw [integral_sub (hi.indicator (subgraph_measurable (hgm t)))
    (hi.indicator (subgraph_measurable (hgm t₀))), hchange, hchange]

#print axioms clipped_volume_switch
end KPVariation
