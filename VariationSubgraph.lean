import VariationStrip
import VariationCuts

/-! A moving-cut version of the first variation for an actual subgraph,
expressed as a derivative of its product-measure integral. -/
open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace
noncomputable section

namespace KPVariation
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]

def subgraph (g : X → ℝ) : Set (X × ℝ) := {p | p.2 ≤ g p.1}

theorem subgraph_measurable {g : X → ℝ} (hg : Measurable g) :
    MeasurableSet (subgraph g) := measurableSet_le measurable_snd (hg.comp measurable_fst)

/-- For an already-integrable family of weights, Fubini supplies both
the measurability and the genuine ambient-volume identity needed in DCT. -/
theorem strip_integral_measurable (a b : X → ℝ) (ha : Measurable a) (hb : Measurable b)
    (f : X × ℝ → ℝ) (hf : Integrable f (μ.prod volume)) :
    AEStronglyMeasurable (fun y => ∫ u in a y..b y, f (y,u)) μ := by
  have hI := ((hf.indicator (subgraph_measurable hb)).sub
    (hf.indicator (subgraph_measurable ha))).integral_prod_left.aestronglyMeasurable
  apply hI.congr
  filter_upwards [hf.prod_right_ae] with y hy
  change (∫ u, ((Iic (b y)).indicator (fun w => f (y,w)) u -
        (Iic (a y)).indicator (fun w => f (y,w)) u)) = _
  rw [integral_sub (hy.indicator measurableSet_Iic) (hy.indicator measurableSet_Iic),
    integral_indicator measurableSet_Iic, integral_indicator measurableSet_Iic]
  exact intervalIntegral.integral_Iic_sub_Iic hy.integrableOn hy.integrableOn

/-- The fundamental moving-cut identity for mixed cells. The other cuts at
old or new times are encoded by an integrable weight which is locally
constant at almost every point of the central cutting plane. -/
theorem moving_cut_hasDerivAt {g : ℝ → X → ℝ} {F : ℝ → X × ℝ → ℝ}
    {t₀ : ℝ} {c v b : X → ℝ}
    (hgm : ∀ t, Measurable (g t)) (hI : ∀ t, Integrable (F t) (μ.prod volume))
    (hg : ∀ᵐ y ∂μ, HasDerivAt (fun t => g t y) (v y) t₀)
    (hcorners : ∀ᵐ y ∂μ, ∀ᶠ p : ℝ × ℝ in 𝓝 (t₀,g t₀ y), F p.1 (y,p.2) = c y)
    (hunit : ∀ t y u, ‖F t (y,u)‖ ≤ 1)
    (hspeed : ∀ᶠ t in 𝓝[≠] t₀, ∀ᵐ y ∂μ, |(g t y-g t₀ y)/(t-t₀)| ≤ b y)
    (hb : Integrable b μ) :
    HasDerivAt (fun t => ∫ p, ((subgraph (g t)).indicator (F t) p -
        (subgraph (g t₀)).indicator (F t) p) ∂(μ.prod volume))
      (∫ y, v y * c y ∂μ) t₀ := by
  have h := integral_strip_hasDerivAt (f := fun t y u => F t (y,u)) hg hcorners
    (Eventually.of_forall (fun t => strip_integral_measurable _ _ (hgm t₀) (hgm t) (F t) (hI t)))
    (Eventually.of_forall (fun t => ae_of_all μ (fun y u _ => hunit t y u))) hspeed hb
  apply h.congr_of_eventuallyEq
  exact Eventually.of_forall fun t => subgraph_difference _ _ (hgm t₀) (hgm t) (F t) (hI t)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] {ν : Measure E} [IsFiniteMeasure ν]

/-- With an adapted affine chart, differentiability of the affine graph
coefficients and bounded support in the base variable replace the domination
and the per-fiber derivative hypotheses. -/
theorem affine_moving_cut_hasDerivAt {a : ℝ → ℝ} {n : ℝ → E} {t₀ a' R : ℝ} {n' : E}
    {F : ℝ → E × ℝ → ℝ} {c : E → ℝ}
    (ha : HasDerivAt a a' t₀) (hn : HasDerivAt n n' t₀) (hR : ∀ᵐ y ∂ν, ‖y‖ ≤ R)
    (hI : ∀ t, Integrable (F t) (ν.prod volume))
    (hcorners : ∀ᵐ y ∂ν, ∀ᶠ p : ℝ × ℝ in 𝓝 (t₀, a t₀ + ⟪n t₀,y⟫), F p.1 (y,p.2) = c y)
    (hunit : ∀ t y u, ‖F t (y,u)‖ ≤ 1) :
    HasDerivAt (fun t => ∫ p, ((subgraph (fun y => a t + ⟪n t,y⟫)).indicator (F t) p -
        (subgraph (fun y => a t₀ + ⟪n t₀,y⟫)).indicator (F t) p) ∂(ν.prod volume))
      (∫ y, (a' + ⟪n',y⟫) * c y ∂ν) t₀ := by
  obtain ⟨C,hC⟩ := uniform_affine_slope (R := R) ha hn
  apply moving_cut_hasDerivAt (b := fun _ => C)
  · intro t
    exact (continuous_const.add (continuous_const.inner continuous_id)).measurable
  · exact hI
  · apply ae_of_all
    intro y
    simpa using ha.add (HasDerivAt.inner ℝ hn (hasDerivAt_const t₀ y))
  · exact hcorners
  · exact hunit
  · filter_upwards [hC] with t ht
    filter_upwards [hR] with y hy
    exact ht y hy
  · exact integrable_const _

#print axioms moving_cut_hasDerivAt
#print axioms affine_moving_cut_hasDerivAt
end KPVariation
