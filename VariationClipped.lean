import VariationSubgraph

/-! Differential contribution of one moving face in a ball clipped by finitely
many affine cuts in adapted normal coordinates. -/
open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace
noncomputable section

namespace KPVariation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] {ι : Type*} [Fintype ι]

def clipped (R : ℝ) (n : ι → E) (s b : ι → ℝ) : Set (E × ℝ) :=
  {p | ‖p.1‖^2 + p.2^2 ≤ R^2 ∧ ∀ i, ⟪n i,p.1⟫ + s i * p.2 ≤ b i}

theorem clipped_measurable (R : ℝ) (n : ι → E) (s b : ι → ℝ) :
    MeasurableSet (clipped R n s b) := by
  have h : clipped R n s b = {p : E × ℝ | ‖p.1‖^2 + p.2^2 ≤ R^2} ∩
      ⋂ i, {p : E × ℝ | ⟪n i,p.1⟫ + s i * p.2 ≤ b i} := by ext p; simp [clipped]
  rw [h]
  apply MeasurableSet.inter
  · exact (isClosed_le (by fun_prop) continuous_const).measurableSet
  · apply MeasurableSet.iInter
    intro i
    exact (isClosed_le (by fun_prop) continuous_const).measurableSet

theorem clipped_integrable {ν : Measure E} [IsFiniteMeasure ν]
    (R : ℝ) (n : ι → E) (s b : ι → ℝ) :
    Integrable ((clipped R n s b).indicator (1 : E × ℝ → ℝ)) (ν.prod volume) := by
  apply (integrable_indicator_iff (clipped_measurable ..)).mpr
  apply integrableOn_const.mpr
  right
  have hsub : clipped R n s b ⊆ univ ×ˢ Icc (-|R|) |R| := by
    intro p hp
    have h := hp.1
    refine ⟨trivial, ?_⟩
    apply abs_le.mp
    nlinarith [sq_abs p.2, sq_abs R, abs_nonneg p.2, abs_nonneg R, sq_nonneg ‖p.1‖]
  apply (measure_mono hsub).trans_lt
  rw [Measure.prod_prod]
  exact ENNReal.mul_lt_top (measure_lt_top ν _) 
    (isCompact_Icc.measure_lt_top : volume (Icc (-|R|) |R|) < ⊤)

/-- A closed inequality has locally constant truth value away from its boundary. -/
theorem eventually_inequality {Y : Type*} [TopologicalSpace Y] {x : Y} {f g : Y → ℝ}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) (hne : f x ≠ g x) :
    ∀ᶠ p in 𝓝 x, (f p ≤ g p ↔ f x ≤ g x) := by
  rcases lt_or_gt_of_ne hne with h|h
  · filter_upwards [hf.eventually_lt hg h] with p hp
    simp [le_of_lt hp,le_of_lt h]
  · filter_upwards [hg.eventually_lt hf h] with p hp
    simp [not_le_of_gt hp,not_le_of_gt h]

/-- Boundary regularity for all mixed times follows from ordinary continuity
at the wall and strictness at this point; no neighborhood uniform in the
base point is required. -/
theorem clipped_stable {R t₀ u : ℝ} {y : E} (n : ι → ℝ → E)
    (s b : ι → ℝ → ℝ) (hn : ∀ i, ContinuousAt (n i) t₀)
    (hs : ∀ i, ContinuousAt (s i) t₀) (hb : ∀ i, ContinuousAt (b i) t₀)
    (hrim : ‖y‖^2 + u^2 ≠ R^2)
    (hface : ∀ i, ⟪n i t₀,y⟫ + s i t₀ * u ≠ b i t₀) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (t₀,u),
      (clipped R (fun i => n i p.1) (fun i => s i p.1) (fun i => b i p.1)).indicator
        (1 : E × ℝ → ℝ) (y,p.2) =
      (clipped R (fun i => n i t₀) (fun i => s i t₀) (fun i => b i t₀)).indicator
        (1 : E × ℝ → ℝ) (y,u) := by
  have hr := eventually_inequality (x := (t₀,u))
    (f := fun p : ℝ × ℝ => ‖y‖^2 + p.2^2) (g := fun _ => R^2)
    (by fun_prop) continuousAt_const hrim
  have hh i := eventually_inequality (x := (t₀,u))
    (f := fun p : ℝ × ℝ => ⟪n i p.1,y⟫ + s i p.1 * p.2) (g := fun p => b i p.1)
    ((((hn i).comp continuousAt_fst).inner continuousAt_const).add
      (((hs i).comp continuousAt_fst).mul continuousAt_snd))
    ((hb i).comp continuousAt_fst) (hface i)
  filter_upwards [hr, eventually_all.mpr hh] with p hp hp'
  have h : (y,p.2) ∈ clipped R (fun i => n i p.1) (fun i => s i p.1) (fun i => b i p.1) ↔
      (y,u) ∈ clipped R (fun i => n i t₀) (fun i => s i t₀) (fun i => b i t₀) :=
    and_congr hp (forall_congr' hp')
  by_cases hx : (y,u) ∈ clipped R (fun i => n i t₀) (fun i => s i t₀) (fun i => b i t₀)
  · rw [indicator_of_mem (h.mpr hx), indicator_of_mem hx]
    rfl
  · rw [indicator_of_not_mem (fun hy => hx (h.mp hy)), indicator_of_not_mem hx]

/-- One-face first variation with the remaining faces and the ball written
as actual inequalities. The integrals use restriction to a bounded base;
all analytic estimates and the moving-mask regularity follow from the
primitive geometric hypotheses. -/
theorem clipped_cut_hasDerivAt {ν : Measure E} [IsFiniteMeasure ν]
    {a : ℝ → ℝ} {k : ℝ → E} {a' t₀ R R' : ℝ} {k' : E}
    (n : ι → ℝ → E) (s b : ι → ℝ → ℝ)
    (ha : HasDerivAt a a' t₀) (hk : HasDerivAt k k' t₀)
    (hn : ∀ i, ContinuousAt (n i) t₀) (hs : ∀ i, ContinuousAt (s i) t₀)
    (hb : ∀ i, ContinuousAt (b i) t₀) (hR : ∀ᵐ y ∂ν, ‖y‖ ≤ R')
    (hrim : ∀ᵐ y ∂ν, ‖y‖^2+(a t₀+⟪k t₀,y⟫)^2 ≠ R^2)
    (hfaces : ∀ i, ∀ᵐ y ∂ν, ⟪n i t₀,y⟫+s i t₀*(a t₀+⟪k t₀,y⟫) ≠ b i t₀) :
    let W := fun t => (clipped R (fun i => n i t) (fun i => s i t) (fun i => b i t)).indicator
        (1 : E × ℝ → ℝ)
    let G := fun t y => a t + ⟪k t,y⟫
    HasDerivAt (fun t => ∫ p, ((subgraph (G t)).indicator (W t) p -
        (subgraph (G t₀)).indicator (W t) p) ∂(ν.prod volume))
      (∫ y, (a' + ⟪k',y⟫) * W t₀ (y,G t₀ y) ∂ν) t₀ := by
  dsimp only
  apply affine_moving_cut_hasDerivAt ha hk hR
  · exact fun _ => clipped_integrable ..
  · filter_upwards [hrim, ae_all_iff.mpr hfaces] with y hy hy'
    exact clipped_stable n s b hn hs hb hy hy'
  · intro t y u
    by_cases h : (y,u) ∈ clipped R (fun i => n i t) (fun i => s i t) (fun i => b i t)
    · rw [indicator_of_mem h]; simp
    · rw [indicator_of_not_mem h]; simp

#print axioms clipped_cut_hasDerivAt
end KPVariation
