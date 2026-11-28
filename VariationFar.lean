import VariationEuclidean

/-! Keeping precisely the same oriented chart on a reversed active face
negates the Euclidean signed volume derivative. -/
noncomputable section
open Set Filter MeasureTheory Topology Metric
open scoped RealInnerProductSpace
open WallSlicing
namespace KPVariation
variable {m : ℕ} {ι : Type*} [Fintype ι]

def farCut (f : WallSlicing.E (m+1)) (H : ℝ) : Set (WallSlicing.E (m+1)) := {x | H ≤ ⟪f,x⟫}

theorem body_measurable (R : ℝ) (n : ι → WallSlicing.E (m+1)) (b : ι → ℝ) :
    MeasurableSet (body R n b) := by
  have he : body R n b = {x | ‖x‖^2 ≤ R^2} ∩ ⋂ i, {x | ⟪n i,x⟫ ≤ b i} := by
    ext; simp [body]
  rw [he]
  apply MeasurableSet.inter (isClosed_le (continuous_norm.pow 2) continuous_const).measurableSet
  exact MeasurableSet.iInter fun i => (isClosed_le (continuous_const.inner continuous_id)
    continuous_const).measurableSet

theorem body_finite (R : ℝ) (n : ι → WallSlicing.E (m+1)) (b : ι → ℝ) :
    volume (body R n b) ≠ ⊤ := by
  refine ((measure_mono (t := closedBall (0 : WallSlicing.E (m+1)) |R|) ?_).trans_lt
    (isCompact_closedBall _ _).measure_lt_top).ne
  intro x hx
  rw [mem_closedBall, dist_zero_right]
  have h := hx.1
  nlinarith [norm_nonneg x,abs_nonneg R,sq_abs R]

theorem farCut_real (f : WallSlicing.E (m+1)) (H : ℝ) (hf : f ≠ 0)
    (R : ℝ) (n : ι → WallSlicing.E (m+1)) (b : ι → ℝ) :
    volume.real (farCut f H ∩ body R n b) = volume.real (body R n b) -
      volume.real (cut f H ∩ body R n b) := by
  let B := body R n b
  have hh : (farCut f H ∩ B) ∪ (cut f H ∩ B) = B := by
    ext x
    change ((H ≤ ⟪f,x⟫ ∧ x ∈ B) ∨ (⟪f,x⟫ ≤ H ∧ x ∈ B)) ↔ x ∈ B
    rcases le_total H ⟪f,x⟫ with h|h <;> tauto
  have hm : MeasurableSet (cut f H ∩ B) :=
    (isClosed_le (continuous_const.inner continuous_id) continuous_const).measurableSet.inter
      (body_measurable ..)
  have hdis : AEDisjoint volume (farCut f H ∩ B) (cut f H ∩ B) := by
    apply measure_mono_null _ (PowerCells.null_level hf H)
    intro x hx
    change ⟪x,f⟫ = H
    rw [real_inner_comm]
    exact le_antisymm hx.2.1 hx.1.1
  have h := measureReal_union₀ hm.nullMeasurableSet hdis
    (measure_ne_top_of_subset inter_subset_right (body_finite R n b))
    (measure_ne_top_of_subset inter_subset_right (body_finite R n b))
  rw [hh] at h
  linarith only [h]

theorem euclidean_far_face_switch [Nonempty (Fin m)] {R t₀ H' : ℝ}
    {f : ℝ → WallSlicing.E (m+1)} {f' : WallSlicing.E (m+1)} {H : ℝ → ℝ}
    (n : ι → ℝ → WallSlicing.E (m+1)) (b : ι → ℝ → ℝ)
    (O : WallSlicing.E (m+1) ≃ₗᵢ[ℝ] WallSlicing.E (m+1))
    (hf : HasDerivAt f f' t₀) (hH : HasDerivAt H H' t₀)
    (hu : ∀ᶠ t in 𝓝 t₀, ‖f t‖=1)
    (hO : O (f t₀) = EuclideanSpace.single 0 1)
    (hn : ∀ i, ContinuousAt (n i) t₀) (hb : ∀ i, ContinuousAt (b i) t₀)
    (htrans : ∀ i, tail (O (n i t₀)) ≠ 0) :
    let B := fun t => body R (fun i => n i t) (fun i => b i t)
    let P := fun y => O.symm (joinCoords (H t₀) y)
    HasDerivAt (fun t => volume.real (farCut (f t) (H t) ∩ B t) -
      volume.real (farCut (f t₀) (H t₀) ∩ B t))
      (-(∫ y, (H'-⟪f',P y⟫) * (B t₀).indicator (1 : WallSlicing.E (m+1) → ℝ) (P y))) t₀ := by
  have h := (euclidean_face_switch (R := R) n b O hf hH hu hO hn hb htrans).neg
  apply h.congr_of_eventuallyEq
  have hf' : ∀ᶠ t in 𝓝 t₀, f t ≠ 0 := hu.mono (fun t ht hh => by simp [hh] at ht)
  filter_upwards [hf'] with t ht
  rw [farCut_real _ _ ht,farCut_real _ _ hf'.self_of_nhds]
  ring

#print axioms euclidean_far_face_switch
end KPVariation
