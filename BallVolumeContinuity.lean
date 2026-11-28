import FourNormalSections
import Mathlib.MeasureTheory.Integral.Indicator

noncomputable section
open Metric Set MeasureTheory Filter Topology

namespace BallVolumeContinuity

variable {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]

/-- Pointwise stability of the membership tests away from finitely many spheres. -/
private theorem membership_stable (p : ι → EuclideanSpace ℝ κ) (r : ι → ℝ) :
    ∀ᵐ x : EuclideanSpace ℝ κ, ∀ᶠ q in 𝓝 p, ∀ i, (x ∈ closedBall (q i) (r i) ↔ x ∈ closedBall (p i) (r i)) := by
  have off : ∀ᵐ x : EuclideanSpace ℝ κ, ∀ i, x ∉ sphere (p i) (r i) :=
    ae_all_iff.mpr (fun i => (ae_iff.mpr (by simpa using Measure.addHaar_sphere volume (p i) (r i))))
  filter_upwards [off] with x hx
  apply eventually_all.mpr
  intro i
  have h : Tendsto (fun q : ι → EuclideanSpace ℝ κ => dist x (q i)) (𝓝 p) (𝓝 (dist x (p i))) :=
    (continuous_const.dist (continuous_apply i)).continuousAt
  rcases lt_or_gt_of_ne (show dist x (p i) ≠ r i from hx i) with hlo | hhi
  · filter_upwards [h.eventually_lt_const hlo] with q hq using ⟨fun _ => hlo.le,fun _ => hq.le⟩
  · filter_upwards [h.eventually_const_lt hhi] with q hq using ⟨fun h => (not_le_of_gt hq h).elim,
      fun h => (not_le_of_gt hhi h).elim⟩

private theorem bounded_family (p : ι → EuclideanSpace ℝ κ) (r : ι → ℝ) :
    ∀ᶠ q in 𝓝 p, ∀ i, closedBall (q i) (r i) ⊆ closedBall (p i) (r i+1) := by
  apply eventually_all.mpr
  intro i
  have h : Tendsto (fun q : ι → EuclideanSpace ℝ κ => dist (q i) (p i)) (𝓝 p) (𝓝 0) := by
    have h₁ : ContinuousAt (fun q : ι → EuclideanSpace ℝ κ => dist (q i) (p i)) p :=
      ((continuous_apply i).dist continuous_const).continuousAt
    simpa using h₁.tendsto
  filter_upwards [h.eventually_lt_const (show (0:ℝ)<1 by norm_num)] with q hq using
    closedBall_subset_closedBall' (by linarith)

theorem union_volume_continuous (r : ι → ℝ) :
    Continuous (fun p : ι → EuclideanSpace ℝ κ => volume (⋃ i, closedBall (p i) (r i))) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have hcompact := isCompact_iUnion (fun i : ι => isCompact_closedBall (p i) (r i+1))
  apply tendsto_measure_of_ae_tendsto_indicator (𝓝 p)
    (MeasurableSet.iUnion (fun _ => measurableSet_closedBall))
    (fun _ => MeasurableSet.iUnion (fun _ => measurableSet_closedBall))
    hcompact.measurableSet hcompact.measure_lt_top.ne
  · filter_upwards [bounded_family p r] with q h using Set.iUnion_mono h
  · filter_upwards [membership_stable p r] with x hx
    filter_upwards [hx] with q h
    simpa only [Set.mem_iUnion] using exists_congr h

theorem inter_volume_continuous (r : ι → ℝ) :
    Continuous (fun p : ι → EuclideanSpace ℝ κ => volume (⋂ i, closedBall (p i) (r i))) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  apply tendsto_measure_of_ae_tendsto_indicator (𝓝 p)
    (MeasurableSet.iInter (fun _ => measurableSet_closedBall))
    (fun _ => MeasurableSet.iInter (fun _ => measurableSet_closedBall))
    (B := closedBall (p (Classical.arbitrary ι)) (r (Classical.arbitrary ι)+1)) measurableSet_closedBall measure_closedBall_lt_top.ne
  · filter_upwards [bounded_family p r] with q h using (Set.iInter_subset _ (Classical.arbitrary ι)).trans (h (Classical.arbitrary ι))
  · filter_upwards [membership_stable p r] with x hx
    filter_upwards [hx] with q h
    simpa only [Set.mem_iInter] using forall_congr' h

#print axioms union_volume_continuous
#print axioms inter_volume_continuous
end BallVolumeContinuity
