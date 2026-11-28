import TotalVariation
import RegularizedDescent

/-! Smooth-path comparison from the centered-cell first variation and
the convexity of genuine clipped power walls. -/
noncomputable section
open Set MeasureTheory Filter Topology Metric
open RegularizedDescent VolumeDescent
namespace SmoothVolumeComparison
open TotalVariation

def CellVariation (d n : ℕ) : Prop :=
  ∀ (c : ℝ → Fin n → E (d+4)) (r : Fin n → ℝ) (s t : ℝ) (far : Bool),
    (∀ i, 0 < r i) → 0 ≤ s → AffineIndependent ℝ (c t) →
    (∀ i, DifferentiableAt ℝ (fun u => c u i) t) →
    ∀ i, HasDerivAt (fun u => volume.real (PowerCells.centeredCell (c u) r s far i))
      (∑ j, WallSlicing.siteFlux c r t s far i j) t

private theorem deriv_nonneg {f : ℝ → ℝ} {t : ℝ}
    (hm : MonotoneOn f (Icc 0 1)) (ht : t ∈ Ioo 0 1) : 0 ≤ deriv f t := by
  by_cases hd : DifferentiableAt ℝ f t
  · apply ge_of_tendsto hd.hasDerivAt.tendsto_slope_zero_right
    have hn : ∀ᶠ h in 𝓝[>] (0:ℝ), t+h ∈ Ioo 0 1 := by
      have hc : Tendsto (fun h : ℝ => t+h) (𝓝[>] 0) (𝓝 t) := by
        simpa using ((continuous_const.add continuous_id).continuousAt :
          ContinuousAt (fun h : ℝ => t+h) 0).tendsto.mono_left nhdsWithin_le_nhds
      exact hc (isOpen_Ioo.mem_nhds ht)
    filter_upwards [self_mem_nhdsWithin,hn] with h hh hh'
    have hp : 0 < h := hh
    exact mul_nonneg (inv_nonneg.mpr hp.le) (sub_nonneg.mpr
      (hm (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hh') (by linarith)))
  · rw [deriv_zero_of_not_differentiableAt hd]

private theorem unsigned_cont {m n : ℕ} [Nonempty (Fin n)]
    (c : ℝ → Fin n → E (m+1)) (r : Fin n → ℝ) (s : ℝ) (far : Bool)
    (hc : ∀ i, ContinuousOn (fun t => c t i) (Icc 0 1)) :
    ContinuousOn (fun t => unsignedVolume (c t) r s far) (Icc 0 1) := by
  have hp : ContinuousOn c (Icc 0 1) := continuousOn_pi.mpr hc
  let R := fun i => Real.sqrt (r i^2+s)
  cases far
  · have h := (BallVolumeContinuity.union_volume_continuous R).comp_continuousOn hp
    intro t ht
    apply (ENNReal.tendsto_toReal _).comp (h t ht)
    exact (isCompact_iUnion (fun i => isCompact_closedBall (c t i) (R i))).measure_lt_top.ne
  · have h := (BallVolumeContinuity.inter_volume_continuous R).comp_continuousOn hp
    intro t ht
    apply (ENNReal.tendsto_toReal _).comp (h t ht)
    exact measure_ne_top_of_subset (Set.iInter_subset _ (Classical.arbitrary (Fin n))) measure_closedBall_lt_top.ne

theorem smooth_from_cells {d n : ℕ} [Nonempty (Fin n)] (hn : n ≤ d+4)
    (hcell : CellVariation d n) : SmoothComparison d n := by
  intro c hC hI hM r hr h hh
  have hD {t : ℝ} (ht : t ∈ Ioo 0 1) (i : Fin n) :
      DifferentiableAt ℝ (fun u => c u i) t :=
    (((hC i).mono Ioo_subset_Icc_self).differentiableOn (by norm_num) t ht).differentiableAt
      (isOpen_Ioo.mem_nhds ht)
  have hu (far : Bool) :
      difference (fun s => sign far * unsignedVolume (c 0) r s far) h ≤
      difference (fun s => sign far * unsignedVolume (c 1) r s far) h := by
    apply SecondVariationComparison.monotone_of_flux
      (F := fun t s => sign far * unsignedVolume (c t) r s far)
      (w := speed c) (A := fun t ij s => area (c t) r s far ij) _ _ _ _ hh.le
    · exact fun s _ => continuousOn_const.mul (unsigned_cont c r s far (fun i => (hC i).continuousOn))
    · intro t ht s hs
      have inj : ∀ᶠ u in 𝓝 t, Function.Injective (c u) := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu using (hI u (Ioo_subset_Icc_self hu)).injective
      exact signed_first_variation c r s t hs far inj (hD ht)
        (hcell c r s t far hr hs (hI t (Ioo_subset_Icc_self ht)) (hD ht))
    · exact fun t ht ij => div_nonneg (deriv_nonneg (hM ij.1 ij.2) ht) (by norm_num)
    · exact fun t ht ij => area_convex (m:=d+3) (by omega) hn _ r
        (hI t (Ioo_subset_Icc_self ht)).injective far ij
  constructor
  · simpa [difference,sign,unsignedVolume,unionAtE] using hu false
  · have hneg := hu true
    simp only [difference,sign,unsignedVolume,if_true,neg_one_mul] at hneg
    change _ - _ + _ ≤ _ - _ + _
    unfold interAtE
    linarith

#print axioms smooth_from_cells
end SmoothVolumeComparison
