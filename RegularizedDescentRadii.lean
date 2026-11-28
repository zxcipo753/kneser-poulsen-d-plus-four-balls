import RegularizedDescent

/-! Passage to arbitrary nonnegative radii, preserving all boundary points. -/
noncomputable section
open Set MeasureTheory Metric Filter Topology
namespace RegularizedDescent
variable {d n : ℕ}

private def shift (k : ℕ) : ℝ := 1/((k:ℝ)+1)
private theorem shift_pos (k : ℕ) : 0 < shift k := by unfold shift; positivity
private theorem shift_le_one (k : ℕ) : shift k ≤ 1 := by
  apply (div_le_iff₀ (by positivity)).mpr; simp

theorem volumes_at_radii_limit {ι : Type*} [Fintype ι] [Nonempty ι]
    (p : ι → E d) (r : ι → ℝ) :
    Tendsto (fun k : ℕ => volume (⋃ i, closedBall (p i) (r i+shift k))) atTop
      (𝓝 (volume (⋃ i, closedBall (p i) (r i)))) ∧
    Tendsto (fun k : ℕ => volume (⋂ i, closedBall (p i) (r i+shift k))) atTop
      (𝓝 (volume (⋂ i, closedBall (p i) (r i)))) := by
  have hs (i : ι) : Tendsto (fun k => r i+shift k) atTop (𝓝 (r i)) := by
    simpa [shift] using tendsto_const_nhds (x:=r i) |>.add tendsto_one_div_add_atTop_nhds_zero_nat
  have hpoint (x : E d) : ∀ᶠ k : ℕ in atTop, ∀ i, (x ∈ closedBall (p i) (r i+shift k) ↔ x ∈ closedBall (p i) (r i)) := by
    apply eventually_all.mpr; intro i
    by_cases h : dist x (p i) ≤ r i
    · exact Eventually.of_forall (fun k => ⟨fun _ => h,fun _ => h.trans (le_add_of_nonneg_right (shift_pos k).le)⟩)
    · filter_upwards [(hs i).eventually_lt_const (lt_of_not_ge h)] with k hk
      exact ⟨fun hh => False.elim (not_le.mpr hk hh),fun hh => False.elim (h hh)⟩
  have hsub (i : ι) (k : ℕ) : closedBall (p i) (r i + shift k) ⊆ closedBall (p i) (r i+1) :=
    closedBall_subset_closedBall (add_le_add_left (shift_le_one _) _)
  constructor
  · have hc := isCompact_iUnion (fun i => isCompact_closedBall (p i) (r i+1))
    apply tendsto_measure_of_ae_tendsto_indicator atTop (MeasurableSet.iUnion (fun _ => measurableSet_closedBall))
      (fun _ => MeasurableSet.iUnion (fun _ => measurableSet_closedBall)) hc.measurableSet hc.measure_lt_top.ne
    · exact Eventually.of_forall (fun k => iUnion_mono (fun i => hsub i k))
    · apply ae_of_all; intro x
      filter_upwards [hpoint x] with k hk
      simpa only [mem_iUnion] using exists_congr hk
  · let j := Classical.arbitrary ι
    apply tendsto_measure_of_ae_tendsto_indicator atTop (MeasurableSet.iInter (fun _ => measurableSet_closedBall))
      (fun _ => MeasurableSet.iInter (fun _ => measurableSet_closedBall))
      (B := closedBall (p j) (r j+1)) measurableSet_closedBall measure_closedBall_lt_top.ne
    · exact Eventually.of_forall (fun k => (iInter_subset _ j).trans (hsub j k))
    · apply ae_of_all; intro x
      filter_upwards [hpoint x] with k hk
      simpa only [mem_iInter] using forall_congr' hk

theorem all_radii_from_smooth [Nonempty (Fin n)] (hn : n ≤ d+4)
    (hsmooth : SmoothComparison d n) (p q : Fin n → E d)
    (hex : ∀ i j, dist (q i) (q j) ≤ dist (p i) (p j))
    (r : Fin n → ℝ) (hr : ∀ i, 0 ≤ r i) :
    volume (⋃ i, closedBall (q i) (r i)) ≤ volume (⋃ i, closedBall (p i) (r i)) ∧
    volume (⋂ i, closedBall (p i) (r i)) ≤ volume (⋂ i, closedBall (q i) (r i)) := by
  have h (k : ℕ) := positive_from_smooth hn hsmooth p q hex (fun i => r i+shift k)
    (fun i => add_pos_of_nonneg_of_pos (hr i) (shift_pos k))
  have hp := volumes_at_radii_limit p r
  have hq := volumes_at_radii_limit q r
  exact ⟨le_of_tendsto_of_tendsto hq.1 hp.1 (Eventually.of_forall (fun k => (h k).1)),
    le_of_tendsto_of_tendsto hp.2 hq.2 (Eventually.of_forall (fun k => (h k).2))⟩

#print axioms all_radii_from_smooth
end RegularizedDescent
