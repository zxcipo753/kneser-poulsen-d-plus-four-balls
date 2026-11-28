import VariationCell
import PowerCells

/-! The exceptional sets of the previous moving-face theorem are null
for an adapted chart with transverse cuts. -/
noncomputable section
open Set Filter MeasureTheory Topology Metric
open scoped RealInnerProductSpace
namespace KPVariation
variable {m : ℕ} [Nonempty (Fin m)] {ι : Type*} [Fintype ι]
private abbrev E (m : ℕ) := EuclideanSpace ℝ (Fin m)

theorem horizontal_rim_null (c R : ℝ) :
    ∀ᵐ y : E m ∂volume, ‖y‖^2 + c^2 ≠ R^2 := by
  rw [ae_iff]
  apply measure_mono_null _ (Measure.addHaar_sphere volume (0 : E m) (Real.sqrt (R^2-c^2)))
  intro y hy
  have hh : ‖y‖^2+c^2 = R^2 := Classical.not_not.mp hy
  have he : R^2-c^2 = ‖y‖^2 := by linarith
  rw [mem_sphere,dist_zero_right,he,Real.sqrt_sq (norm_nonneg _)]

theorem horizontal_cut_null {n : E m} (hn : n ≠ 0) (s c b : ℝ) :
    ∀ᵐ y : E m ∂volume, ⟪n,y⟫+s*c ≠ b := by
  rw [ae_iff]
  apply measure_mono_null _ (PowerCells.null_level hn (b-s*c))
  intro y hy
  have hh : ⟪n,y⟫+s*c = b := Classical.not_not.mp hy
  change ⟪y,n⟫ = b-s*c
  linarith [real_inner_comm n y]

/-- Single-face derivative for a transversally clipped ball, with no
measure-theoretic or derivative-of-volume identity among the hypotheses. -/
theorem horizontal_volume_switch {a : ℝ → ℝ} {k : ℝ → E m} {a' t₀ R : ℝ} {k' : E m}
    (n : ι → ℝ → E m) (s b : ι → ℝ → ℝ)
    (ha : HasDerivAt a a' t₀) (hk : HasDerivAt k k' t₀) (hk₀ : k t₀ = 0)
    (hn : ∀ i, ContinuousAt (n i) t₀) (hs : ∀ i, ContinuousAt (s i) t₀)
    (hb : ∀ i, ContinuousAt (b i) t₀) (htrans : ∀ i, n i t₀ ≠ 0) :
    let C := fun t => clipped R (fun i => n i t) (fun i => s i t) (fun i => b i t)
    let G := fun t y => a t + ⟪k t,y⟫
    HasDerivAt (fun t =>
      (volume.prod volume).real (subgraph (G t) ∩ C t) -
      (volume.prod volume).real (subgraph (G t₀) ∩ C t))
      (∫ y, (a' + ⟪k',y⟫) * (C t₀).indicator (1 : E m × ℝ → ℝ) (y,a t₀)) t₀ := by
  simpa [hk₀] using clipped_volume_switch n s b ha hk hn hs hb
    (by simpa [hk₀] using horizontal_rim_null (m := m) (a t₀) R)
    (fun i => by simpa [hk₀] using horizontal_cut_null (htrans i) (s i t₀) (a t₀) (b i t₀))

def halfCut (w : E m) (l H : ℝ) : Set (E m × ℝ) := {p | ⟪w,p.1⟫ + l * p.2 ≤ H}

theorem halfCut_eq_subgraph {w : E m} {l H : ℝ} (hl : 0<l) :
    halfCut w l H = subgraph (fun y => H/l + ⟪-(l⁻¹ • w),y⟫) := by
  ext p
  change ⟪w,p.1⟫ + l*p.2 ≤ H ↔ p.2 ≤ H/l + ⟪-(l⁻¹ • w),p.1⟫
  rw [inner_neg_left,real_inner_smul_left]
  rw [show H / l + -(l⁻¹ * ⟪w,p.1⟫) = (H-⟪w,p.1⟫)/l by push_cast; ring,
    le_div_iff₀ hl]
  constructor <;> intro hh <;> linarith

/-- Ordinary unit normals and plane offsets give the per-face flux, including
the tangential rotation term, with the hemisphere orientation adapted at t₀. -/
theorem rotating_face_volume_switch {w : ℝ → E m} {l H : ℝ → ℝ} {w' : E m} {H' R t₀ : ℝ}
    (n : ι → ℝ → E m) (s b : ι → ℝ → ℝ)
    (hw : HasDerivAt w w' t₀) (hl : HasDerivAt l 0 t₀) (hH : HasDerivAt H H' t₀)
    (hw₀ : w t₀=0) (hl₀ : l t₀=1)
    (hn : ∀ i, ContinuousAt (n i) t₀) (hs : ∀ i, ContinuousAt (s i) t₀)
    (hb : ∀ i, ContinuousAt (b i) t₀) (ht : ∀ i, n i t₀ ≠ 0) :
    let C := fun t => clipped R (fun i => n i t) (fun i => s i t) (fun i => b i t)
    HasDerivAt (fun t =>
      (volume.prod volume).real (halfCut (w t) (l t) (H t) ∩ C t) -
      (volume.prod volume).real (halfCut (w t₀) (l t₀) (H t₀) ∩ C t))
      (∫ y, (H' - ⟪w',y⟫) * (C t₀).indicator (1 : E m × ℝ → ℝ) (y,H t₀)) t₀ := by
  let a := fun t => H t / l t
  let k := fun t => -((l t)⁻¹ • w t)
  have hne : l t₀ ≠ 0 := by rw [hl₀]; norm_num
  have ha : HasDerivAt a H' t₀ := by simpa [a,hl₀] using hH.div hl hne
  have hk : HasDerivAt k (-w') t₀ := by
    simpa [k,hl₀] using ((hl.inv hne).smul hw).neg
  have h := horizontal_volume_switch (R := R) n s b ha hk (by simp [k,hw₀]) hn hs hb ht
  dsimp only
  have he : ∀ᶠ t in 𝓝 t₀, 0<l t := hl.continuousAt.eventually (Ioi_mem_nhds (by linarith : 0<l t₀))
  have h0 : 0<l t₀ := by linarith
  have h' := h.congr_of_eventuallyEq (f₁ := fun t =>
    (volume.prod volume).real (halfCut (w t) (l t) (H t) ∩
      clipped R (fun i => n i t) (fun i => s i t) (fun i => b i t)) -
    (volume.prod volume).real (halfCut (w t₀) (l t₀) (H t₀) ∩
      clipped R (fun i => n i t) (fun i => s i t) (fun i => b i t))) (by
    filter_upwards [he] with t hlt
    rw [halfCut_eq_subgraph hlt, halfCut_eq_subgraph h0])
  simpa [a,k,hl₀,sub_eq_add_neg] using h'

#print axioms rotating_face_volume_switch
end KPVariation
