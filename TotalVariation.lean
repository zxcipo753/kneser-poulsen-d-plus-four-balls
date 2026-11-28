import WallSiteFlux
import FacetAssembly
import ActualWall
import SecondVariationComparison
import BallVolumeContinuity

/-! The finite sum in the near and far first variations, expressed using
genuine moving weighted power cells and their Euclidean wall measures. -/
noncomputable section
open MeasureTheory Filter Set Metric Topology
open WallSlicing PowerCells
namespace TotalVariation

def unsignedVolume {m n} (p : Fin n → E (m+1)) (r : Fin n → ℝ) (s : ℝ) (far : Bool) : ℝ :=
  if far then volume.real (⋂ i, closedBall (p i) (Real.sqrt (r i^2+s)))
  else volume.real (⋃ i, closedBall (p i) (Real.sqrt (r i^2+s)))

def sign (far : Bool) : ℝ := if far then -1 else 1

def area {m n} (p : Fin n → E (m+1)) (r : Fin n → ℝ) (s : ℝ) (far : Bool) (ij : Fin n × Fin n) :=
  if ij.1=ij.2 then 0 else volume.real (siteWall p r s far ij.1 ij.2)

def speed {m n} (c : ℝ → Fin n → E (m+1)) (t : ℝ) (ij : Fin n × Fin n) : ℝ :=
  deriv (fun u => dist (c u ij.1) (c u ij.2)) t/2

theorem decomposition {m n} [Nonempty (Fin n)] (p : Fin n → E (m+1)) (r : Fin n → ℝ)
    (hp : Function.Injective p) (s : ℝ) (hs : 0 ≤ s) (far : Bool) :
    unsignedVolume p r s far = ∑ i, volume.real (centeredCell p r s far i) := by
  have hf (f : Bool) (i : Fin n) : volume (centeredCell p r s f i) ≠ ⊤ := by
    refine measure_ne_top_of_subset (show centeredCell p r s f i ⊆ closedBall 0 (Real.sqrt (r i^2+s)) from ?_) measure_closedBall_lt_top.ne
    intro z hz
    rw [mem_closedBall,dist_zero_right]
    exact Real.le_sqrt_of_sq_le hz.1
  have hr (i : Fin n) := add_nonneg (sq_nonneg (r i)) hs
  obtain ⟨hu,hi⟩ := both_volumes p hp r s hr
  cases far
  · simp only [unsignedVolume,Bool.false_eq_true,if_false,measureReal_def,hu,ENNReal.toReal_sum (fun i _ => hf false i)]
  · simp only [unsignedVolume,if_true,measureReal_def,hi,ENNReal.toReal_sum (fun i _ => hf true i)]

theorem signed_flux_sum {m n} (c : ℝ → Fin n → E (m+1)) (r : Fin n → ℝ) (s t : ℝ) (far : Bool)
    (inj : Function.Injective (c t)) (hd : ∀ i, DifferentiableAt ℝ (fun u => c u i) t) :
    sign far * (∑ i, ∑ j, siteFlux c r t s far i j) =
      ∑ ij, speed c t ij * area (c t) r s far ij := by
  classical
  let f := siteFlux c r t s far
  have h (i j : Fin n) : f i j+f j i =
      sign far * (2 * speed c t (i,j) * area (c t) r s far (i,j)) := by
    by_cases hij : i=j
    · subst j; simp [f,area]
    · rw [show f i j+f j i = _ from siteFlux_pair c r t s far i j hij (inj.ne (Ne.symm hij)) (hd i) (hd j)]
      simp only [sign,speed,area,if_neg hij]
      ring
  have eq := FacetAssembly.ordered_flux f _ h
  change sign far * (∑ i, ∑ j, f i j) = _
  rw [eq,Fintype.sum_prod_type]
  simp_rw [show ∀ i j, sign far * (2 * speed c t (i,j) * area (c t) r s far (i,j)) =
    (2 * sign far)*(speed c t (i,j) * area (c t) r s far (i,j)) by intro i j; ring,
    ← Finset.mul_sum]
  cases far <;> simp [sign] <;> ring

theorem signed_first_variation {m n} [Nonempty (Fin n)] (c : ℝ → Fin n → E (m+1))
    (r : Fin n → ℝ) (s t : ℝ) (hs : 0 ≤ s) (far : Bool)
    (inj : ∀ᶠ u in 𝓝 t, Function.Injective (c u)) (hd : ∀ i, DifferentiableAt ℝ (fun u => c u i) t)
    (cells : ∀ i, HasDerivAt (fun u => volume.real (centeredCell (c u) r s far i))
      (∑ j, siteFlux c r t s far i j) t) :
    HasDerivAt (fun u => sign far * unsignedVolume (c u) r s far)
      (∑ ij, speed c t ij * area (c t) r s far ij) t := by
  have hh := (HasDerivAt.sum (u := Finset.univ) (fun i _ => cells i)).const_mul (sign far)
  rw [signed_flux_sum c r s t far inj.self_of_nhds hd] at hh
  apply hh.congr_of_eventuallyEq
  filter_upwards [inj] with u hu using congrArg (sign far * ·) (decomposition (c u) r hu s hs far)

theorem area_convex {m n} (hm : 3 ≤ m) (hn : n ≤ m+1) (p : Fin n → E (m+1))
    (r : Fin n → ℝ) (inj : Function.Injective p) (far : Bool) (ij : Fin n × Fin n) :
    ConvexOn ℝ univ (fun s => area p r s far ij) := by
  by_cases hij : ij.1 = ij.2
  · simpa only [area,if_pos hij] using (convexOn_const (c := (0:ℝ)) convex_univ)
  · simpa only [area,if_neg hij,siteWall] using ActualWall.full_wall_convex hm hn p r ij.1 ij.2
      (Ne.symm hij) (inj.ne (Ne.symm hij)) _ (directedFrame_aligned ..) far

#print axioms signed_first_variation
#print axioms area_convex
end TotalVariation
