import RegularizedDescentRadii
import SmoothVolumeComparison
import VariationSite

/-! Kneser–Poulsen volume inequalities for at most d+4 Euclidean balls.
The public statement is in expansion orientation. -/
noncomputable section
open MeasureTheory Metric
namespace KneserPoulsen

/-- The near/far Csikós identity used in the proof, for affinely independent
centers. Each unordered wall occurs twice in the ordered sum, with half
the distance derivative at each occurrence. -/
theorem csikos_power_variation {m n : ℕ} [Nonempty (Fin m)] [Nonempty (Fin n)]
    (c : ℝ → Fin n → EuclideanSpace ℝ (Fin (m+1))) (r : Fin n → ℝ)
    (s t : ℝ) (hs : 0 ≤ s) (far : Bool) (hi : AffineIndependent ℝ (c t))
    (hc : ∀ i, DifferentiableAt ℝ (fun u => c u i) t) :
    HasDerivAt (fun u => TotalVariation.sign far * TotalVariation.unsignedVolume (c u) r s far)
      (∑ ij, TotalVariation.speed c t ij * TotalVariation.area (c t) r s far ij) t := by
  apply TotalVariation.signed_first_variation c r s t hs far
    (KPVariation.eventual_injective_of_continuousAt (fun i => (hc i).continuousAt) hi.injective) hc
  exact fun i => KPVariation.siteCell_derivative c r t s far i (add_nonneg (sq_nonneg _) hs) hi hc

/-- Let q be an expansion of p. For arbitrary individually fixed
nonnegative radii the union volume increases and the common intersection
volume decreases, weakly in both cases. -/
theorem volume_d_plus_four {d n : ℕ} (_hd : 3 ≤ d) (hn₀ : 1 ≤ n) (hn : n ≤ d+4)
    (p q : Fin n → EuclideanSpace ℝ (Fin d)) (r : Fin n → ℝ)
    (hr : ∀ i, 0 ≤ r i)
    (hex : ∀ i j, dist (p i) (p j) ≤ dist (q i) (q j)) :
    volume (⋃ i, closedBall (p i) (r i)) ≤ volume (⋃ i, closedBall (q i) (r i)) ∧
    volume (⋂ i, closedBall (q i) (r i)) ≤ volume (⋂ i, closedBall (p i) (r i)) := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn₀⟩⟩
  apply RegularizedDescent.all_radii_from_smooth hn _ q p hex r hr
  apply SmoothVolumeComparison.smooth_from_cells hn
  intro c radii s t far _ hs hi hc i
  exact KPVariation.siteCell_derivative (m := d+3) c radii t s far i
    (add_nonneg (sq_nonneg _) hs) hi hc

/-- The first unrestricted eight-ball case in dimension four. -/
theorem four_dimensions_eight_balls (p q : Fin 8 → EuclideanSpace ℝ (Fin 4)) (r : Fin 8 → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hex : ∀ i j, dist (p i) (p j) ≤ dist (q i) (q j)) :
    volume (⋃ i, closedBall (p i) (r i)) ≤ volume (⋃ i, closedBall (q i) (r i)) ∧
    volume (⋂ i, closedBall (q i) (r i)) ≤ volume (⋂ i, closedBall (p i) (r i)) :=
  volume_d_plus_four (by decide) (by decide) (by decide) p q r hr hex

#print axioms csikos_power_variation
#print axioms volume_d_plus_four
#print axioms four_dimensions_eight_balls
end KneserPoulsen
