import WallMotion
import WallFrames

/-! Ordered facet integrals for a labeled family of moving sites. The
single-cell formula uses one oriented integral for each neighbor. The sum
of opposite orientations gives the center-distance speed times wall area. -/
noncomputable section
open Set MeasureTheory Metric
open scoped InnerProductSpace
namespace WallSlicing

def siteWall {m n} (p : Fin n → E (m+1)) (r : Fin n → ℝ) (s : ℝ) (far : Bool) (i j : Fin n) :=
  cutSlice (p i) (r i) p r (directedFrame p i j) (intercept (p i) (p j) (r i) (r j)) far s

def siteFlux {m n} (p : ℝ → Fin n → E (m+1)) (r : Fin n → ℝ) (t s : ℝ) (far : Bool)
    (i j : Fin n) : ℝ :=
  if i=j then 0 else
    let ε : ℝ := if far then -1 else 1
    let H := fun u => intercept (p u i) (p u j) (r i) (r j)
    let n := fun u => unitNormal (p u i) (p u j)
    let X := chart (p t i) (directedFrame (p t) i j) (H t)
    ∫ z in siteWall (p t) r s far i j, ε*deriv H t - inner (ε • deriv n t) (X z-p t i)

@[simp] theorem siteFlux_self {m n} (p : ℝ → Fin n → E (m+1)) (r : Fin n → ℝ) (t s : ℝ)
    (far : Bool) (i : Fin n) : siteFlux p r t s far i i = 0 := by simp [siteFlux]

theorem siteFlux_pair {m n} (p : ℝ → Fin n → E (m+1)) (r : Fin n → ℝ) (t s : ℝ)
    (far : Bool) (i j : Fin n) (hij : i ≠ j) (hpos : p t j ≠ p t i)
    (hi : DifferentiableAt ℝ (fun u => p u i) t) (hj : DifferentiableAt ℝ (fun u => p u j) t) :
    siteFlux p r t s far i j + siteFlux p r t s far j i =
      (if far then -1 else 1 : ℝ) * deriv (fun u => dist (p u i) (p u j)) t *
        volume.real (siteWall (p t) r s far i j) := by
  have h := moving_paired_flux (r i) (r j) hi hj hpos (p t) r
    (directedFrame (p t) i j) (directedFrame_aligned ..) far s
  simp only [siteFlux, if_neg hij, if_neg hij.symm, siteWall, directedFrame_swap (p t) hij] 
  simpa only [dist_comm (p _ i) (p _ j),dist_eq_norm] using h

#print axioms siteFlux_pair
end WallSlicing
