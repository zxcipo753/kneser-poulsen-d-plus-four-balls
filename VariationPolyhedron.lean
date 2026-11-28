import VariationFar
import FacetAssembly

/-! The first variation of an arbitrary ball clipped by a finite transverse
family of moving Euclidean halfspaces. -/
noncomputable section
open Set Filter MeasureTheory Topology Metric
open scoped RealInnerProductSpace
open WallSlicing
namespace KPVariation
variable {m : ℕ} [Nonempty (Fin m)] {ι : Type*} [Fintype ι] [DecidableEq ι]

def orientedCut (far : Bool) (f : WallSlicing.E (m+1)) (H : ℝ) : Set (WallSlicing.E (m+1)) :=
  if far then farCut f H else cut f H

def faceDomain (R : ℝ) (far : Bool) (f : ι → WallSlicing.E (m+1)) (H : ι → ℝ) (j : ι) :
    Set (WallSlicing.E (m+1)) :=
  {x | ‖x‖^2 ≤ R^2 ∧ ∀ k : {k : ι // k ≠ j}, x ∈ orientedCut far (f k) (H k)}

def chartFlux (R : ℝ) (far : Bool) (t₀ : ℝ) (f : ι → ℝ → WallSlicing.E (m+1)) (H : ι → ℝ → ℝ)
    (O : ι → WallSlicing.E (m+1) ≃ₗᵢ[ℝ] WallSlicing.E (m+1)) (j : ι) : ℝ :=
  let P := fun y => (O j).symm (joinCoords (H j t₀) y)
  let F := faceDomain R far (fun i => f i t₀) (fun i => H i t₀) j
  (if far then -1 else 1) * ∫ y, (deriv (H j) t₀-⟪deriv (f j) t₀,P y⟫) * F.indicator 1 (P y)

theorem polyhedron_derivative (R t₀ : ℝ) (far : Bool) (f : ι → ℝ → WallSlicing.E (m+1))
    (H : ι → ℝ → ℝ) (O : ι → WallSlicing.E (m+1) ≃ₗᵢ[ℝ] WallSlicing.E (m+1))
    (hf : ∀ j, DifferentiableAt ℝ (f j) t₀) (hH : ∀ j, DifferentiableAt ℝ (H j) t₀)
    (hu : ∀ j, ∀ᶠ t in 𝓝 t₀, ‖f j t‖=1)
    (hO : ∀ j, O j (f j t₀) = EuclideanSpace.single 0 1)
    (ht : ∀ j k, k ≠ j → tail (O j (f k t₀)) ≠ 0) :
    HasDerivAt (fun t => volume.real {x | ‖x‖^2 ≤ R^2 ∧ ∀ j, x ∈ orientedCut far (f j t) (H j t)})
      (∑ j, chartFlux R far t₀ f H O j) t₀ := by
  let ball := {x : WallSlicing.E (m+1) | ‖x‖^2 ≤ R^2}
  let A := fun j t => orientedCut far (f j t) (H j t)
  apply FacetAssembly.cell_derivative ball A t₀
  intro S j _
  let η := fun (k : {k : ι // k ≠ j}) (t : ℝ) => stage S t₀ t k
  have hη (k : {k : ι // k ≠ j}) : ContinuousAt (η k) t₀ := by
    by_cases h : k.val ∈ S
    · simpa only [η,stage,if_pos h] using (continuousAt_id : ContinuousAt id t₀)
    · simpa only [η,stage,if_neg h] using (continuousAt_const : ContinuousAt (fun _ : ℝ => t₀) t₀)
  have hbase (k : {k : ι // k ≠ j}) : η k t₀ = t₀ := by simp [η,stage]
  let n := fun (k : {k : ι // k ≠ j}) t => f k (η k t)
  let b := fun (k : {k : ι // k ≠ j}) t => H k (η k t)
  have hn k : ContinuousAt (n k) t₀ := by
    apply ContinuousAt.comp _ (hη k)
    rw [hbase]; exact (hf _).continuousAt
  have hb k : ContinuousAt (b k) t₀ := by
    apply ContinuousAt.comp _ (hη k)
    rw [hbase]; exact (hH _).continuousAt
  have ht' k : tail (O j (n k t₀)) ≠ 0 := by simpa [n,hbase] using ht j k k.property
  have htailneg (x : WallSlicing.E (m+1)) : tail (-x) = -tail x := rfl
  cases far
  · have h := euclidean_face_switch (R := R) n b (O j) (hf j).hasDerivAt (hH j).hasDerivAt
      (hu j) (hO j) hn hb ht'
    simpa [FacetAssembly.others, ball, A, n, b, η,faceDomain, chartFlux, orientedCut,body,stage] using h
  · have h := euclidean_far_face_switch (R := R) (fun k t => -n k t) (fun k t => -b k t)
      (O j) (hf j).hasDerivAt (hH j).hasDerivAt (hu j) (hO j)
      (fun k => (hn k).neg) (fun k => (hb k).neg) (fun k => by simpa [htailneg] using ht' k)
    simpa [FacetAssembly.others,ball,A,n,b,η,faceDomain,chartFlux,orientedCut,body,farCut,stage,
      inner_neg_left] using h

#print axioms polyhedron_derivative
end KPVariation
