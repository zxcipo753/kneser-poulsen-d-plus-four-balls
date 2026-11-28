import WallChartFlux
import WallBoundaries

/-! First variation of each actual centered weighted Voronoi cell, for near
and far power diagrams of affinely independent sites. -/
noncomputable section
open Set Filter MeasureTheory Topology Metric
open scoped RealInnerProductSpace
open WallSlicing
namespace KPVariation

variable {m n : ℕ}

private theorem centered_as_normal_cuts (p : Fin n → WallSlicing.E (m+1)) (r : Fin n → ℝ)
    (s : ℝ) (far : Bool) (i : Fin n) (hri : 0 ≤ r i^2+s) (hi : Function.Injective p) :
    PowerCells.centeredCell p r s far i =
    {x | ‖x‖^2 ≤ (Real.sqrt (r i^2+s))^2 ∧ ∀ j : {j : Fin n // j ≠ i},
      x ∈ orientedCut far (unitNormal (p i) (p j)) (intercept (p i) (p j) (r i) (r j))} := by
  ext x
  simp only [PowerCells.centeredCell,mem_setOf_eq,Real.sq_sqrt hri]
  apply and_congr_right
  intro _
  constructor
  · intro h j
    have hj := h j
    cases far
    · exact (PowerHalfspaces.norm_cut _ _ _ _ _ (hi.ne j.property)).mpr hj
    · exact (PowerHalfspaces.norm_far _ _ _ _ _ (hi.ne j.property)).mpr hj
  · intro h j
    by_cases hji : j=i
    · subst j; cases far <;> simp
    · have hj := h ⟨j,hji⟩
      cases far
      · exact (PowerHalfspaces.norm_cut _ _ _ _ _ (hi.ne hji)).mp hj
      · exact (PowerHalfspaces.norm_far _ _ _ _ _ (hi.ne hji)).mp hj

theorem eventual_injective_of_continuousAt {X : Type*} [TopologicalSpace X] [T2Space X]
    {p : ℝ → Fin n → X} {t : ℝ} (hp : ∀ i, ContinuousAt (fun u => p u i) t)
    (hi : Function.Injective (p t)) : ∀ᶠ u in 𝓝 t, Function.Injective (p u) := by
  have hh (i j : Fin n) : ∀ᶠ u in 𝓝 t, i ≠ j → p u i ≠ p u j := by
    by_cases h : i=j
    · simp [h]
    · have hne : {q : X × X | q.1 ≠ q.2} ∈ 𝓝 (p t i,p t j) :=
        (isOpen_ne_fun continuous_fst continuous_snd).mem_nhds (hi.ne h)
      have he : ∀ᶠ u in 𝓝 t, p u i ≠ p u j := ((hp i).prodMk (hp j)) hne
      exact he.mono (fun _ hu _ => hu)
  filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (hh i))] with u hu
  exact fun i j he => by_contra (fun hij => hu i j hij he)

/-- Measure-theoretic first variation of a weighted nearest/farthest cell.
The full sum includes the diagonal, assigned zero by definition. -/
theorem siteCell_derivative [Nonempty (Fin m)] (c : ℝ → Fin n → WallSlicing.E (m+1))
    (r : Fin n → ℝ) (t s : ℝ) (far : Bool) (i : Fin n)
    (hri : 0 ≤ r i^2+s) (hi : AffineIndependent ℝ (c t))
    (hc : ∀ j, DifferentiableAt ℝ (fun u => c u j) t) :
    HasDerivAt (fun u => volume.real (PowerCells.centeredCell (c u) r s far i))
      (∑ j, siteFlux c r t s far i j) t := by
  let J := {j : Fin n // j ≠ i}
  let f := fun (j : J) (u : ℝ) => unitNormal (c u i) (c u j)
  let H := fun (j : J) (u : ℝ) => intercept (c u i) (c u j) (r i) (r j)
  let O := fun (j : J) => directedFrame (c t) i j
  have hinj := eventual_injective_of_continuousAt (fun j => (hc j).continuousAt) hi.injective
  have df (j : J) : DifferentiableAt ℝ (f j) t :=
    normal_differentiable (hc _) (hc _) (hi.injective.ne j.property)
  have dH (j : J) : DifferentiableAt ℝ (H j) t :=
    intercept_differentiable _ _ (hc _) (hc _) (hi.injective.ne j.property)
  have unit (j : J) : ∀ᶠ u in 𝓝 t, ‖f j u‖ = 1 :=
    hinj.mono (fun u h => signedNormal _ _ (h.ne j.property))
  have frame (j : J) : O j (f j t) = EuclideanSpace.single 0 1 :=
    normal_aligned _ _ (hi.injective.ne j.property) _ (directedFrame_aligned ..)
  have tr (j k : J) (hkj : k ≠ j) : tail (O j (f k t)) ≠ 0 := by
    have hk : j.val ≠ k.val := fun h => hkj (Subtype.ext h.symm)
    have hraw := affine_projected_ne_zero (c t) hi i j.val k.val j.property k.property hk
      (O j) (directedFrame_aligned ..)
    have hscale : ‖c t k - c t i‖⁻¹ ≠ 0 :=
      inv_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hi.injective.ne k.property)))
    have eq : tail (O j (f k t)) = ‖c t k - c t i‖⁻¹ • tail (O j (c t k - c t i)) := by
      simp only [f,unitNormal,map_smul]; rfl
    rw [eq]
    exact smul_ne_zero hscale hraw
  have h := polyhedron_derivative (Real.sqrt (r i^2+s)) t far f H O df dH unit frame tr
  have hval (j : J) : chartFlux (Real.sqrt (r i^2+s)) far t f H O j = siteFlux c r t s far i j :=
    chartFlux_eq_siteFlux c r t s far i j hri hi.injective
  have hsum : (∑ j : J, chartFlux (Real.sqrt (r i^2+s)) far t f H O j) =
      ∑ j, siteFlux c r t s far i j := by
    simp_rw [hval]
    change (∑ j : {j : Fin n // j ≠ i}, siteFlux c r t s far i j.val) = _
    rw [← Finset.sum_subtype (Finset.univ.erase i) (fun j => by simp) (siteFlux c r t s far i)]
    simpa using Finset.sum_erase_add Finset.univ (siteFlux c r t s far i) (Finset.mem_univ i)
  rw [← hsum]
  apply h.congr_of_eventuallyEq
  filter_upwards [hinj] with u hu
  rw [centered_as_normal_cuts (c u) r s far i hri hu]

#print axioms siteCell_derivative
end KPVariation
