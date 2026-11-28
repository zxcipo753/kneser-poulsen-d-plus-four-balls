import VariationTelescope
import PowerCells

/-! Finite bookkeeping for moving clipped cells. After neighboring sites
are paired, the sum of ordered facet fluxes is one half of the sum of
paired fluxes. Diagonal entries are never interpreted as physical walls. -/
noncomputable section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace
namespace FacetAssembly
open KPVariation
variable {ι X : Type*} [Fintype ι] [DecidableEq ι]

def mixed (ball : Set X) (cut : ι → ℝ → Set X) (u : ι → ℝ) : Set X :=
  {x | x ∈ ball ∧ ∀ j, x ∈ cut j (u j)}

def others (ball : Set X) (cut : ι → ℝ → Set X) (i : ι) (u : ι → ℝ) : Set X :=
  {x | x ∈ ball ∧ ∀ j : {j : ι // j ≠ i}, x ∈ cut j (u j)}

theorem mixed_eq (ball : Set X) (cut : ι → ℝ → Set X) (i : ι) (u : ι → ℝ) :
    mixed ball cut u = cut i (u i) ∩ others ball cut i u := by
  ext x
  constructor
  · rintro ⟨hb,h⟩
    exact ⟨h i, hb, fun j => h j⟩
  · rintro ⟨hi,hb,h⟩
    refine ⟨hb, fun j => ?_⟩
    by_cases hj : j=i
    · simpa [hj] using hi
    · exact h ⟨j,hj⟩

theorem others_insert (ball : Set X) (cut : ι → ℝ → Set X)
    (i : ι) (S : Finset ι) (t₀ t : ℝ) :
    others ball cut i (stage (insert i S) t₀ t) = others ball cut i (stage S t₀ t) := by
  ext x
  apply and_congr_right
  intro _
  exact forall_congr' (fun j => by simp [stage,j.property])

theorem cell_derivative [MeasureSpace X] (ball : Set X) (cut : ι → ℝ → Set X) (t₀ : ℝ)
    (flux : ι → ℝ)
    (face : ∀ (S : Finset ι) (i : ι), i ∉ S →
      HasDerivAt (fun t =>
        volume.real (cut i t ∩ others ball cut i (stage S t₀ t)) -
        volume.real (cut i t₀ ∩ others ball cut i (stage S t₀ t))) (flux i) t₀) :
    HasDerivAt (fun t => volume.real (mixed ball cut (fun _ => t))) (∑ j, flux j) t₀ := by
  apply telescope_faces (fun u => volume.real (mixed ball cut u))
  intro S i hi
  simpa only [mixed_eq ball cut i,others_insert,stage,Finset.mem_insert_self,if_true,hi,if_false]
    using face S i hi

/-- Ordered entries may include the diagonal with value zero. The identity
also applies before the diagonal is removed. -/
theorem ordered_flux (f g : ι → ι → ℝ) (hp : ∀ i j, f i j + f j i = g i j) :
    (∑ i, ∑ j, f i j) = (∑ i, ∑ j, g i j)/2 := by
  have h : (∑ i, ∑ j, g i j) = (∑ i, ∑ j, f i j) + (∑ i, ∑ j, f j i) := by
    simp_rw [← hp,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => f j i)] at h
  linarith

#print axioms cell_derivative
#print axioms ordered_flux
end FacetAssembly
