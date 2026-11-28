import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! Reassemble single-facet differences into the derivative of the whole
moving cell. A finite subset of competing sites has already moved; the
others remain at the reference time. -/
noncomputable section
open Set Filter
namespace KPVariation
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def stage (S : Finset ι) (t₀ t : ℝ) (i : ι) := if i ∈ S then t else t₀

theorem telescope_faces (V : (ι → ℝ) → ℝ) (t₀ : ℝ) (w : ι → ℝ)
    (switch : ∀ (S : Finset ι) (i : ι), i ∉ S →
      HasDerivAt (fun t => V (stage (insert i S) t₀ t) - V (stage S t₀ t)) (w i) t₀) :
    HasDerivAt (fun t => V (fun _ => t)) (∑ i, w i) t₀ := by
  have each (S : Finset ι) :
      HasDerivAt (fun t => V (stage S t₀ t)) (∑ i ∈ S, w i) t₀ := by
    induction S using Finset.induction_on with
    | empty =>
      simpa [stage] using (hasDerivAt_const t₀ (V (fun _ => t₀)))
    | @insert i S hi ih =>
      simpa only [sub_add_cancel,Finset.sum_insert hi] using (switch S i hi).add ih
  have hu (t : ℝ) : stage (Finset.univ : Finset ι) t₀ t = (fun _ => t) := by
    funext i; simp [stage]
  simpa only [hu] using each Finset.univ

#print axioms telescope_faces
end KPVariation
