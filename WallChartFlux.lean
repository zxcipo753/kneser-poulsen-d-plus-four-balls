import WallSiteFlux
import VariationPolyhedron
import PowerHalfspaces

/-! The analytic facet-switch integrand integrates over exactly the actual
clipped power wall. The two descriptions give the same signed flux. -/
noncomputable section
open Set MeasureTheory Real
open scoped RealInnerProductSpace
namespace WallSlicing
open KPVariation

theorem chartFlux_eq_siteFlux {m n} (c : ℝ → Fin n → E (m+1)) (r : Fin n → ℝ) (t s : ℝ)
    (far : Bool) (i : Fin n) (j : {j : Fin n // j ≠ i}) (hri : 0 ≤ r i^2+s)
    (hinj : Function.Injective (c t)) :
    KPVariation.chartFlux (Real.sqrt (r i^2+s)) far t
      (fun (j : {j : Fin n // j ≠ i}) u => unitNormal (c u i) (c u j))
      (fun j u => intercept (c u i) (c u j) (r i) (r j))
      (fun j => directedFrame (c t) i j) j = siteFlux c r t s far i j := by
  let O := directedFrame (c t) i j
  let H := fun u => intercept (c u i) (c u j) (r i) (r j)
  let f := fun u => unitNormal (c u i) (c u j)
  let P := fun y : E m => O.symm (joinCoords (H t) y)
  let A := siteWall (c t) r s far i j
  let F := faceDomain (Real.sqrt (r i^2+s)) far
    (fun j : {j : Fin n // j ≠ i} => unitNormal (c t i) (c t j))
    (fun j => intercept (c t i) (c t j) (r i) (r j)) j
  have hm : MeasurableSet A := (cutSlice_compact (c t i) (r i) (c t) r O (H t) far s).measurableSet
  have hmem y : P y ∈ F ↔ y ∈ A := by
    have h := PowerHalfspaces.wall_mem (c t) r i j hinj j.property O (directedFrame_aligned ..) far s y
    change _ ↔ y ∈ cutSlice (c t i) (r i) (c t) r O (H t) far s
    dsimp only at h
    refine Iff.trans ?_ h.symm
    change (‖P y‖^2 ≤ (sqrt (r i^2+s))^2 ∧ _) ↔ _
    rw [sq_sqrt hri]
    refine and_congr_right (fun _ => ?_)
    constructor
    · intro hall k hki hkj
      let k' : {k : Fin n // k ≠ i} := ⟨k,hki⟩
      have hne : k' ≠ j := fun e => hkj (congrArg Subtype.val e)
      have hk := hall (⟨k',hne⟩ : {k : {k : Fin n // k ≠ i} // k ≠ j})
      cases far <;> exact hk
    · intro hall k
      have hkj : (k.val : Fin n) ≠ (j : Fin n) := fun e => k.property (Subtype.ext e)
      have hk := hall (k.val : Fin n) k.val.property hkj
      cases far <;> exact hk
  let g := fun y => deriv H t - inner (deriv f t) (P y)
  let ε : ℝ := if far then -1 else 1
  have he : (∫ y, g y * F.indicator (1 : E (m+1) → ℝ) (P y)) = ∫ y in A, g y := by
    rw [← integral_indicator hm]
    apply integral_congr_ae
    apply ae_of_all
    intro y
    by_cases h : y ∈ A
    · simp [indicator_of_mem h,indicator_of_mem ((hmem y).mpr h)]
    · simp [indicator_of_not_mem h,indicator_of_not_mem (fun e => h ((hmem y).mp e))]
  unfold KPVariation.chartFlux siteFlux
  rw [if_neg j.property.symm]
  change ε * (∫ y, g y * F.indicator (1 : E (m+1) → ℝ) (P y)) =
    ∫ y in A, ε*deriv H t - inner (ε • deriv f t) (chart (c t i) O (H t) y - c t i)
  rw [he,← integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro y
  simp only [g,chart,add_sub_cancel_right,P,real_inner_smul_left,mul_sub]

#print axioms chartFlux_eq_siteFlux
end WallSlicing
