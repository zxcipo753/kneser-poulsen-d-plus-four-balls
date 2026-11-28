import WallPower
import Mathlib.MeasureTheory.Group.Integral

/-! Both power cells give the same Lebesgue integral on their common wall.
Reverse the orientation of the entire orthonormal chart and change tangential
coordinate by z ↦ -z when swapping the two sites. -/
noncomputable section
open MeasureTheory Set Metric
open scoped InnerProductSpace ENNReal
namespace WallSlicing

def opposite {m} (R : E m ≃ₗᵢ[ℝ] E m) := R.trans (LinearIsometryEquiv.neg ℝ)

theorem opposite_aligned {m} (a v : E (m+1)) (R : E (m+1) ≃ₗᵢ[ℝ] E (m+1))
    (hR : R (v-a) = EuclideanSpace.single 0 ‖v-a‖) :
    opposite R (a-v) = EuclideanSpace.single 0 ‖a-v‖ := by
  change -(R (a-v)) = _
  rw [← neg_sub v a, map_neg, neg_neg, hR, norm_neg]

theorem intercept_swap {m} (a v : E (m+1)) (r rv : ℝ) (hv : v ≠ a) :
    intercept v a rv r = ‖v-a‖ - intercept a v r rv := by
  unfold intercept
  rw [norm_sub_rev a v]
  field_simp [norm_ne_zero_iff.mpr (sub_ne_zero.mpr hv)]
  ring

theorem head_tail_flip {m} (l h : ℝ) (z : E m) :
    -joinCoords (l-h) (-z) + EuclideanSpace.single 0 l = joinCoords h z := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change -(joinCoords (l-h) (-z) 0) + EuclideanSpace.single 0 l 0 = joinCoords h z 0
    simp [head_join, EuclideanSpace.single_apply]
  · change -(tail (joinCoords (l-h) (-z)) j) + EuclideanSpace.single 0 l j.succ =
      tail (joinCoords h z) j
    simp [tail_join,EuclideanSpace.single_apply]

theorem chart_swap {m} (a v : E (m+1)) (r rv : ℝ) (hv : v ≠ a)
    (R : E (m+1) ≃ₗᵢ[ℝ] E (m+1)) (hR : R (v-a) = EuclideanSpace.single 0 ‖v-a‖) (z : E m) :
    chart v (opposite R) (intercept v a rv r) (-z) = chart a R (intercept a v r rv) z := by
  rw [intercept_swap _ _ _ _ hv]
  change R.symm (-joinCoords _ (-z)) + v = R.symm (joinCoords _ z) + a
  have hv' : v = R.symm (EuclideanSpace.single 0 ‖v-a‖) + a := by
    rw [← hR,R.symm_apply_apply,sub_add_cancel]
  calc
    _ = R.symm (-joinCoords (‖v-a‖-intercept a v r rv) (-z)) +
          (R.symm (EuclideanSpace.single 0 ‖v-a‖) + a) := congrArg (_ + ·) hv'
    _ = _ := by rw [← add_assoc,← map_add,head_tail_flip]

theorem cutSlice_swap {m k} (a v : E (m+1)) (r rv : ℝ) (hv : v ≠ a)
    (p : Fin k → E (m+1)) (rp : Fin k → ℝ)
    (R : E (m+1) ≃ₗᵢ[ℝ] E (m+1)) (hR : R (v-a) = EuclideanSpace.single 0 ‖v-a‖)
    (far : Bool) (s : ℝ) :
    Neg.neg ⁻¹' cutSlice v rv p rp (opposite R) (intercept v a rv r) far s =
      cutSlice a r p rp R (intercept a v r rv) far s := by
  ext z
  have hx : chart a R (intercept a v r rv) z ∈ range (chart a R (intercept a v r rv)) :=
    mem_range_self _
  rw [range_chart a v r rv hv R hR] at hx
  change PowerCells.power v rv _ = PowerCells.power a r _ at hx
  simp only [cutSlice,mem_preimage,mem_setOf_eq,chart_swap a v r rv hv R hR z,hx]

theorem cutSlice_compact {m k} (a : E (m+1)) (r : ℝ) (p : Fin k → E (m+1)) (rp : Fin k → ℝ)
    (R : E (m+1) ≃ₗᵢ[ℝ] E (m+1)) (h : ℝ) (far : Bool) (s : ℝ) :
    IsCompact (cutSlice a r p rp R h far s) := by
  have hp (v : E (m+1)) (q : ℝ) : Continuous (fun z => PowerCells.power v q (chart a R h z)) :=
    (((chart_isometry a R h).continuous.dist continuous_const).pow 2).sub continuous_const
  have hc : IsClosed (cutSlice a r p rp R h far s) := by
    have hclip := isClosed_le (hp a r) (show Continuous (fun _ : E m => s) from continuous_const)
    cases far
    · convert hclip.inter (isClosed_iInter (fun i => isClosed_le (hp a r) (hp (p i) (rp i)))) using 1
      ext z; simp [cutSlice]
    · convert hclip.inter (isClosed_iInter (fun i => isClosed_le (hp (p i) (rp i)) (hp a r))) using 1
      ext z; simp [cutSlice]
  apply (isCompact_closedBall (0 : E m) (|s+r^2-h^2|+1)).of_isClosed_subset hc
  intro z hz
  have hclip := hz.1
  change PowerCells.power a r (chart a R h z) ≤ s at hclip
  simp only [PowerCells.power,chart,dist_eq_norm,add_sub_cancel_right,R.symm.norm_map,
    norm_sq_head_tail,head_join,tail_join] at hclip
  rw [mem_closedBall,dist_zero_right]
  nlinarith [sq_nonneg (‖z‖-1/2), le_abs_self (s+r^2-h^2)]

/-- Change of orientation in a set integral on the wall, covering any
integrand including position-dependent normal speeds. -/
theorem flip_integral {m} (A B : Set (E m)) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : Neg.neg ⁻¹' B = A) (f : E m → ℝ) :
    ∫ z in B, f z = ∫ z in A, f (-z) := by
  rw [← integral_indicator hA,← integral_indicator hB,← integral_neg_eq_self (B.indicator f) volume]
  apply integral_congr_ae
  exact ae_of_all _ (fun z => by
    by_cases hz : z ∈ A
    · have h : -z ∈ B := by change z ∈ Neg.neg ⁻¹' B; rw [hAB]; exact hz
      simp [h,hz]
    · have h : -z ∉ B := by intro he; apply hz; rw [← hAB]; exact he
      simp [h,hz])

/-- A paired first variation in the charts centered at the two sites. Each
normal-speed function is an affine function of the physical wall position. -/
theorem paired_flux {m k} (a v : E (m+1)) (r rv : ℝ) (hv : v ≠ a)
    (p : Fin k → E (m+1)) (rp : Fin k → ℝ) (R : E (m+1) ≃ₗᵢ[ℝ] E (m+1))
    (hR : R (v-a) = EuclideanSpace.single 0 ‖v-a‖) (far : Bool) (s : ℝ)
    (w : E (m+1)) (hw : (inner w (v-a) : ℝ) = 0) (b c : ℝ) :
    (∫ z in cutSlice a r p rp R (intercept a v r rv) far s,
      b - inner w (chart a R (intercept a v r rv) z - a)) +
    (∫ z in cutSlice v rv p rp (opposite R) (intercept v a rv r) far s,
      c - inner (-w) (chart v (opposite R) (intercept v a rv r) z - v)) =
    (b+c) * volume.real (cutSlice a r p rp R (intercept a v r rv) far s) := by
  let A := cutSlice a r p rp R (intercept a v r rv) far s
  let B := cutSlice v rv p rp (opposite R) (intercept v a rv r) far s
  have ha : IsCompact A := cutSlice_compact .. 
  have hb : IsCompact B := cutSlice_compact ..
  let f := fun z => b - inner w (chart a R (intercept a v r rv) z - a)
  let g := fun z => c - inner (-w) (chart v (opposite R) (intercept v a rv r) z - v)
  have hf : Continuous f := continuous_const.sub (continuous_const.inner
    ((chart_isometry a R (intercept a v r rv)).continuous.sub continuous_const))
  have hg : Continuous g := continuous_const.sub (continuous_const.inner
    ((chart_isometry v (opposite R) (intercept v a rv r)).continuous.sub continuous_const))
  change (∫ z in A, f z) + (∫ z in B, g z) = (b+c) * volume.real A
  have hi : IntegrableOn (fun z : E m => g (-z)) A volume :=
    (hg.comp continuous_neg).continuousOn.integrableOn_compact ha
  rw [flip_integral A B ha.measurableSet hb.measurableSet (cutSlice_swap a v r rv hv p rp R hR far s) g,
    ← integral_add (hf.continuousOn.integrableOn_compact ha) hi]
  have hsum z : f z + g (-z) = b+c := by
    simp only [f,g,chart_swap a v r rv hv R hR z,inner_neg_left,inner_sub_right] 
    rw [inner_sub_right] at hw
    linarith
  simp only [hsum,setIntegral_const,smul_eq_mul,mul_comm]

#print axioms cutSlice_swap
#print axioms paired_flux
end WallSlicing
