import VolumeDescent
import RegularizedMotion
import DistanceVolumeContinuity
import Mathlib.Analysis.SpecificLimits.Basic

/-! Endpoint passage for the four-normal lift. The only geometric comparison
input is for genuine smooth expanding paths in general affine position. -/
noncomputable section
open Set MeasureTheory Metric Filter Topology
open VolumeDescent
namespace RegularizedDescent

abbrev E (m : ℕ) := EuclideanSpace ℝ (Fin m)
variable {κ ι : Type*} [Fintype κ] [Fintype ι] [Nonempty ι]

def unionAtE (c : ι → EuclideanSpace ℝ κ) (r : ι → ℝ) (s : ℝ) : ℝ :=
  volume.real (⋃ i, closedBall (c i) (Real.sqrt (r i^2+s)))

def interAtE (c : ι → EuclideanSpace ℝ κ) (r : ι → ℝ) (s : ℝ) : ℝ :=
  volume.real (⋂ i, closedBall (c i) (Real.sqrt (r i^2+s)))

def SmoothComparison (d n : ℕ) [Nonempty (Fin n)] : Prop :=
  ∀ c : ℝ → Fin n → E (d+4),
    (∀ i, ContDiffOn ℝ 1 (fun t => c t i) (Icc 0 1)) →
    (∀ t ∈ Icc (0:ℝ) 1, AffineIndependent ℝ (c t)) →
    (∀ i j, MonotoneOn (fun t => dist (c t i) (c t j)) (Icc (0:ℝ) 1)) →
    ∀ r : Fin n → ℝ, (∀ i, 0 < r i) → ∀ h : ℝ, 0 < h →
    difference (unionAtE (c 0) r) h ≤ difference (unionAtE (c 1) r) h ∧
    difference (interAtE (c 1) r) h ≤ difference (interAtE (c 0) r) h

abbrev Interval := Icc (0:ℝ) 1
private def origin : Interval := ⟨0,by constructor <;> norm_num⟩
private def seq (k : ℕ) : Interval := ⟨1/((k:ℝ)+1), by
  constructor; · positivity
  apply (div_le_iff₀ (by positivity)).mpr; simp⟩

private theorem closed_at_zero (f g : Interval → ℝ) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x : Interval, 0 < x.val → f x ≤ g x) : f origin ≤ g origin := by
  have hs : Tendsto seq atTop (𝓝 origin) := tendsto_subtype_rng.mpr tendsto_one_div_add_atTop_nhds_zero_nat
  exact le_of_tendsto_of_tendsto (hf.continuousAt.tendsto.comp hs) (hg.continuousAt.tendsto.comp hs)
    (Eventually.of_forall (fun k => h (seq k) (by change 0 < 1/((k:ℝ)+1); positivity)))

private theorem difference_continuous [Nonempty κ] (P : Interval → ι → EuclideanSpace ℝ κ)
    (hP : ∀ i j, Continuous (fun x => dist (P x i) (P x j))) (r : ι → ℝ) (h : ℝ) :
    Continuous (fun x => difference (unionAtE (P x) r) h) ∧
    Continuous (fun x => difference (interAtE (P x) r) h) := by
  have hc (s : ℝ) : Continuous (fun x => unionAtE (P x) r s) ∧
      Continuous (fun x => interAtE (P x) r s) := by
    have hv := DistanceVolumeContinuity.volumes_along_distances_fintype P (fun i => Real.sqrt (r i^2+s)) hP
    constructor
    · apply continuous_iff_continuousAt.mpr; intro x
      apply ENNReal.tendsto_toReal _ |>.comp hv.1.continuousAt.tendsto
      exact (isCompact_iUnion (fun i => isCompact_closedBall (P x i)
        (Real.sqrt (r i^2+s)))).measure_lt_top.ne
    · apply continuous_iff_continuousAt.mpr; intro x
      apply ENNReal.tendsto_toReal _ |>.comp hv.2.continuousAt.tendsto
      exact measure_ne_top_of_subset (Set.iInter_subset _ (Classical.arbitrary ι)) measure_closedBall_lt_top.ne
  exact ⟨(((hc (2*h)).1.sub (continuous_const.mul (hc h).1)).add (hc 0).1),
         (((hc (2*h)).2.sub (continuous_const.mul (hc h).2)).add (hc 0).2)⟩

def indexFour (d : ℕ) : LiftFour.Lift d ≃ₗᵢ[ℝ] E (d+4) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv

def embedded {d : ℕ} (p : E d) : E (d+4) := indexFour d (LiftFour.flat p)

theorem embedded_dist {d : ℕ} (x y : E d) : dist (embedded x) (embedded y) = dist x y := by
  unfold embedded
  rw [(indexFour d).dist_map]
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [LiftFour.split_flat,LiftFour.flat,MeasurableEquiv.apply_symm_apply]; simp

omit [Nonempty ι] in
theorem flat_volumes {d : ℕ} (p : ι → E d) (r : ι → ℝ) (s : ℝ) :
    unionAtE (embedded ∘ p) r s = unionAt (LiftFour.flat ∘ p) r s ∧
    interAtE (embedded ∘ p) r s = interAt (LiftFour.flat ∘ p) r s := by
  let e := indexFour d
  let B := fun i => closedBall (embedded (p i)) (Real.sqrt (r i^2+s))
  have hB (i : ι) : e ⁻¹' B i = closedBall (LiftFour.flat (p i)) (Real.sqrt (r i^2+s)) :=
    e.isometry.preimage_closedBall _ _
  constructor
  · change (volume (⋃ i, B i)).toReal = _
    rw [← e.measurePreserving.measure_preimage (MeasurableSet.iUnion (fun _ => measurableSet_closedBall)).nullMeasurableSet, preimage_iUnion]
    change (volume (⋃ i, e ⁻¹' B i)).toReal = _
    simp_rw [hB]; rfl
  · change (volume (⋂ i, B i)).toReal = _
    rw [← e.measurePreserving.measure_preimage (MeasurableSet.iInter (fun _ => measurableSet_closedBall)).nullMeasurableSet, preimage_iInter]
    change (volume (⋂ i, e ⁻¹' B i)).toReal = _
    simp_rw [hB]; rfl

/-- Even independently selected positive regularizations converge in volume at
their endpoints, since the squared-distance data have continuous extensions. -/
theorem positive_from_smooth {d n : ℕ} [Nonempty (Fin n)] (hn : n ≤ d+4)
    (hsmooth : SmoothComparison d n) (p q : Fin n → E d)
    (hex : ∀ i j, dist (q i) (q j) ≤ dist (p i) (p j))
    (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) :
    volume (⋃ i, closedBall (q i) (r i)) ≤ volume (⋃ i, closedBall (p i) (r i)) ∧
    volume (⋂ i, closedBall (p i) (r i)) ≤ volume (⋂ i, closedBall (q i) (r i)) := by
  classical
  have hdim : n ≤ (d+4)+1 := by omega
  let K := fun i j : Fin n => RegularizedMotion.penalty (i.castLE hdim) (j.castLE hdim)
  have choice (ε : ℝ) (hε : 0 < ε) := RegularizedMotion.exists_smooth (d:=d) hdim q p hε
  choose c hC hI hD using choice
  let endpoint (base : Fin n → E d) (t : ℝ) (x : Interval) : Fin n → E (d+4) :=
    if h : 0 < (x : ℝ) then c x h t else embedded ∘ base
  have hdist (base : Fin n → E d) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1)
      (he : ∀ i j, (1-t)*dist (q i) (q j)^2 + t*dist (p i) (p j)^2 = dist (base i) (base j)^2)
      (i j : Fin n) : Continuous (fun x : Interval => dist (endpoint base t x i) (endpoint base t x j)) := by
    have hsq (x : Interval) : dist (endpoint base t x i) (endpoint base t x j)^2 =
        dist (base i) (base j)^2 + x.val*K i j := by
      by_cases hx : 0 < x.val
      · simpa only [endpoint,dif_pos hx,he,K] using hD x hx t ht i j
      · have hzero : x.val=0 := le_antisymm (le_of_not_gt hx) x.prop.1
        simp only [endpoint,dif_neg hx,Function.comp_apply, embedded_dist,hzero,zero_mul,add_zero]
    have hc : Continuous (fun x : Interval => Real.sqrt (dist (base i) (base j)^2+x.val*K i j)) := by fun_prop
    simpa only [← hsq, Real.sqrt_sq dist_nonneg] using hc
  have h0 : (0:ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
  have h1 : (1:ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
  have hq := difference_continuous (endpoint q 0) (hdist q 0 h0 (by simp)) r
  have hp := difference_continuous (endpoint p 1) (hdist p 1 h1 (by simp)) r
  have hboth (h : ℝ) (hh : 0 < h) :
      difference (unionAtE (embedded ∘ q) r) h ≤ difference (unionAtE (embedded ∘ p) r) h ∧
      difference (interAtE (embedded ∘ p) r) h ≤ difference (interAtE (embedded ∘ q) r) h := by
    have hw (x : Interval) (hx : 0 < x.val) := hsmooth (c x hx) (hC x hx) (hI x hx)
      (fun i j u hu v hv huv => (sq_le_sq₀ dist_nonneg dist_nonneg).mp (by
        rw [hD x hx u hu,hD x hx v hv]
        nlinarith [mul_nonneg (sub_nonneg.mpr huv) (sub_nonneg.mpr ((sq_le_sq₀ dist_nonneg dist_nonneg).mpr (hex i j)))])) r hr h hh
    have he0 (b : Fin n → E d) (t : ℝ) : endpoint b t origin = embedded ∘ b := by
      dsimp [endpoint,origin]; simp
    have hepos (b : Fin n → E d) (t : ℝ) (x : Interval) (hx : 0 < x.val) : endpoint b t x = c x hx t := by
      unfold endpoint; rw [dif_pos hx]
    rw [← he0 q 0, ← he0 p 1]
    constructor
    · apply closed_at_zero _ _ (hq h).1 (hp h).1
      intro x hx
      rw [hepos q 0 x hx,hepos p 1 x hx]; exact (hw x hx).1
    · apply closed_at_zero _ _ (hp h).2 (hq h).2
      intro x hx
      rw [hepos q 0 x hx,hepos p 1 x hx]; exact (hw x hx).2
  apply VolumeDescent.descend p q r (fun i => (hr i).le)
  · filter_upwards [self_mem_nhdsWithin] with h hh
    simpa only [difference,(flat_volumes q r _).1,(flat_volumes p r _).1] using (hboth h hh).1
  · filter_upwards [self_mem_nhdsWithin] with h hh
    simpa only [difference,(flat_volumes q r _).2,(flat_volumes p r _).2] using (hboth h hh).2

#print axioms positive_from_smooth
end RegularizedDescent
