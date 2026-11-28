import VariationFace
import WallPower

/-! First variation of one face of a finite ball-clipped polyhedron directly
in Euclidean space. Only smooth normals, offsets, and transverse other faces
are assumed. -/
noncomputable section
open Set Filter MeasureTheory Topology Metric
open scoped RealInnerProductSpace
open WallSlicing
namespace KPVariation

variable {m : ℕ} {ι : Type*} [Fintype ι]

def cut (f : WallSlicing.E (m+1)) (H : ℝ) : Set (WallSlicing.E (m+1)) := {x | ⟪f,x⟫ ≤ H}

def body (R : ℝ) (n : ι → WallSlicing.E (m+1)) (b : ι → ℝ) : Set (WallSlicing.E (m+1)) :=
  {x | ‖x‖^2 ≤ R^2 ∧ ∀ i, ⟪n i,x⟫ ≤ b i}

private def tailCLM (m : ℕ) : WallSlicing.E (m+1) →L[ℝ] WallSlicing.E m :=
  (show WallSlicing.E (m+1) →ₗ[ℝ] WallSlicing.E m from
    { toFun := tail
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).toContinuousLinearMap

private theorem coords_inner (O : WallSlicing.E (m+1) ≃ₗᵢ[ℝ] WallSlicing.E (m+1))
    (v x : WallSlicing.E (m+1)) :
    ⟪v,x⟫ = (O v) 0 * (O x) 0 + ⟪tail (O v),tail (O x)⟫ := by
  rw [← O.inner_map_map, inner_head_tail]

private theorem switch_volume_identity (O : WallSlicing.E (m+1) ≃ₗᵢ[ℝ] WallSlicing.E (m+1))
    (R : ℝ) (f : WallSlicing.E (m+1)) (H : ℝ) (n : ι → WallSlicing.E (m+1)) (b : ι → ℝ) :
    volume.real (cut f H ∩ body R n b) = (volume.prod volume).real
      (halfCut (tail (O f)) ((O f) 0) H ∩ clipped R (fun i => tail (O (n i)))
        (fun i => O (n i) 0) b) := by
  let Q := fun x : WallSlicing.E (m+1) => (tail (O x), (O x) 0)
  have hQ : MeasurePreserving Q volume (volume.prod volume) :=
    Measure.measurePreserving_swap.comp ((split_preserving m).comp O.measurePreserving)
  have hh : Q ⁻¹' (halfCut (tail (O f)) ((O f) 0) H ∩ clipped R (fun i => tail (O (n i)))
        (fun i => O (n i) 0) b) = cut f H ∩ body R n b := by
    ext x
    have hnorm := norm_sq_head_tail (O x)
    rw [O.norm_map] at hnorm
    simp only [Q,mem_preimage,mem_inter_iff,cut,body,halfCut,clipped,mem_setOf_eq,
      coords_inner O,hnorm, add_comm (‖tail (O x)‖^2),add_comm (⟪_,tail (O x)⟫ : ℝ)]
  have hm : MeasurableSet (halfCut (tail (O f)) ((O f) 0) H) :=
    (isClosed_le (continuous_const.inner continuous_fst |>.add (continuous_const.mul continuous_snd))
      continuous_const).measurableSet
  rw [measureReal_def,← hh, hQ.measure_preimage (hm.inter (clipped_measurable ..)).nullMeasurableSet]
  rfl

/-- Euclidean derivative of a single-face switch in a genuine polyhedral
cell, using the physical outward normal speed on its clipped central face. -/
theorem euclidean_face_switch [Nonempty (Fin m)] {R t₀ H' : ℝ}
    {f : ℝ → WallSlicing.E (m+1)} {f' : WallSlicing.E (m+1)} {H : ℝ → ℝ}
    (n : ι → ℝ → WallSlicing.E (m+1)) (b : ι → ℝ → ℝ)
    (O : WallSlicing.E (m+1) ≃ₗᵢ[ℝ] WallSlicing.E (m+1))
    (hf : HasDerivAt f f' t₀) (hH : HasDerivAt H H' t₀)
    (hu : ∀ᶠ t in 𝓝 t₀, ‖f t‖=1)
    (hO : O (f t₀) = EuclideanSpace.single 0 1)
    (hn : ∀ i, ContinuousAt (n i) t₀) (hb : ∀ i, ContinuousAt (b i) t₀)
    (htrans : ∀ i, tail (O (n i t₀)) ≠ 0) :
    let B := fun t => body R (fun i => n i t) (fun i => b i t)
    let P := fun y => O.symm (joinCoords (H t₀) y)
    HasDerivAt (fun t => volume.real (cut (f t) (H t) ∩ B t) -
      volume.real (cut (f t₀) (H t₀) ∩ B t))
      (∫ y, (H'-⟪f',P y⟫) * (B t₀).indicator (1 : WallSlicing.E (m+1) → ℝ) (P y)) t₀ := by
  let T := tailCLM m
  let L : WallSlicing.E (m+1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have ho := O.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t₀ hf
  have h0 : (O f') 0 = 0 := by
    have hp := normal_velocity_orthogonal hf hu
    rw [← O.inner_map_map,hO,EuclideanSpace.inner_single_right] at hp
    simpa using hp
  have ht : tail (O (f t₀)) = 0 := by
    rw [hO]; ext i; change EuclideanSpace.single 0 (1:ℝ) i.succ = 0
    simp [EuclideanSpace.single_apply]
  have hh : O (f t₀) 0 = 1 := by simp [hO,EuclideanSpace.single_apply]
  have htail : HasDerivAt (fun t => tail (O (f t))) (tail (O f')) t₀ :=
    T.hasFDerivAt.comp_hasDerivAt t₀ ho
  have hhead : HasDerivAt (fun t => O (f t) 0) 0 t₀ := by
    rw [← h0]
    exact L.hasFDerivAt.comp_hasDerivAt t₀ ho
  have hv := rotating_face_volume_switch (R := R) (fun i t => tail (O (n i t)))
    (fun i t => (O (n i t)) 0) b htail hhead hH ht hh
    (fun i => T.continuous.continuousAt.comp (O.continuous.continuousAt.comp (hn i)))
    (fun i => L.continuous.continuousAt.comp (O.continuous.continuousAt.comp (hn i))) hb htrans
  let C := fun t => clipped R (fun i => tail (O (n i t))) (fun i => (O (n i t)) 0) (fun i => b i t)
  let B := fun t => body R (fun i => n i t) (fun i => b i t)
  let P := fun y => O.symm (joinCoords (H t₀) y)
  have hBC y : (y,H t₀) ∈ C t₀ ↔ P y ∈ B t₀ := by
    have hz : O (P y) = joinCoords (H t₀) y := O.apply_symm_apply _
    have hnorm := norm_sq_head_tail (O (P y))
    rw [O.norm_map,hz,head_join,tail_join] at hnorm
    simp only [C,B,body,clipped,mem_setOf_eq,coords_inner O,hz,head_join,tail_join,hnorm]
    constructor <;> rintro ⟨hh,hall⟩ <;>
      exact ⟨by linarith, fun i => by linarith [hall i]⟩
  have hw y : ⟪f',P y⟫ = ⟪tail (O f'),y⟫ := by
    rw [coords_inner O, O.apply_symm_apply, h0,zero_mul,zero_add, tail_join]
  have hi : (∫ y, (H'-⟪f',P y⟫) * (B t₀).indicator (1 : WallSlicing.E (m+1) → ℝ) (P y)) =
    ∫ y, (H'-⟪tail (O f'),y⟫) * (C t₀).indicator (1 : WallSlicing.E m × ℝ → ℝ) (y,H t₀) := by
    apply integral_congr_ae
    apply ae_of_all
    intro y
    dsimp only
    rw [hw]
    by_cases h : P y ∈ B t₀
    · rw [indicator_of_mem h,indicator_of_mem ((hBC y).mpr h)]; rfl
    · rw [indicator_of_not_mem h,indicator_of_not_mem (fun hx => h ((hBC y).mp hx))]
  change HasDerivAt _ (∫ y, (H'-⟪f',P y⟫) * (B t₀).indicator (1 : WallSlicing.E (m+1) → ℝ) (P y)) t₀
  rw [hi]
  apply hv.congr_of_eventuallyEq
  apply Eventually.of_forall
  intro t
  simp only [switch_volume_identity O]

#print axioms euclidean_face_switch
end KPVariation
