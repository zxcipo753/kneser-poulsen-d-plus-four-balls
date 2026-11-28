import BallVolumeContinuity
import RigidConfigurations
/-! Outside a rank chart the centres may have been chosen independently at each
time. Continuous pairwise distances alone still imply continuous volumes. -/
noncomputable section
open Set Metric MeasureTheory Topology
namespace DistanceVolumeContinuity
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
variable {ι : Type*} [Fintype ι] [Nonempty ι]

private def distances {κ : Type*} [Fintype κ] (p : ι → EuclideanSpace ℝ κ) (i j : ι) := dist (p i) (p j)
private theorem data_cont {κ : Type*} [Fintype κ] : Continuous (distances (ι := ι) (κ := κ)) :=
  continuous_pi (fun i => continuous_pi (fun j => (continuous_apply i).dist (continuous_apply j)))

private theorem descend {X K Z Y : Type*} [TopologicalSpace X] [TopologicalSpace K]
    [CompactSpace K] [TopologicalSpace Z] [T2Space Z] [TopologicalSpace Y]
    (D : K → Z) (hD : Continuous D) (F : K → Y) (hF : Continuous F)
    (hfiber : ∀ u v, D u = D v → F u = F v)
    (u : X → K) (hu : Continuous (D ∘ u)) : Continuous (F ∘ u) := by
  let π : K → range D := fun k => ⟨D k,k,rfl⟩
  have hπ : IsQuotientMap π := IsQuotientMap.of_surjective_continuous
    (fun ⟨z,k,hk⟩ => ⟨k,Subtype.ext hk⟩) (hD.subtype_mk _)
  let G : range D → Y := fun z => F (Classical.choose z.prop)
  have hG (k : K) : G (π k) = F k := hfiber _ _ (Classical.choose_spec (π k).prop)
  have hc : Continuous G := hπ.continuous_iff.mpr (by simpa only [Function.comp_def,hG] using hF)
  have hu' : Continuous (π ∘ u) := hu.subtype_mk _
  simpa only [Function.comp_def,hG] using hc.comp hu'

/-- A compact parameter space, e.g. a closed time interval, removes even the
need for an assumed uniform bound on the diameter of the configurations. -/
theorem volumes_along_distances_fintype {κ : Type*} [Fintype κ] [Nonempty κ] {X : Type*}
    [TopologicalSpace X] [CompactSpace X]
    (p : X → ι → EuclideanSpace ℝ κ) (r : ι → ℝ) (h : ∀ i j, Continuous fun x => dist (p x i) (p x j)) :
    Continuous (fun x => volume (⋃ i, closedBall (p x i) (r i))) ∧
    Continuous (fun x => volume (⋂ i, closedBall (p x i) (r i))) := by
  classical
  let H (x : X) : ℝ := ∑ i : ι, dist (p x i) (p x (Classical.arbitrary ι))
  have hH : Continuous H := continuous_finset_sum _ (fun i _ => h i (Classical.arbitrary ι))
  obtain ⟨R,hR⟩ := isCompact_univ.bddAbove_image hH.continuousOn
  let K := univ.pi (fun _ : ι => closedBall (0 : EuclideanSpace ℝ κ) R)
  letI : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_univ_pi (fun _ => isCompact_closedBall _ _))
  let anchor (x : X) : K := ⟨fun i => p x i-p x (Classical.arbitrary ι),by
    intro i _
    have hi : dist (p x i) (p x (Classical.arbitrary ι)) ≤ H x := Finset.single_le_sum (fun _ _ => dist_nonneg) (Finset.mem_univ i)
    simpa only [mem_closedBall,dist_zero_right,←dist_eq_norm] using hi.trans (hR ⟨x,trivial,rfl⟩)⟩
  let D := fun a : K => distances a.val
  have hd (x : X) (i j : ι) : D (anchor x) i j = dist (p x i) (p x j) := by
    simp [D,anchor,distances]
  have hD : Continuous D := data_cont.comp continuous_subtype_val
  have ha : Continuous (D ∘ anchor) := continuous_pi (fun i => continuous_pi
    (fun j => by simpa only [Function.comp_def,hd] using h i j))
  let F := fun a : K => (volume (⋃ i, closedBall (a.val i) (r i)),volume (⋂ i, closedBall (a.val i) (r i)))
  have hF : Continuous F := ((BallVolumeContinuity.union_volume_continuous r).comp
    continuous_subtype_val).prodMk ((BallVolumeContinuity.inter_volume_continuous r).comp continuous_subtype_val)
  have hfiber (u v : K) (hh : D u = D v) : F u = F v := by
    obtain ⟨hu,hi⟩ := SevenBallRigid.distance_volumes u.val v.val r (Classical.arbitrary ι)
      (fun i j => congrFun (congrFun hh i) j)
    exact Prod.ext hu hi
  have hc := descend D hD F hF hfiber anchor ha
  have equ (x : X) : F (anchor x) = (volume (⋃ i, closedBall (p x i) (r i)),
      volume (⋂ i, closedBall (p x i) (r i))) := by
    obtain ⟨hu,hi⟩ := SevenBallRigid.distance_volumes (anchor x).val (p x) r (Classical.arbitrary ι) (hd x)
    exact Prod.ext hu hi
  simp only [Function.comp_def,equ] at hc
  exact ⟨hc.fst,hc.snd⟩

#print axioms volumes_along_distances_fintype
end DistanceVolumeContinuity
