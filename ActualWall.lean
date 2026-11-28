import WallTheorem
import Mathlib.Data.Fintype.EquivFin

noncomputable section
open Set MeasureTheory
open WallSlicing
namespace ActualWall

theorem full_wall_convex {m n : ℕ} (hm : 3 ≤ m) (hn : n ≤ m+1)
    (p : Fin n → E (m+1)) (r : Fin n → ℝ) (i j : Fin n) (hij : j ≠ i) (hp : p j ≠ p i)
    (R : E (m+1) ≃ₗᵢ[ℝ] E (m+1))
    (hR : R (p j - p i) = EuclideanSpace.single 0 ‖p j - p i‖) (far : Bool) :
    ConvexOn ℝ univ (fun s => volume.real (cutSlice (p i) (r i) p r R (intercept (p i) (p j) (r i) (r j)) far s)) := by
  classical
  let rest := ((Finset.univ : Finset (Fin n)).erase i).erase j
  have hc : rest.card = n-2 := by
    rw [show rest = ((Finset.univ : Finset (Fin n)).erase i).erase j from rfl,
      Finset.card_erase_of_mem (by simp [hij]),Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ,Fintype.card_fin]
    omega
  let e := (Fintype.equivFinOfCardEq (show Fintype.card (↥rest) = n-2 by simpa using hc)).symm
  let k := fun l : Fin (n-2) => (e l).val
  let H := intercept (p i) (p j) (r i) (r j)
  have tie (z : E m) : PowerCells.power (p j) (r j) (chart (p i) R H z) =
      PowerCells.power (p i) (r i) (chart (p i) R H z) := by
    have h : chart (p i) R H z ∈ range (chart (p i) R H) := ⟨z,rfl⟩
    rwa [range_chart (p i) (p j) _ _ hp R hR] at h
  have red (s : ℝ) : cutSlice (p i) (r i) p r R H far s =
      cutSlice (p i) (r i) (p ∘ k) (r ∘ k) R H far s := by
    ext z
    apply and_congr_right
    intro _
    constructor
    · exact fun h l => h (k l)
    · intro h u
      by_cases ha : u=i
      · subst u; cases far <;> simp
      by_cases hb : u=j
      · subst u; cases far <;> simp [tie]
      have hmemb : u ∈ rest := by simp [rest, ha, hb]
      have he : k (e.symm ⟨u,hmemb⟩) = u := by simp [k]
      simpa only [Function.comp_apply, he] using h (e.symm ⟨u, hmemb⟩)
  simp_rw [show intercept (p i) (p j) (r i) (r j) = H from rfl, red]
  exact power_wall_convex hm (by omega) _ _ _ _ _ _ _

#print axioms full_wall_convex
end ActualWall
