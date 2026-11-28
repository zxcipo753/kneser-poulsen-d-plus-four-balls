import RegularizedGram
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.LinearAlgebra.AffineSpace.Independent

noncomputable section
open Set Matrix
open RegularizedGram
namespace RegularizedMotion

theorem col_affineIndependent {m : ℕ} (B : M m m)
    (hB : (B.transpose * B).PosDef) : AffineIndependent ℝ (colPoint B) := by
  have hd : B.det ≠ 0 := by
    have hp := hB.det_pos
    rw [Matrix.det_mul, Matrix.det_transpose] at hp
    exact fun h => by rw [h,mul_zero] at hp; exact (lt_irrefl _ hp)
  have hind := Matrix.linearIndependent_cols_of_det_ne_zero hd
  let e := (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm
  have hl := hind.map' e.toLinearMap (LinearMap.ker_eq_bot_of_injective e.injective)
  rw [affineIndependent_iff_linearIndependent_vsub ℝ (colPoint B) 0]
  apply (linearIndependent_equiv (finSuccAboveEquiv (0 : Fin (m+1)))).mp
  convert hl using 1
  funext i
  change colPoint B i.succ - colPoint B 0 = _
  simp [colPoint,e,Matrix.col]
  rfl

theorem col_smooth {m : ℕ} (R : ℝ → M m m)
    (hR : ∀ i j, ContDiffOn ℝ 1 (fun t => R t i j) (Icc 0 1))
    (i : Fin (m+1)) : ContDiffOn ℝ 1 (fun t => colPoint (R t) i) (Icc 0 1) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact contDiffOn_const
  · exact (contDiffOn_piLp 2).mpr (fun k => hR k j)

def penalty {m : ℕ} (i j : Fin (m+1)) : ℝ :=
  sqEntry (Matrix.diagonal (fun _ => (1:ℝ))) i j

theorem diagonal_penalty {m : ℕ} (i j : Fin (m+1)) (ε : ℝ) :
    sqEntry (Matrix.diagonal (fun _ => ε)) i j = ε * penalty i j := by
  have h (a b : Fin (m+1)) : entry (Matrix.diagonal fun _ => ε) a b =
      ε * entry (Matrix.diagonal fun _ => (1:ℝ)) a b := by
    refine Fin.cases ?_ (fun a => ?_) a
    · simp [entry]
    · refine Fin.cases ?_ (fun b => ?_) b
      · simp [entry]
      · by_cases hab : a=b <;> simp [entry,Matrix.diagonal_apply,hab]
  simp only [sqEntry,penalty,h]
  ring

/-- Pad labels only when constructing the square factor. The returned
motion has precisely the original labels in the requested ambient space. -/
theorem exists_smooth {d n D : ℕ} (hn : n ≤ D+1)
    (p q : Fin n → E d) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ → Fin n → E D,
      (∀ i, ContDiffOn ℝ 1 (fun t => c t i) (Icc 0 1)) ∧
      (∀ t ∈ Icc (0:ℝ) 1, AffineIndependent ℝ (c t)) ∧
      ∀ t ∈ Icc (0:ℝ) 1, ∀ i j,
      dist (c t i) (c t j)^2 = (1-t)*dist (p i) (p j)^2 + t*dist (q i) (q j)^2 +
        ε * penalty (i.castLE hn) (j.castLE hn) := by
  let pad (v : Fin n → E d) (i : Fin (D+1)) := if hi : i.val < n then v ⟨i.val,hi⟩ else 0
  have hpad (v : Fin n → E d) (i : Fin n) : pad v (i.castLE hn) = v i := by simp [pad,i.isLt]
  obtain ⟨R,hs,hi,hd⟩ := smooth_regularization (pad p) (pad q) hε
  refine ⟨fun t i => colPoint (R t) (i.castLE hn), fun i => col_smooth _ hs _, ?_, ?_⟩
  · intro t ht
    exact AffineIndependent.comp_embedding (Fin.castLEEmb hn) (col_affineIndependent _ (hi t ht))
  · intro t ht i j
    simpa only [hpad,diagonal_penalty] using hd t ht (i.castLE hn) (j.castLE hn)

#print axioms exists_smooth
end RegularizedMotion
