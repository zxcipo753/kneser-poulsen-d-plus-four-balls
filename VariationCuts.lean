import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-! Exact finite-displacement identities for a moving family of cuts,
prior to taking derivatives. -/
open Set MeasureTheory
noncomputable section

namespace KPVariation

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]

/-- The two half-space indicators differ by precisely the signed normal
strip. This is an identity for the ambient product Lebesgue integral. -/
theorem subgraph_difference (a b : X → ℝ) (ha : Measurable a) (hb : Measurable b)
    (f : X × ℝ → ℝ) (hf : Integrable f (μ.prod volume)) :
    (∫ p, ({p : X × ℝ | p.2 ≤ b p.1}.indicator f p -
            {p : X × ℝ | p.2 ≤ a p.1}.indicator f p) ∂(μ.prod volume)) =
      ∫ y, ∫ u in a y..b y, f (y,u) ∂volume ∂μ := by
  classical
  have hA : MeasurableSet {p : X × ℝ | p.2 ≤ a p.1} :=
    measurableSet_le measurable_snd (ha.comp measurable_fst)
  have hB : MeasurableSet {p : X × ℝ | p.2 ≤ b p.1} :=
    measurableSet_le measurable_snd (hb.comp measurable_fst)
  trans ∫ y, ∫ u, ({p : X × ℝ | p.2 ≤ b p.1}.indicator f (y,u) -
    {p : X × ℝ | p.2 ≤ a p.1}.indicator f (y,u)) ∂volume ∂μ
  · exact integral_prod _ ((hf.indicator hB).sub (hf.indicator hA))
  apply integral_congr_ae
  filter_upwards [hf.prod_right_ae] with y hy
  change (∫ u, ((Iic (b y)).indicator (fun w => f (y,w)) u -
        (Iic (a y)).indicator (fun w => f (y,w)) u)) = _
  rw [integral_sub (hy.indicator measurableSet_Iic) (hy.indicator measurableSet_Iic),
    integral_indicator measurableSet_Iic, integral_indicator measurableSet_Iic]
  exact intervalIntegral.integral_Iic_sub_Iic hy.integrableOn hy.integrableOn

/-- The contribution from changing each cut separately, with the previous
cuts already at their new positions and the later cuts at their old positions. -/
def cutContributions {ι : Type*} (a b : ι → ℝ) : List ι → ℝ → ℝ
  | [], _ => 0
  | i :: tail, previous =>
      previous * (b i - a i) * (tail.map a).prod +
        cutContributions a b tail (previous * b i)

theorem product_difference {ι : Type*} (a b : ι → ℝ) (indices : List ι) (previous : ℝ) :
    previous * ((indices.map b).prod - (indices.map a).prod) =
      cutContributions a b indices previous := by
  induction indices generalizing previous with
  | nil => simp [cutContributions]
  | cons i tail ih =>
    simp only [List.map_cons,List.prod_cons,cutContributions,← ih]
    ring

end KPVariation
