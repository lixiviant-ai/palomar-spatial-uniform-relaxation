module

public import SpatialRelaxation.SobolevDefs
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Tactic.Linarith

/-! Testing strong Sobolev approximations against bounded multipliers. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)}

/-- Normalized Lebesgue volume on a bounded nonempty open domain. -/
theorem domainProbability (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty) :
    IsProbabilityMeasure (domainMeasure U) := by
  constructor
  simp only [domainMeasure,Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul]
  exact ENNReal.inv_mul_cancel (op.measure_pos volume ne).ne' bd.measure_lt_top.ne

theorem domainSupport (op : IsOpen U) : ∀ᵐ x ∂domainMeasure U, x ∈ U := by
  rw [ae_iff]
  simp only [domainMeasure,Measure.smul_apply,smul_eq_mul]
  exact mul_eq_zero_of_right _ (ae_iff.mp (ae_restrict_mem op.measurableSet))

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem boundedFactor {a : X → ℝ} {b : ℕ → X → ℝ} {c : X → ℝ} {C : ℝ}
    (ia : Integrable a μ) (mb : ∀ j, AEStronglyMeasurable (b j) μ)
    (ub : ∀ j x, |b j x| ≤ C)
    (lim : ∀ᵐ x ∂μ, Tendsto (fun j => b j x) atTop (𝓝 (c x))) :
    Tendsto (fun j => ∫ x, b j x * a x ∂μ) atTop (𝓝 (∫ x, c x * a x ∂μ)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun x => C * |a x|)
  · exact Eventually.of_forall fun j => (mb j).mul ia.aestronglyMeasurable
  · refine Eventually.of_forall fun j => Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (ub j x) (abs_nonneg _)
  · exact ia.abs.const_mul C
  exact lim.mono fun x hx => hx.mul_const (a x)

/-- A varying bounded multiplier can be paired with a strongly L¹-convergent
gradient. Only almost-everywhere convergence is required of the multiplier. -/
theorem varyingFactor {a : X → ℝ} {v b : ℕ → X → ℝ} {c : X → ℝ} {C : ℝ}
    (ia : Integrable a μ) (iv : ∀ j, Integrable (v j) μ)
    (dist : Tendsto (fun j => ∫ x, |v j x - a x| ∂μ) atTop (𝓝 0))
    (mb : ∀ j, AEStronglyMeasurable (b j) μ)
    (ub : ∀ j x, |b j x| ≤ C)
    (lim : ∀ᵐ x ∂μ, Tendsto (fun j => b j x) atTop (𝓝 (c x))) :
    Tendsto (fun j => ∫ x, b j x * v j x ∂μ) atTop (𝓝 (∫ x, c x * a x ∂μ)) := by
  have mult (j : ℕ) {g : X → ℝ} (ig : Integrable g μ) :
      Integrable (fun x => b j x * g x) μ := by
    refine (ig.abs.const_mul C).mono' ((mb j).mul ig.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (ub j x) (abs_nonneg _)
  have err : Tendsto (fun j => ∫ x, b j x * (v j x - a x) ∂μ) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have t := dist.const_mul C
    rw [mul_zero] at t
    refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) t
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    apply integral_mono (mult j ((iv j).sub ia)).norm (((iv j).sub ia).abs.const_mul C)
    intro x
    simp only [Pi.sub_apply,Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_right (ub j x) (abs_nonneg _)
  have h := err.add (boundedFactor ia mb ub lim)
  rw [zero_add] at h
  apply h.congr'
  refine Eventually.of_forall fun j => ?_
  dsimp only
  simp_rw [mul_sub]
  rw [integral_sub (mult j (iv j)) (mult j ia), sub_add_cancel]

end SpatialRDAttractor.Entry
