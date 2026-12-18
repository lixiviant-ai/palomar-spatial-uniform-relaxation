module

public import SpatialRelaxation.CapValue
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! Start limit for arbitrary positive real caps, adapted from the Apache-2.0
companion Spatial.Part08. -/

@[expose] public section

open MeasureTheory Filter Topology Real

namespace SpatialRDAttractor.Entry

variable {X : Type*} [MeasurableSpace X]

/-- Only the weighted region must have positive height. The correction
vanishes with the inverse logarithmic normalization. -/
theorem cap_integral_limit (μ : Measure X) (H χ : X → ℝ) (U : ℝ)
    (mh : Measurable H) (ic : Integrable χ μ)
    (pos : ∀ᵐ x ∂μ, χ x ≠ 0 → 0 < H x ∧ H x ≤ 1) :
    Tendsto (fun δ => (∫ x, χ x * capValue δ (H x) ∂μ) - U / (1 + |log δ|))
      (𝓝[>] 0) (𝓝 (∫ x, χ x ∂μ)) := by
  have main : Tendsto (fun δ => ∫ x, χ x * capValue δ (H x) ∂μ) (𝓝[>] 0)
      (𝓝 (∫ x, χ x ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖χ x‖ * 5)
      ?_ ?_ (ic.norm.mul_const 5) ?_
    · refine Eventually.of_forall fun δ => ic.aestronglyMeasurable.mul ?_
      have m : Measurable (fun x => capValue δ (H x)) := by
        unfold capValue
        fun_prop
      exact m.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with δ hd hu
      filter_upwards [pos] with x hx
      by_cases hχ : χ x = 0
      · simp [hχ]
      rw [norm_mul, Real.norm_eq_abs (capValue _ _)]
      exact mul_le_mul_of_nonneg_left
        (capValue_bound hd (le_of_lt hu) (hx hχ).1.le (hx hχ).2) (norm_nonneg _)
    · filter_upwards [pos] with x hx
      by_cases hχ : χ x = 0
      · simp [hχ]
      simpa only [mul_one] using (capValue_limit (hx hχ).1).const_mul (χ x)
  simpa only [sub_zero] using main.sub ((tendsto_const_nhds (x := U)).div_atTop cap_normalizer_top)

end SpatialRDAttractor.Entry
