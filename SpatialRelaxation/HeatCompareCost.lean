module

public import SpatialRelaxation.HeatCompareDefs
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-! A twice continuously differentiable one-sided energy with quadratic growth. -/

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace SpatialRDAttractor.Cycle

namespace Comparison

noncomputable def cost (x : ℝ) : ℝ := (max x 0)^3 / (1+max x 0)
noncomputable def slopeCost (x : ℝ) : ℝ := (max x 0)^2 * (3+2*max x 0) / (1+max x 0)^2
noncomputable def weight (x : ℝ) : ℝ :=
  2*max x 0*((max x 0)^2+3*max x 0+3)/(1+max x 0)^3

theorem cost_nn (x : ℝ) : 0 ≤ cost x := by unfold cost; positivity
theorem slope_nn (x : ℝ) : 0 ≤ slopeCost x := by unfold slopeCost; positivity
theorem weight_nn (x : ℝ) : 0 ≤ weight x := by unfold weight; positivity

theorem cost_pos {x : ℝ} (hx : 0 < x) : 0 < cost x := by unfold cost; positivity

theorem cost_sq (x : ℝ) : cost x ≤ (max x 0)^2 := by
  rw [cost,div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (max x 0)]

theorem cost_estimate {x y K : ℝ} (hk : 0 ≤ K) (h : 0 < x → y ≤ K*x) :
    slopeCost x * y ≤ 3*K*cost x := by
  by_cases hx : 0 < x
  · refine (mul_le_mul_of_nonneg_left (h hx) (slope_nn _)).trans ?_
    simp only [slopeCost,cost,max_eq_left hx.le]
    field_simp
    linarith [mul_nonneg hk hx.le]
  simp [slopeCost,cost,max_eq_right (le_of_not_gt hx)]

private theorem zero_deriv {g a : ℝ → ℝ} (h : ∀ x, g x = x * a x)
    (c : ContinuousAt a 0) (e : a 0 = 0) : HasDerivAt g 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have l : Tendsto a (𝓝[≠] 0) (𝓝 0) := by
    simpa only [e] using (show Tendsto a (𝓝[≠] 0) (𝓝 (a 0)) from c.continuousWithinAt)
  refine l.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have n : x ≠ 0 := hx
  rw [slope_def_field,h,h,zero_mul,sub_zero,sub_zero,mul_div_cancel_left₀ _ n]

theorem cost_deriv (x : ℝ) : HasDerivAt cost (slopeCost x) x := by
  rcases lt_trichotomy x 0 with h|rfl|h
  · have e : cost =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
      filter_upwards [gt_mem_nhds h] with y hy
      simp [cost,max_eq_right hy.le]
    rw [show slopeCost x = 0 by simp [slopeCost,max_eq_right h.le]]
    exact (hasDerivAt_const _ _).congr_of_eventuallyEq e
  · rw [show slopeCost 0 = 0 by norm_num [slopeCost]]
    refine zero_deriv (a := fun x => (max x 0)^2/(1+max x 0)) ?_ ?_ (by norm_num)
    · intro y
      rcases le_total y 0 with h|h
      · simp [cost,max_eq_right h]
      simp only [cost,max_eq_left h]
      ring
    exact (show Continuous (fun x : ℝ => (max x 0)^2/(1+max x 0)) by
      fun_prop (disch := intro x; positivity)).continuousAt
  have e : cost =ᶠ[𝓝 x] fun y => y^3/(1+y) := by
    filter_upwards [lt_mem_nhds h] with y hy
    simp [cost,max_eq_left hy.le]
  apply HasDerivAt.congr_of_eventuallyEq _ e
  have d := hasDerivAt_id' x
  convert ((d.fun_pow 3).fun_div (d.const_add 1) (by positivity)) using 1
  simp [slopeCost,max_eq_left h.le]
  ring

theorem slope_deriv (x : ℝ) : HasDerivAt slopeCost (weight x) x := by
  rcases lt_trichotomy x 0 with h|rfl|h
  · have e : slopeCost =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
      filter_upwards [gt_mem_nhds h] with y hy
      simp [slopeCost,max_eq_right hy.le]
    rw [show weight x = 0 by simp [weight,max_eq_right h.le]]
    exact (hasDerivAt_const _ _).congr_of_eventuallyEq e
  · rw [show weight 0 = 0 by norm_num [weight]]
    refine zero_deriv (a := fun x => max x 0*(3+2*max x 0)/(1+max x 0)^2) ?_ ?_ (by norm_num)
    · intro y
      rcases le_total y 0 with h|h
      · simp [slopeCost,max_eq_right h]
      simp only [slopeCost,max_eq_left h]
      ring
    exact (show Continuous (fun x : ℝ => max x 0*(3+2*max x 0)/(1+max x 0)^2) by
      fun_prop (disch := intro x; positivity)).continuousAt
  have e : slopeCost =ᶠ[𝓝 x] fun y => y^2*(3+2*y)/(1+y)^2 := by
    filter_upwards [lt_mem_nhds h] with y hy
    simp [slopeCost,max_eq_left hy.le]
  apply HasDerivAt.congr_of_eventuallyEq _ e
  have d := hasDerivAt_id' x
  convert (((d.fun_pow 2).fun_mul ((d.const_mul 2).const_add 3)).fun_div
    ((d.const_add 1).fun_pow 2) (by positivity)) using 1
  simp [weight,max_eq_left h.le]
  field_simp
  ring

theorem continuous_cost : Continuous cost :=
  continuous_iff_continuousAt.mpr fun x => (cost_deriv x).continuousAt

theorem continuous_slope : Continuous slopeCost :=
  continuous_iff_continuousAt.mpr fun x => (slope_deriv x).continuousAt

theorem continuous_weight : Continuous weight := by
  unfold weight
  fun_prop (disch := intro x; positivity)

end Comparison
end SpatialRDAttractor.Cycle

