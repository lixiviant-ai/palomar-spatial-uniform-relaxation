module

public import SpatialRelaxation.Entropy
public import Mathlib.Analysis.Calculus.LHopital
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

open Real Filter Topology

namespace SpatialRDAttractor.Cycle

private noncomputable def factor (x : ℝ) :=
  if x = 1 then 1 else rel 1 x / ((x-1)^2/2)

private theorem factor_one : ContinuousAt factor 1 := by
  have l : Tendsto (fun x => log x / (x-1)) (𝓝[≠] (1:ℝ)) (𝓝 1) := by
    have h := (hasDerivAt_log one_ne_zero).tendsto_slope
    rw [inv_one] at h
    exact h.congr fun x => by simp [slope_def_field]
  have d : ∀ᶠ x in 𝓝[≠] (1:ℝ), HasDerivAt (rel 1) (log x) x := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)] with x hx
    have ne : x ≠ 0 := ne_of_gt hx
    have t := (((hasDerivAt_id' x).mul (hasDerivAt_log ne)).sub (hasDerivAt_id' x)).add_const 1
    rw [show rel 1 = fun x => x * log x - x + 1 by funext y; simp [rel]]
    simp only [one_mul,mul_inv_cancel₀ ne,add_sub_cancel_right] at t
    exact t
  have b (x : ℝ) : HasDerivAt (fun x : ℝ => (x-1)^2/2) (x-1) x := by
    convert! (((hasDerivAt_id' x).sub_const 1).pow 2).div_const 2 using 1
    ring
  have a : Tendsto (rel 1) (𝓝[≠] 1) (𝓝 0) := by
    have c : ContinuousAt (rel 1) 1 := by unfold rel; fun_prop (disch := norm_num)
    simpa [rel] using c.continuousWithinAt (s := {1}ᶜ) |>.tendsto
  have e : Tendsto (fun x : ℝ => (x-1)^2/2) (𝓝[≠] 1) (𝓝 0) := by
    simpa using (b 1).continuousAt.continuousWithinAt (s := {1}ᶜ) |>.tendsto
  have h := HasDerivAt.lhopital_zero_nhdsNE (g' := fun x => x-1) d (Eventually.of_forall b)
    (by filter_upwards [self_mem_nhdsWithin] with x hx; exact sub_ne_zero.mpr hx) a e l
  rw [continuousAt_iff_punctured_nhds,show factor 1 = 1 by simp [factor]]
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (ite_eq_right (show x ≠ 1 from hx)).symm

/-- The quadratic expansion applies even when the deviation vanishes
along a subsequence or identically. -/
theorem rel_scaled {x r : ℝ → ℝ} {b : ℝ} (hr : Tendsto r atTop (𝓝 0))
    (nr : ∀ᶠ t in atTop, r t ≠ 0)
    (h : Tendsto (fun t => (x t - 1)/r t) atTop (𝓝 b)) :
    Tendsto (fun t => rel 1 (x t) / (r t ^ 2 / 2)) atTop (𝓝 (b^2)) := by
  have l : Tendsto x atTop (𝓝 1) := by
    have e := (h.mul hr).add_const 1
    rw [mul_zero,zero_add] at e
    refine e.congr' ?_
    filter_upwards [nr] with t nt
    rw [div_mul_cancel₀ _ nt,sub_add_cancel]
  have c : Tendsto (fun t => factor (x t)) atTop (𝓝 1) := by
    simpa only [Function.comp_def,show factor 1 = 1 from ite_eq_left rfl] using factor_one.tendsto.comp l
  have u := c.mul (h.pow 2)
  rw [one_mul] at u
  refine u.congr' ?_
  filter_upwards [nr] with t nt
  by_cases m : x t = 1
  · simp [m,rel]
  rw [factor,ite_eq_right m]
  have nz := sub_ne_zero.mpr m
  field_simp

end SpatialRDAttractor.Cycle
