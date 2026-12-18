module

public import SpatialRelaxation.HeatSeries
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

open Real

namespace SpatialRDAttractor.Cycle

/-- The convolution with an exponential, including coincident decay rates. -/
theorem convTerm_integral (l g t : ℝ) (n : ℕ) :
    (∫ s in (0:ℝ)..t, exp (-g*(t-s)) * heatTerm l s n) = convTerm l g t n := by
  have eq (s : ℝ) : exp (-g*(t-s)) * heatTerm l s n =
      exp (-g*t) * exp ((g-l*(n:ℝ)^2)*s) := by
    unfold heatTerm
    rw [← exp_add,← exp_add]
    congr 1
    ring
  simp_rw [eq]
  unfold convTerm
  split
  · rename_i h
    rw [h]
    simp [mul_comm]
  rename_i h
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left exp (sub_ne_zero.mpr h),
    integral_exp,smul_eq_mul,mul_zero,exp_zero,← mul_assoc,mul_comm _ (_⁻¹),
    mul_assoc,mul_sub,mul_one,← exp_add]
  rw [show -g*t+(g-l*(n:ℝ)^2)*t = -l*(n:ℝ)^2*t by ring,heatTerm,div_eq_mul_inv,mul_comm]

end SpatialRDAttractor.Cycle
