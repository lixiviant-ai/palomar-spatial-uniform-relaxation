module

public import SpatialRelaxation.MinuteExp
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

open Real
namespace SpatialRDAttractor.Cycle

theorem minute_frequency :
    0.000548 < (0.0000000005:ℝ) * (π / 0.003)^2 := by
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3.141592/0.003)
      (div_le_div_of_nonneg_right pi_gt_d6.le (by norm_num : (0:ℝ) ≤ 0.003)) 2)
    (by norm_num : (0:ℝ) ≤ 0.0000000005))
  norm_num

theorem minute_prefactor : (2:ℝ)^((0.002:ℝ)/0.005) < 1.32 := by
  by_contra! h
  have p := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1.32) h 5
  rw [← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    show ((0.002:ℝ)/0.005) * ((5:ℕ):ℝ) = ((2:ℕ):ℝ) by norm_num,rpow_natCast] at p
  norm_num at p

/-- A direct comparison of the two envelopes avoids differentiating
a spatial maximum and includes the time at which the estimate starts. -/
theorem jordan_envelope_anti {k t s : ℝ} (hk : 0 ≤ k) (ht : 0 ≤ t) (hs : t ≤ s) :
    (1+k*s)*exp (-k*s) ≤ (1+k*t)*exp (-k*t) := by
  have b : 1+k*s ≤ (1+k*t)*exp (k*(s-t)) := by
    have le := mul_le_mul_of_nonneg_left (add_one_le_exp (k*(s-t)))
      (by positivity : (0:ℝ) ≤ 1+k*t)
    refine le_trans ?_ le
    linarith only [mul_nonneg (mul_nonneg hk ht) (mul_nonneg hk (sub_nonneg.mpr hs))]
  refine (mul_le_mul_of_nonneg_right b (exp_pos _).le).trans_eq ?_
  rw [mul_assoc,← exp_add,show k*(s-t)+ -k*s = -k*t by ring]

theorem minute_decay {s : ℝ} (hs : 3090 ≤ s) :
    0.5 * (2:ℝ)^((0.002:ℝ)/0.005) * exp (-0.002*s) < 0.00982 ∧
    0.5 * (2:ℝ)^((0.002:ℝ)/0.005) * (1+0.002*s) * exp (-0.002*s) < 0.00982 ∧
    exp (-0.005*s) < 0.0000002 := by
  have sp : 0 ≤ s := le_trans (by norm_num) hs
  have e := jordan_envelope_anti (by norm_num : (0:ℝ) ≤ 0.002) (by norm_num) hs
  rw [show -(0.002:ℝ)*3090 = -6.18 by norm_num] at e
  have h := e.trans (mul_le_mul_of_nonneg_left exp_rate_3090.2 (by norm_num))
  have b := mul_le_mul (mul_le_mul_of_nonneg_left minute_prefactor.le
    (by norm_num : (0:ℝ) ≤ 0.5)) h (by positivity) (by norm_num)
  rw [← mul_assoc] at b
  have small := b.trans_lt (by norm_num : (0.5:ℝ)*1.32*((1+0.002*3090)*0.00207042786) < 0.00982)
  refine ⟨lt_of_le_of_lt ?_ small,small,?_⟩
  · exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_right (by positivity))) (exp_pos _).le
  exact (exp_le_exp.mpr (show -0.005*s ≤ -15.45 by linarith)).trans_lt
    (exp_growth_3090.2.trans_lt (by norm_num))

end SpatialRDAttractor.Cycle

