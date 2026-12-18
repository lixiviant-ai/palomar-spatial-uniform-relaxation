module

public import SpatialRelaxation.MinuteExp

@[expose] public section

open Real Set
namespace SpatialRDAttractor.Cycle

theorem minute_heat_power (n : ℕ) :
    exp (-0.000548 * (n:ℝ) * 3450) ≤ (0.15098119295:ℝ)^n := by
  have e := pow_le_pow_left₀ (exp_pos _).le exp_heat_3450.2 n
  rwa [← exp_nat_mul,show (n:ℝ)*(-1.8906) = -0.000548*(n:ℝ)*3450 by ring] at e

theorem minute_heat_mode (n : ℕ) :
    heatTerm 0.000548 3450 n ≤ (0.15098119295:ℝ)^(n^2) := by
  have e := minute_heat_power (n^2)
  rw [show (↑(n^2 : ℕ) : ℝ) = (n:ℝ)^2 by norm_cast] at e
  exact e

theorem minute_growth :
    exp (-0.005 * 3450) ∈ Icc (0.00000003224186737:ℝ) 0.00000003224186738 := by
  rw [show -(0.005:ℝ) * 3450 = -17.25 by norm_num]
  exact exp_growth_3450

/-- The third rate is still below γ. From the fourth rate onwards the
divisor is negative, so dropping the heat term gives an upper bound. -/
private noncomputable def convMajor (n : ℕ) :=
  if n ≤ 3 then
    ((0.15098119295:ℝ)^(n^2) - 0.00000003224186737) / (0.005 - 0.000548*(n:ℝ)^2)
  else
    (0.00000003224186738:ℝ) / (0.000548*(n:ℝ)^2 - 0.005)

private theorem minute_conv_mode (n : ℕ) :
    convTerm 0.000548 0.005 3450 n ≤ convMajor n := by
  unfold convTerm convMajor
  by_cases h : n ≤ 3
  · have b : (n:ℝ) ≤ 3 := by exact_mod_cast h
    have g : 0.000548*(n:ℝ)^2 < 0.005 := by
      have p := pow_le_pow_left₀ (Nat.cast_nonneg n) b 2
      linarith only [p]
    rw [ite_eq_right g.ne',ite_eq_left h]
    exact div_le_div_of_nonneg_right (sub_le_sub (minute_heat_mode n) minute_growth.1)
      (sub_nonneg.mpr g.le)
  have b : (4:ℝ) ≤ n := by exact_mod_cast (show 4 ≤ n by omega)
  have g : 0.005 < 0.000548*(n:ℝ)^2 := by
    have p := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) b 2
    linarith only [p]
  rw [ite_eq_right g.ne,ite_eq_right h,← neg_div_neg_eq,neg_sub,neg_sub]
  exact div_le_div_of_nonneg_right
    ((sub_le_self _ (heatTerm_pos _ _ _).le).trans minute_growth.2) (sub_nonneg.mpr g.le)

set_option maxHeartbeats 1200000 in
theorem minute_eight_heat :
    (∑ n ∈ Finset.range 8, heatTerm 0.000548 3450 (n+1)) < 0.151500861 := by
  refine (Finset.sum_le_sum (s := Finset.range 8)
    (fun n _ => minute_heat_mode (n+1))).trans_lt ?_
  norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 1200000 in
theorem minute_eight_conv :
    (∑ n ∈ Finset.range 8, convTerm 0.000548 0.005 3450 (n+1)) < 34.098295 := by
  refine (Finset.sum_le_sum (s := Finset.range 8)
    (fun n _ => minute_conv_mode (n+1))).trans_lt ?_
  norm_num [Finset.sum_range_succ,convMajor]

end SpatialRDAttractor.Cycle

